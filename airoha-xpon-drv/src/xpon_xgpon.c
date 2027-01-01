// SPDX-License-Identifier: GPL-2.0-only
/*
 * Clean-room Airoha AN7581 XG-PON (ITU-T G.987) and XGS-PON (ITU-T G.9807.1)
 * MAC activation, hardware KEY_GEN derivation, AES-128 / AES-CMAC-128 data-key
 * exchange, and PLOAMd/PLOAMu state machine.
 *
 * Every function in this file expects p->lock to be held by the caller.
 */
#include <crypto/aes.h>
#include <linux/delay.h>
#include <linux/errno.h>
#include <linux/io.h>
#include <linux/jiffies.h>
#include <linux/iopoll.h>
#include <linux/module.h>
#include <linux/netdevice.h>
#include <linux/overflow.h>
#include <linux/random.h>
#include <linux/string.h>
#include <linux/unaligned.h>

#include "airoha_xpon.h"
#include "airoha_pon_phy.h"

#define XPON_XG_KEY_STATE_IDLE		0U
#define XPON_XG_KEY_STATE_WAIT_CONFIRM	1U
#define XPON_XG_KEY_STATE_ACTIVE	2U

#define XPON_XG_PLOAMD_MAX_DRAIN	20U
/* G.987.3 11.3.4.4 Acknowledgement (ACK) PLOAMd message codes. */
#define XPON_XG_ACK_OK			0x00U
#define XPON_XG_ACK_NO_MSG		0x01U
#define XPON_XG_ACK_BUSY		0x02U
#define XPON_XG_ACK_UNKNOWN_MSG		0x03U
#define XPON_XG_ACK_PARAM_ERR		0x04U
#define XPON_XG_ACK_PROCESS_ERR		0x05U
#define XPON_XG_STOCK_BWM_CHK_CTRL	0x00820000U

static bool xgpon_stock_bwmap = true;
module_param(xgpon_stock_bwmap, bool, 0644);
MODULE_PARM_DESC(xgpon_stock_bwmap,
		 "Program stock XG(S)-PON DBG_BWM_CHK_CTRL baseline 0x00820000 (default true)");

/*
 * O23_O4_PLOAMU_CTRL bit0 selects the upstream PLOAMu reply path.  Clear
 * (hardware burst, default) lets the MAC emit cycle-accurate O2/O3 SN and O4
 * Ranging bursts; the O5 ranging ACK is then pure software PLOAMu.  Set
 * (software reply) routes SN, Ranging, and ACK through the PLOAMU FIFO so the
 * MAC pops every reply.  A/B is available at runtime via the sysfs param.
 */
static bool xgpon_sw_reply = false;
module_param(xgpon_sw_reply, bool, 0644);
MODULE_PARM_DESC(xgpon_sw_reply,
		 "Route O2/O3/O4/O5 upstream PLOAMu through the software FIFO instead of hardware burst replies (default false)");

/*
 * DBG_CAP_SETTING bit8 restricts O5.2 operation to idle transmissions.  It
 * is suspected of suppressing the software PLOAMu burst that carries the O5
 * ranging ACK; clear it (xgpon_o52_idle_only=0) to let the MAC emit the ACK
 * burst in O5.  A line-mode re-apply (netlink set-mode) re-reads the param.
 */
static bool xgpon_o52_idle_only = true;
module_param(xgpon_o52_idle_only, bool, 0644);
MODULE_PARM_DESC(xgpon_o52_idle_only,
		 "Program DBG_CAP_SETTING O5.2 idle-only bit at XG(S)-PON MAC init (default true)");

/*
 * The vendor reference (Sirherobrine23 airoha tree) enters O5 with only
 * "release MBI stops -> ACTIVATION_ST -> usleep(250-400) -> poll
 * TX_SYNC_READY" and sends the ranging ACK without any software resync;
 * xgs_sw_resync() runs only on the O6 recovery and tx_late IRQ paths.
 * Clear this (xgpon_o5_resync=0) to drop the extra tx_resync_run between
 * the TX_SYNC_READY poll and the ACK so the O4->O5 sequence matches the
 * reference exactly.  A line-mode re-apply re-reads the param.
 */
static bool xgpon_o5_resync = true;
module_param(xgpon_o5_resync, bool, 0644);
MODULE_PARM_DESC(xgpon_o5_resync,
		 "Run a software TX resync between TX_SYNC_READY poll and the O5 ranging ACK (default true)");

/*
 * The vendor reference (airoha_xpon.c xgs_set_state) programs
 * MBI_MPI_STOP on every activation-state change: O2_3/O4 hold
 * MBI_RX_STOP|MBI_TX_STOP so bursts are hardware-gated, and the O5
 * entry clears the register completely so the MBI pipeline runs free
 * before the ranging ACK is queued.  O1/O7 assert the full stop mask.
 * Set this (xgpon_mbi_state_stops=1) to replicate that state machine;
 * by default the stops stay cleared from MAC init, as before.
 */
static bool xgpon_mbi_state_stops = false;
module_param(xgpon_mbi_state_stops, bool, 0644);
MODULE_PARM_DESC(xgpon_mbi_state_stops,
		 "Program MBI_MPI_STOP per activation state (vendor O2-O4 stops / O5 release) at XG(S)-PON state changes (default false)");

static bool xpon_xg_is_bcast(const struct airoha_xpon_dev *p, u16 dst)
{
	return dst == XPON_XG_BROADCAST_ONU_ID ||
	       (p->mode == AIROHA_PON_XGSPON && dst == XPON_XG_ALL_ONU_ID);
}

void xpon_xg_set_ploamu_reply_path_unlocked(struct airoha_xpon_dev *p)
{
	u32 val;

	/*
	 * Software-reply mode (default) keeps the O23_O4_PLOAMU_CTRL bit0 set
	 * so SN/Ranging/ACK all flow through the PLOAMU FIFO and the MAC pops
	 * each reply.  Hardware-burst mode clears it for cycle-accurate O2/O3
	 * SN and O4 Ranging bursts but strands the O5 software ACK.
	 */
	val = readl(p->xgpon + XPON_XG_O23_O4_PLOAMU_CTRL);
	if (READ_ONCE(xgpon_sw_reply))
		val |= XPON_XG_O23_O4_SW_REPLY;
	else
		val &= ~XPON_XG_O23_O4_SW_REPLY;
	writel(val, p->xgpon + XPON_XG_O23_O4_PLOAMU_CTRL);
	dev_info(p->dev,
		 "XG(S)-PON O23_O4 PLOAMu reply path: %s (ctrl=0x%08x)\n",
		 READ_ONCE(xgpon_sw_reply) ? "software FIFO" : "hardware burst",
		 readl(p->xgpon + XPON_XG_O23_O4_PLOAMU_CTRL));
}

void xpon_xg_program_dbg_caps_unlocked(struct airoha_xpon_dev *p)
{
	u32 val;

	/*
	 * Enable hardware OMCI MIC generation/verification.  The O5.2 idle-only
	 * bit is optional: it restricts O5.2 to idle transmissions and is
	 * suspected of suppressing the software PLOAMu burst that carries the O5
	 * ranging ACK, so xgpon_o52_idle_only=0 lets the MAC emit that burst.
	 */
	val = readl(p->xgpon + XPON_XG_DBG_CAP_SETTING);
	val &= ~(XPON_XG_DBG_O52_IDLE_ONLY | XPON_XG_DBG_HW_US_OMCI_MIC |
		 XPON_XG_DBG_HW_DS_OMCI_MIC);
	if (READ_ONCE(xgpon_o52_idle_only))
		val |= XPON_XG_DBG_O52_IDLE_ONLY;
	val |= XPON_XG_DBG_HW_US_OMCI_MIC | XPON_XG_DBG_HW_DS_OMCI_MIC;
	writel(val, p->xgpon + XPON_XG_DBG_CAP_SETTING);
}

static bool xpon_xg_has_serial(const struct airoha_xpon_dev *p)
{
	const u8 *s = p->auth.serial;

	return s[0] || s[1] || s[2] || s[3] || s[4] || s[5] || s[6] || s[7];
}

void xpon_xg_set_onu_state_unlocked(struct airoha_xpon_dev *p, u32 hw_state)
{
	u32 val;

	/*
	 * Vendor stop state machine (xgpon_mbi_state_stops): O2_3/O4 hold
	 * MBI+MPI RX/TX stops, O5 releases the register completely, O1/O7
	 * assert the full mask.  Written before ACTIVATION_ST exactly like
	 * the reference xgs_set_state, which writes MBI_MPI_STOP, then
	 * ACTIVATION_ST, then PLOAMU_CTRL under the MAC lock.  The write is
	 * plain (no stop-done polling): the reference does the same on
	 * every state change and only polls DONE during MAC init.
	 */
	if (READ_ONCE(xgpon_mbi_state_stops)) {
		switch (hw_state) {
		case XPON_XG_ACT_ST_O2_3:
		case XPON_XG_ACT_ST_O4:
			val = XPON_MBI_RX_STOP | XPON_MBI_TX_STOP;
			break;
		case XPON_XG_ACT_ST_O5:
			val = 0;
			break;
		default:
			val = XPON_XG_MBI_MPI_STOP_ALL;
			break;
		}
		writel(val, p->xgpon + XPON_XG_MBI_MPI_STOP_V2);
		dev_info(p->dev,
			 "XG(S)-PON state st%u: MBI_MPI_STOP=0x%08x%s\n",
			 hw_state & XPON_XG_ACTIVATION_ST_MASK,
			 readl(p->xgpon + XPON_XG_MBI_MPI_STOP_V2),
			 val ? " (held)" : " (released)");
	}

	val = readl(p->xgpon + XPON_XG_ACTIVATION_ST);
	val = (val & ~XPON_XG_ACTIVATION_ST_MASK) |
	      (hw_state & XPON_XG_ACTIVATION_ST_MASK);
	writel(val, p->xgpon + XPON_XG_ACTIVATION_ST);

	switch (hw_state) {
	case XPON_XG_ACT_ST_O1:
		p->ploam_state = AIROHA_PLOAM_O1_INITIAL;
		break;
	case XPON_XG_ACT_ST_O2_3:
		p->ploam_state = p->xg_profile_ready ?
				 AIROHA_PLOAM_O3_SERIAL :
				 AIROHA_PLOAM_O2_STANDBY;
		break;
	case XPON_XG_ACT_ST_O4:
		p->ploam_state = AIROHA_PLOAM_O4_RANGING;
		break;
	case XPON_XG_ACT_ST_O5:
		p->ploam_state = AIROHA_PLOAM_O5_OPERATION;
		break;
	case XPON_XG_ACT_ST_O7:
		p->ploam_state = AIROHA_PLOAM_O7_EMERGENCY;
		break;
	default:
		break;
	}
}

void xpon_xg_program_identity_unlocked(struct airoha_xpon_dev *p)
{
	u8 reg_id[AIROHA_NL_REG_ID_LEN] = { 0 };
	unsigned int i;

	if (xpon_xg_has_serial(p)) {
		writel(get_unaligned_be32(p->auth.serial),
		       p->xgpon + XPON_XG_VENDOR_ID);
		writel(get_unaligned_be32(p->auth.serial + 4),
		       p->xgpon + XPON_XG_VS_SN);
	} else {
		writel(0, p->xgpon + XPON_XG_VENDOR_ID);
		writel(0, p->xgpon + XPON_XG_VS_SN);
	}

	if (p->auth.reg_id_len > 0)
		memcpy(reg_id, p->auth.reg_id_bytes,
		       min_t(size_t, p->auth.reg_id_len, sizeof(reg_id)));

	/* Hardware maps Registration-ID words in reverse 32-bit word order. */
	for (i = 0; i < 9; i++)
		writel(get_unaligned_be32(reg_id + (8 - i) * 4),
		       p->xgpon + XPON_XG_RGS_ID3_0 + i * 4);
}

static int xpon_xg_hw_key_gen(struct airoha_xpon_dev *p, u32 op)
{
	u32 st;
	int ret;

	writel(XPON_XG_INT_KEY_CAL_DONE, p->xgpon + XPON_XG_INT_STATUS);
	writel(op, p->xgpon + XPON_XG_KEY_GEN);
	ret = readl_poll_timeout_atomic(p->xgpon + XPON_XG_INT_STATUS, st,
					st & XPON_XG_INT_KEY_CAL_DONE, 1, 200);
	if (ret)
		return ret;
	writel(XPON_XG_INT_KEY_CAL_DONE, p->xgpon + XPON_XG_INT_STATUS);
	return 0;
}

static void xpon_xg_copy_key_bank(struct airoha_xpon_dev *p, u32 src, u32 dst)
{
	unsigned int i;

	for (i = 0; i < 4; i++)
		writel(readl(p->xgpon + src + i * 4), p->xgpon + dst + i * 4);
}

static void xpon_xg_read_key_bytes(struct airoha_xpon_dev *p, u32 base,
				   u8 out[16])
{
	unsigned int i;

	for (i = 0; i < 4; i++)
		put_unaligned_be32(readl(p->xgpon + base + (3 - i) * 4),
				   out + i * 4);
}

static void xpon_xg_write_key_bytes(struct airoha_xpon_dev *p, u32 base,
				    const u8 in[16])
{
	unsigned int i;

	for (i = 0; i < 4; i++)
		writel(get_unaligned_be32(in + (3 - i) * 4),
		       p->xgpon + base + i * 4);
}

int xpon_xg_program_activation_keys_unlocked(struct airoha_xpon_dev *p)
{
	/* ITU-T G.987.3 / G.9807.1 default MSK for O2/O3 activation epoch. */
	static const u32 default_msk[4] = {
		0xb5d432ebU, 0x538bb1b4U, 0xe95e6ee3U, 0x2437be54U,
	};
	unsigned int i;
	int ret;

	p->xg_keys_ready = false;

	/* Group 1: default MSK + standard 0x55555555 default PLOAM_IK. */
	for (i = 0; i < 4; i++)
		writel(default_msk[i], p->xgpon + XPON_XG_MSK_0 + i * 4);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_SK);
	if (ret)
		goto fail;
	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_OMCI_IK);
	if (ret)
		goto fail;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0, XPON_XG_OIK1_0);

	for (i = 0; i < 4; i++)
		writel(0x55555555U, p->xgpon + XPON_XG_PIK1_0 + i * 4);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_KEK);
	if (ret)
		goto fail;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0, XPON_XG_KEK1_0);

	/* Group 0: derived from Registration-ID + PON-Tag for O4/O5. */
	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_REGMSK);
	if (ret)
		goto fail;
	xpon_xg_copy_key_bank(p, XPON_XG_REGMSK_0, XPON_XG_MSK_0);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_SK);
	if (ret)
		goto fail;
	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_OMCI_IK);
	if (ret)
		goto fail;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0, XPON_XG_OIK0_0);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_PLOAM_IK);
	if (ret)
		goto fail;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0, XPON_XG_PIK0_0);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_KEK);
	if (ret)
		goto fail;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0, XPON_XG_KEK0_0);

	/* Select group 1 for O2/O3; hardware switches to group 0 at O4. */
	writel(XPON_XG_SW_SET_PIK_EN | XPON_XG_SW_SET_PIK_IDX |
	       XPON_XG_SW_SET_OIK_EN | XPON_XG_SW_SET_OIK_IDX,
	       p->xgpon + XPON_XG_SW_SET_KIDX);
	p->xg_pon_tag0 = readl(p->xgpon + XPON_XG_PON_TAG_0);
	p->xg_pon_tag1 = readl(p->xgpon + XPON_XG_PON_TAG_1);
	p->xg_keys_ready = true;
	dev_info(p->dev,
		 "XG(S)-PON activation keys derived (PON-Tag=%08x%08x reg_id_len=%u reg_id0=%08x); group1 armed for O2/3\n",
		 p->xg_pon_tag1, p->xg_pon_tag0, p->auth.reg_id_len,
		 get_unaligned_be32(p->auth.reg_id_bytes));
	return 0;

fail:
	dev_err(p->dev, "XG(S)-PON hardware KEY_GEN timed out (%d)\n", ret);
	return ret;
}

void xpon_xg_program_identity_rederive_unlocked(struct airoha_xpon_dev *p)
{
	u32 old[9], cur[9];
	unsigned int i;
	bool changed = false;
	int ret;

	for (i = 0; i < 9; i++)
		old[i] = readl(p->xgpon + XPON_XG_RGS_ID3_0 + i * 4);

	xpon_xg_program_identity_unlocked(p);

	for (i = 0; i < 9; i++)
		cur[i] = readl(p->xgpon + XPON_XG_RGS_ID3_0 + i * 4);
	for (i = 0; i < 9; i++)
		changed |= old[i] != cur[i];
	if (!changed || !p->xg_keys_ready)
		return;

	/*
	 * RGS_ID feeds the hardware REGMSK derivation of the group-0 (O4/O5)
	 * keys.  Credentials arriving after the first derivation would leave
	 * the OLT verifying our Ranging-ACK MIC against a stale key, so
	 * re-derive both key groups now; the hardware re-selects group 0 at
	 * the next O4 entry.
	 */
	ret = xpon_xg_program_activation_keys_unlocked(p);
	dev_info(p->dev,
		 "XG(S)-PON RGS_ID changed after key derivation; activation keys re-derived (%d)\n",
		 ret);
}

int xpon_xg_install_omci_msk_unlocked(struct airoha_xpon_dev *p,
				      const u8 key[16])
{
	u32 kidx, sw;
	bool next_oik1, next_pik1;
	int ret;

	if (p->mode != AIROHA_PON_XGPON && p->mode != AIROHA_PON_XGSPON)
		return -EOPNOTSUPP;

	kidx = readl(p->xgpon + XPON_XG_CUR_KIDX);
	next_oik1 = !(kidx & XPON_XG_CUR_OIK_IDX);
	next_pik1 = !(kidx & XPON_XG_CUR_PIK_IDX);

	xpon_xg_write_key_bytes(p, XPON_XG_MSK_0, key);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_SK);
	if (ret)
		return ret;
	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_OMCI_IK);
	if (ret)
		return ret;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0,
			      next_oik1 ? XPON_XG_OIK1_0 : XPON_XG_OIK0_0);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_PLOAM_IK);
	if (ret)
		return ret;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0,
			      next_pik1 ? XPON_XG_PIK1_0 : XPON_XG_PIK0_0);

	ret = xpon_xg_hw_key_gen(p, XPON_XG_KEY_GEN_KEK);
	if (ret)
		return ret;
	xpon_xg_copy_key_bank(p, XPON_XG_HW_GENK_0,
			      next_pik1 ? XPON_XG_KEK1_0 : XPON_XG_KEK0_0);

	sw = readl(p->xgpon + XPON_XG_SW_SET_KIDX);
	sw &= ~(XPON_XG_SW_SET_OIK_IDX | XPON_XG_SW_SET_OIK_EN);
	if (next_oik1)
		sw |= XPON_XG_SW_SET_OIK_IDX;
	sw |= XPON_XG_SW_SET_OIK_EN;
	writel(sw, p->xgpon + XPON_XG_SW_SET_KIDX);

	dev_info(p->dev,
		 "XG(S)-PON OMCI enhanced-security MSK installed; OIK switched to group%u\n",
		 next_oik1 ? 1U : 0U);
	return 0;
}

void xpon_xg_reset_data_keys_unlocked(struct airoha_xpon_dev *p)
{
	unsigned int i;
	u32 val;

	val = readl(p->xgpon + XPON_XG_AES_KEY_CTRL);
	writel(val & ~XPON_XG_AES_KEY_VALID, p->xgpon + XPON_XG_AES_KEY_CTRL);

	val = readl(p->xgpon + XPON_XG_AES_KEY_VLD);
	writel(val & ~XPON_XG_AES_UC_VLD_MASK, p->xgpon + XPON_XG_AES_KEY_VLD);

	for (i = 0; i < 4; i++) {
		writel(0, p->xgpon + XPON_XG_AES_UC_IDX0_KEY0 + i * 4);
		writel(0, p->xgpon + XPON_XG_AES_UC_IDX1_KEY0 + i * 4);
	}
	memzero_explicit(p->xg_data_keys, sizeof(p->xg_data_keys));
	memzero_explicit(p->xg_enc_data_key, sizeof(p->xg_enc_data_key));
	memzero_explicit(p->xg_confirm_digest, sizeof(p->xg_confirm_digest));
	p->xg_pending_key_idx = 0;
	p->xg_active_key_idx = 0;
	p->xg_key_state = XPON_XG_KEY_STATE_IDLE;
}

/* Built-in AES-128 ECB and RFC 4493 AES-CMAC-128 over 32-byte Key Confirm input. */
static int xpon_xg_aes128_ecb(const u8 key[16], const u8 in[16], u8 out[16])
{
	struct crypto_aes_ctx ctx;
	int ret;

	ret = aes_expandkey(&ctx, key, 16);
	if (ret)
		return ret;
	aes_encrypt(&ctx, out, in);
	memzero_explicit(&ctx, sizeof(ctx));
	return 0;
}

static void xpon_xg_cmac_shift_l(u8 out[16], const u8 in[16])
{
	u8 carry = 0;
	int i;

	for (i = 15; i >= 0; i--) {
		u8 next = (in[i] & 0x80U) ? 1U : 0U;

		out[i] = (u8)((in[i] << 1) | carry);
		carry = next;
	}
	if (in[0] & 0x80U)
		out[15] ^= 0x87U;
}

static int xpon_xg_aes128_cmac32(const u8 key[16], const u8 msg[32],
				 u8 digest[16])
{
	struct crypto_aes_ctx ctx;
	u8 zero[16] = { 0 }, l[16], k1[16], x[16], blk[16];
	unsigned int i;
	int ret;

	ret = aes_expandkey(&ctx, key, 16);
	if (ret)
		return ret;

	aes_encrypt(&ctx, l, zero);
	xpon_xg_cmac_shift_l(k1, l);

	aes_encrypt(&ctx, x, msg);
	for (i = 0; i < 16; i++)
		blk[i] = x[i] ^ msg[16 + i] ^ k1[i];
	aes_encrypt(&ctx, digest, blk);

	memzero_explicit(&ctx, sizeof(ctx));
	memzero_explicit(l, sizeof(l));
	memzero_explicit(k1, sizeof(k1));
	memzero_explicit(x, sizeof(x));
	memzero_explicit(blk, sizeof(blk));
	return 0;
}

static int xpon_xg_send_ploamu(struct airoha_xpon_dev *p, const u8 msg[44])
{
	u32 st;
	unsigned int i;

	if (atomic_read(&p->tx_disable_state) != 0 ||
	    atomic_read(&p->frontend_parked) != 0)
		return -EACCES;

	st = readl(p->xgpon + XPON_XG_PLOAMU_FIFO);
	if (st & XPON_XG_PLOAMU_FIFO_OVERRUN)
		return -EOVERFLOW;
	if ((st & XPON_PLOAMU_FIFO_AVAIL_MASK) < XPON_XG_PLOAMU_WORDS)
		return -ENOSPC;

	for (i = 0; i < XPON_XG_PLOAMU_WORDS; i++)
		writel(get_unaligned_be32(msg + i * 4),
		       p->xgpon + XPON_XG_PLOAMU_WDATA);
	wmb();
	return 0;
}

static u8 xpon_xg_cur_pik_idx(struct airoha_xpon_dev *p)
{
	return !!(readl(p->xgpon + XPON_XG_CUR_KIDX) & XPON_XG_CUR_PIK_IDX);
}

static int xpon_xg_send_ack(struct airoha_xpon_dev *p, u8 seq, u8 code)
{
	u8 msg[XPON_XG_PLOAMU_BYTES] = { 0 };

	msg[3] = xpon_xg_cur_pik_idx(p);
	msg[4] = (p->onu_id >> 8) & 0x03U;
	msg[5] = p->onu_id & 0xffU;
	msg[6] = XPON_PLOAMU_MSG_ACKNOWLEDGE;
	msg[7] = seq;
	msg[8] = code;
	return xpon_xg_send_ploamu(p, msg);
}

static int xpon_xg_send_registration(struct airoha_xpon_dev *p, u8 seq)
{
	u8 msg[XPON_XG_PLOAMU_BYTES] = { 0 };

	msg[3] = xpon_xg_cur_pik_idx(p);
	msg[4] = (p->onu_id >> 8) & 0x03U;
	msg[5] = p->onu_id & 0xffU;
	msg[6] = XPON_PLOAMU_MSG_REGISTRATION;
	msg[7] = seq;
	if (p->auth.reg_id_len > 0)
		memcpy(msg + 8, p->auth.reg_id_bytes,
		       min_t(size_t, p->auth.reg_id_len, AIROHA_NL_REG_ID_LEN));
	return xpon_xg_send_ploamu(p, msg);
}

static int xpon_xg_send_key_report(struct airoha_xpon_dev *p, u8 seq,
				   u8 report_type, u8 key_idx,
				   const u8 frag[16])
{
	u8 msg[XPON_XG_PLOAMU_BYTES] = { 0 };
	int ret;

	msg[3] = xpon_xg_cur_pik_idx(p);
	msg[4] = (p->onu_id >> 8) & 0x03U;
	msg[5] = p->onu_id & 0xffU;
	msg[6] = XPON_PLOAMU_MSG_KEY_REPORT;
	msg[7] = seq;
	msg[8] = report_type & 0x01U;
	msg[9] = key_idx & 0x03U;
	msg[10] = 0; /* fragment 0 */
	memcpy(msg + 12, frag, 16);

	ret = xpon_xg_send_ploamu(p, msg);
	if (!ret) {
		p->xg_key_rpt_cnt++;
		dev_info(p->dev,
			 "XG(S)-PON Key_Report sent: seq=%u type=%s idx=%u\n",
			 seq, report_type ? "confirm" : "generate", key_idx);
	}
	return ret;
}

static void xpon_xg_clear_nondefault_tconts(struct airoha_xpon_dev *p)
{
	unsigned int ch;

	for (ch = 1; ch < 32; ch++) {
		xpon_xg_write_tcont_unlocked(p, ch, XPON_XG_BROADCAST_ONU_ID,
					     false);
		if (READ_ONCE(p->tconts[ch].from_dt))
			WRITE_ONCE(p->tconts[ch].valid, 0);
		else
			memset(&p->tconts[ch], 0, sizeof(p->tconts[ch]));
	}
	smp_wmb();
}

static void xpon_xg_clear_err_regs(struct airoha_xpon_dev *p)
{
	writel(0xffffffffU, p->xgpon + XPON_XG_FIFO_ERR_STS);
	writel(0xffffffffU, p->xgpon + XPON_XG_TX_ERR_STS);
	writel(0xffffffffU, p->xgpon + XPON_XG_RX_ERR_STS);
	writel(0xffffffffU, p->xgpon + XPON_XG_DBG_BWM_CHK_STS);
	writel(XPON_XG_INT_BWM_ERR | XPON_XG_INT_FIFO_ERR |
	       XPON_XG_INT_TX_ERR | XPON_XG_INT_RX_ERR,
	       p->xgpon + XPON_XG_INT_STATUS);
}

/*
 * Non-disruptive TX resync: quiesce MBI/MPI, reload EqD, and submit
 * DBG_RESYNC so the MAC re-latches upstream burst timing (TX_SYNC_READY).
 * Shared by the O5 late-start IRQ path and the O2/O3 profile publish gate.
 */
int xpon_xg_tx_resync_run_unlocked(struct airoha_xpon_dev *p)
{
	void __iomem *stop_reg = p->xgpon + XPON_XG_MBI_MPI_STOP_V2;
	u32 prof_vld, val;

	prof_vld = readl(p->xgpon + XPON_XG_US_PROF_VLD);
	writel(prof_vld & ~XPON_XG_US_PROF_VLD_MASK,
	       p->xgpon + XPON_XG_US_PROF_VLD);

	val = readl(stop_reg);
	writel(val | XPON_MBI_TX_STOP, stop_reg);
	readl_poll_timeout(stop_reg, val, val & XPON_XG_MBI_TX_STOP_DONE,
			   10, 2000);

	val = readl(stop_reg);
	writel(val | XPON_MPI_TX_STOP, stop_reg);
	readl_poll_timeout(stop_reg, val, val & XPON_MPI_TX_STOP_DONE,
			   10, 2000);

	writel(p->xg_eqd, p->xgpon + XPON_XG_EQD);
	val = readl(p->xgpon + XPON_XG_DBG_RESYNC);
	writel(val | XPON_XG_DBG_RESYNC_EN | XPON_XG_DBG_RESYNC_START,
	       p->xgpon + XPON_XG_DBG_RESYNC);
	readl_poll_timeout(p->xgpon + XPON_XG_DBG_RESYNC, val,
			   val & XPON_XG_DBG_TX_SYNC_RDY, 10, 2000);

	val = readl(stop_reg);
	writel(val & ~XPON_MPI_TX_STOP, stop_reg);
	readl_poll_timeout(p->xgpon + XPON_XG_DBG_RESYNC, val,
			   val & XPON_XG_DBG_TX_SYNC_RDY, 5, 200);

	val = readl(stop_reg);
	writel(val & ~XPON_MBI_TX_STOP, stop_reg);
	writel(prof_vld, p->xgpon + XPON_XG_US_PROF_VLD);
	wmb();

	return readl(p->xgpon + XPON_XG_DBG_RESYNC) &
	       XPON_XG_DBG_TX_SYNC_RDY ? 0 : -ETIMEDOUT;
}

/*
 * Reference arm semantics: TX burst timing must be latched before
 * US_PROF_VLD is published. With the frontend burst gate already open, a
 * missing TX_SYNC_READY leaves the MAC holding O2/O3 Serial_Number bursts
 * and the ONU never advances past O2/O3, so force a software resync.
 */
static int xpon_xg_ensure_tx_sync_unlocked(struct airoha_xpon_dev *p)
{
	u32 val;
	int ret;

	ret = readl_poll_timeout(p->xgpon + XPON_XG_DBG_RESYNC, val,
				 val & XPON_XG_DBG_TX_SYNC_RDY, 10, 2000);
	if (!ret)
		return 0;

	ret = xpon_xg_tx_resync_run_unlocked(p);
	if (ret)
		dev_warn(p->dev,
			 "XG(S)-PON TX sync not ready before profile publish; SW resync failed (%d)\n",
			 ret);
	else
		dev_info(p->dev,
			 "XG(S)-PON TX sync re-established by SW resync before profile publish\n");
	return ret;
}

static int xpon_xg_apply_profile(struct airoha_xpon_dev *p, const u8 *b)
{
	const struct airoha_pon_phy_ops *(*get_ops)(void);
	const struct airoha_pon_phy_ops *phy_ops = NULL;
	struct airoha_pon_phy_xg_profile prof = { 0 };
	bool xgspon = (p->mode == AIROHA_PON_XGSPON);
	u8 idx = b[4] & 0x03U;
	u8 ver = b[4] >> 4;
	u8 delim_len = b[6] & 0x0fU;
	u8 pream_len = b[15] & 0x0fU;
	u8 repeat = xgspon ? b[16] : (b[16] & 0x1fU);
	u32 total_len, len_reg, val, vld, pon_tag0, pon_tag1;
	int ret;

	/* G.9807.1 Table C.11.4: control bit 2 distinguishes 10G vs 2.5G US. */
	if (!!(b[4] & BIT(2)) != xgspon)
		return -EINVAL;
	if (delim_len > 8U || pream_len > 8U)
		return -EINVAL;

	total_len = (u32)pream_len * (u32)repeat + (u32)delim_len;
	len_reg = (idx < 2U) ? XPON_XG_US_PROF_LEN_01 : XPON_XG_US_PROF_LEN_23;
	val = readl(p->xgpon + len_reg);
	if (idx & 1U)
		val = (val & 0x0000ffffU) | ((total_len & 0xffffU) << 16);
	else
		val = (val & 0xffff0000U) | (total_len & 0xffffU);
	writel(val, p->xgpon + len_reg);

	prof.index = idx;
	prof.delim_len = delim_len;
	prof.pream_len = pream_len;
	prof.repeat = repeat;
	prof.fec_en = !!(b[5] & BIT(0));
	prof.pream[0] = get_unaligned_be32(b + 17);
	prof.pream[1] = get_unaligned_be32(b + 21);
	prof.delim[0] = get_unaligned_be32(b + 7);
	prof.delim[1] = get_unaligned_be32(b + 11);

	get_ops = symbol_get(airoha_pon_phy_get_ops);
	if (get_ops) {
		phy_ops = get_ops();
		if (phy_ops && phy_ops->set_xg_profile)
			ret = phy_ops->set_xg_profile(&prof);
		else
			ret = -EOPNOTSUPP;
		symbol_put(airoha_pon_phy_get_ops);
		if (ret)
			return ret;
	}

	/* PON_TAG_0 holds the last 4 bytes, PON_TAG_1 holds the first 4 bytes. */
	pon_tag0 = get_unaligned_be32(b + 29);
	pon_tag1 = get_unaligned_be32(b + 25);
	writel(pon_tag0, p->xgpon + XPON_XG_PON_TAG_0);
	writel(pon_tag1, p->xgpon + XPON_XG_PON_TAG_1);

	if ((p->ploam_state == AIROHA_PLOAM_O2_STANDBY ||
	     p->ploam_state == AIROHA_PLOAM_O3_SERIAL) &&
	    (!p->xg_keys_ready || p->xg_pon_tag0 != pon_tag0 ||
	     p->xg_pon_tag1 != pon_tag1)) {
		ret = xpon_xg_program_activation_keys_unlocked(p);
		if (ret)
			return ret;
	}

	(void)xpon_xg_ensure_tx_sync_unlocked(p);

	if (!p->xg_tx_armed) {
		p->xg_tx_armed = true;
		p->xg_tx_arm_jiffies = jiffies;
		xpon_xg_frontend_tx_unlocked(p, true);
		dev_info(p->dev,
			 "upstream TX enabled: profile %u live, group-1 keys armed, burst gate open\n",
			 idx);
	}

	xpon_xg_clear_err_regs(p);

	vld = readl(p->xgpon + XPON_XG_US_PROF_VLD);
	vld &= ~(0xf0U << (idx * 8U));
	vld |= BIT(idx * 8U) | ((u32)ver << (idx * 8U + 4U));
	writel(vld, p->xgpon + XPON_XG_US_PROF_VLD);

	p->xg_profile_ready = true;
	if (p->ploam_state == AIROHA_PLOAM_O2_STANDBY)
		p->ploam_state = AIROHA_PLOAM_O3_SERIAL;
	return 0;
}

/*
 * G.987.3 TO1: the OLT never delivered Ranging_Time within 10 s of
 * Assign_ONU-ID.  Drop the assigned identity (ONU-ID, default
 * Alloc-ID T-CONT, OMCC GEM) and fall back to O2/O3 serial number
 * search; the upstream profile stays valid.  Mirrors the to1_work
 * expiry semantics of the sirhello fsm.c reference.  Cancelled (non
 * synchronously: the handler takes p->lock) on O5 entry, deactivate,
 * and MAC init.
 */
void xpon_xg_to1_work(struct work_struct *work)
{
	struct airoha_xpon_dev *p = container_of(to_delayed_work(work),
						 struct airoha_xpon_dev,
						 to1_work);

	mutex_lock(&p->lock);
	if (p->ploam_state != AIROHA_PLOAM_O4_RANGING) {
		mutex_unlock(&p->lock);
		return;
	}

	dev_info(p->dev,
		 "XG(S)-PON TO1: O4 timeout (onu_id=%u eqd=0x%08x); dropping identity back to O2/O3\n",
		 p->onu_id, p->xg_eqd);

	writel(XPON_XG_BROADCAST_ONU_ID, p->xgpon + XPON_XG_ONU_ID);
	WRITE_ONCE(p->tconts[0].valid, 0);
	smp_wmb();
	p->omci_gem = 0;
	p->omci_gem_set = false;
	p->onu_id = XPON_XG_BROADCAST_ONU_ID;
	p->line_state = 0;
	p->xg_eqd = 0;
	p->xg_keys_ready = false;
	xpon_xg_set_onu_state_unlocked(p, XPON_XG_ACT_ST_O2_3);
	mutex_unlock(&p->lock);
}

static int xpon_xg_accept_assign_onu_id(struct airoha_xpon_dev *p, const u8 *b)
{
	u16 dst = get_unaligned_be16(b) & XPON_XG_ONU_ID_MASK;
	u16 onu_id = ((u16)(b[4] & 0x03U) << 8) | b[5];
	int ret;

	if (!xpon_xg_is_bcast(p, dst)) {
		dev_warn_ratelimited(p->dev,
			"XG(S)-PON Assign_ONU-ID rejected: dest=%u (onu_id=%u)\n",
			dst, p->onu_id);
		return -EINVAL;
	}
	if (!xpon_xg_has_serial(p)) {
		dev_warn_ratelimited(p->dev,
			"XG(S)-PON Assign_ONU-ID rejected: serial unconfigured\n");
		return -EINVAL;
	}
	if (memcmp(b + 6, p->auth.serial, 8) != 0) {
		dev_warn_ratelimited(p->dev,
			"XG(S)-PON Assign_ONU-ID rejected: SN mismatch, offered=%u, wire=%pM, local=%pM\n",
			onu_id, b + 6, p->auth.serial);
		return -EINVAL;
	}

	if (p->ploam_state == AIROHA_PLOAM_O4_RANGING ||
	    p->ploam_state == AIROHA_PLOAM_O5_OPERATION)
		return (p->onu_id == onu_id) ? 0 : -EINVAL;
	if (p->ploam_state != AIROHA_PLOAM_O2_STANDBY &&
	    p->ploam_state != AIROHA_PLOAM_O3_SERIAL) {
		dev_warn_ratelimited(p->dev,
			"XG(S)-PON Assign_ONU-ID rejected: state=%u\n",
			p->ploam_state);
		return -EINVAL;
	}

	writel((onu_id & XPON_XG_ONU_ID_MASK) | XPON_XG_ONU_ID_VLD,
	       p->xgpon + XPON_XG_ONU_ID);
	ret = xpon_xg_write_gem_unlocked(p, onu_id, true, true);
	if (ret) {
		writel(XPON_XG_BROADCAST_ONU_ID, p->xgpon + XPON_XG_ONU_ID);
		return ret;
	}

	p->onu_id = onu_id;
	p->omci_gem = onu_id;
	p->omci_gem_set = true;
	p->omci_channel = 0;

	memset(&p->tconts[0], 0, sizeof(p->tconts[0]));
	p->tconts[0].alloc_id = onu_id;
	p->tconts[0].gem_or_llid = onu_id;
	p->tconts[0].pbit_override = 0xff;
	p->tconts[0].ani_tpid = 0x8100;
	WRITE_ONCE(p->tconts[0].valid, 1);
	smp_wmb();

	p->line_state = 1;
	xpon_xg_set_onu_state_unlocked(p, XPON_XG_ACT_ST_O4);
	dev_info(p->dev,
		 "XG(S)-PON Assign_ONU-ID=%u committed with unicast OMCC GEM; entered O4\n",
		 onu_id);

	/* Arm the G.987.3 TO1 timer: 10 s in O4 without Ranging_Time. */
	mod_delayed_work(system_wq, &p->to1_work, 10 * HZ);

	/*
	 * O4/O5 PLOAM integrity must use the Registration-ID-derived group-0
	 * keys.  The MAC is expected to select group 0 on its own when the
	 * ranging request fires, but an on-machine loop showed the OLT never
	 * accepting our Ranging-ACK MIC, so force the selector here as well
	 * and log the observed CUR_KIDX transition: an unchanged value proves
	 * the MAC never switched and the ACK MIC stayed on group 1.
	 */
	{
		u32 kidx_before = readl(p->xgpon + XPON_XG_CUR_KIDX);
		u32 sw = readl(p->xgpon + XPON_XG_SW_SET_KIDX);

		sw &= ~(XPON_XG_SW_SET_PIK_IDX | XPON_XG_SW_SET_OIK_IDX);
		writel(sw, p->xgpon + XPON_XG_SW_SET_KIDX);
		dev_info(p->dev,
			 "XG(S)-PON O4 key select forced to group0 (sw=0x%08x kidx=0x%08x -> 0x%08x)\n",
			 sw, kidx_before, readl(p->xgpon + XPON_XG_CUR_KIDX));
	}
	return 0;
}

static void xpon_xg_dump_key_bank_unlocked(struct airoha_xpon_dev *p,
					   const char *when)
{
	struct {
		const char *name;
		u32 off;
	} banks[] = {
		{ "REGMSK", XPON_XG_REGMSK_0 },
		{ "MSK0", XPON_XG_MSK_0 },
		{ "PIK0", XPON_XG_PIK0_0 },
		{ "OIK0", XPON_XG_OIK0_0 },
		{ "KEK0", XPON_XG_KEK0_0 },
	};
	unsigned int i, j;

	dev_info(p->dev, "XG(S)-PON key bank snapshot @%s\n", when);
	for (i = 0; i < ARRAY_SIZE(banks); i++) {
		u32 v[4];

		for (j = 0; j < 4; j++)
			v[j] = readl(p->xgpon + banks[i].off + j * 4);
		dev_info(p->dev,
			 "  %s: %08x %08x %08x %08x\n",
			 banks[i].name, v[0], v[1], v[2], v[3]);
	}
}

static int xpon_xg_accept_ranging_time(struct airoha_xpon_dev *p, const u8 *b)
{
	u16 dst = get_unaligned_be16(b) & XPON_XG_ONU_ID_MASK;
	bool xgspon = (p->mode == AIROHA_PON_XGSPON);
	/*
	 * G.987.3 Table 11.3.3.3 Ranging_Time control octet: 0000 00SP with
	 * P (sign) = bit 1 and S (absolute) = bit 0.  The Airoha MAC and the
	 * Nokia OLT wire it the other way round (S = bit 0, P = bit 1); this
	 * matches the sirhello reference and is verified on the live OLT, so
	 * the bit positions stay and only the names flip.
	 */
	bool absolute = !!(b[4] & BIT(0));
	bool positive = !(b[4] & BIT(1));
	u32 delay = get_unaligned_be32(b + 5);
	u32 eqd, adjusted;
	int ret;

	if (xgspon && delay > U32_MAX / 4U)
		return -ERANGE;
	eqd = xgspon ? (delay * 4U) : delay;

	/*
	 * A Ranging_Time repeating the previous EqD/direction means the OLT
	 * never accepted the last ranging ACK and is re-ranging; log the
	 * retransmission and the MAC TX counters so a silent MAC dequeue is
	 * distinguishable from a rejected ACK MIC.
	 */
	if (p->ploam_state == AIROHA_PLOAM_O5_OPERATION &&
	    eqd == p->xg_eqd && b[4] == p->xg_rt_ctrl) {
		p->xg_rt_retrans++;
		dev_info(p->dev,
			 "XG(S)-PON Ranging_Time retransmit #%u (dst=%u eqd=0x%08x ctrl=0x%02x tx_ploamu=%u ack_ploamu=%u burst=%u tx_err=0x%08x resync=0x%08x)\n",
			 p->xg_rt_retrans, dst, eqd, b[4],
			 readl(p->xgpon + XPON_XG_TX_PLOAMU_CNT),
			 readl(p->xgpon + XPON_XG_TX_ACK_PLOAMU_CNT),
			 readl(p->xgpon + XPON_XG_TX_BURST_CNT),
			 readl(p->xgpon + XPON_XG_TX_ERR_STS),
			 readl(p->xgpon + XPON_XG_DBG_RESYNC));
	}
	p->xg_rt_ctrl = b[4];

	if (p->ploam_state == AIROHA_PLOAM_O4_RANGING) {
		u32 sync = 0;
		int sync_ret, resync_ret = 0;

		if (dst != p->onu_id || !absolute)
			return -EINVAL;
		p->xg_eqd = eqd;
		writel(eqd, p->xgpon + XPON_XG_EQD);
		xpon_xg_set_onu_state_unlocked(p, XPON_XG_ACT_ST_O5);
		cancel_delayed_work(&p->to1_work);
		p->line_state = 2;
		p->xg_rt_retrans = 0;
		if (p->netdev)
			netif_carrier_on(p->netdev);
		/*
		 * Wait at least two XG-PON frame boundaries and poll
		 * TX_SYNC_READY so the MAC latches EqD and the O5 state
		 * before the ranging ACK is queued.
		 */
		/*
		 * The host-DCL en7572 frontend needs ~220 ms after its
		 * burst gate is armed to finish training its upstream TX
		 * path; the OLT drops a ranging ACK queued before that
		 * window closes. Park until the gate has been armed for a
		 * quarter second, then poll MAC TX_SYNC_READY.
		 */
		{
			unsigned long arm = READ_ONCE(p->xg_tx_arm_jiffies);
			unsigned long target = arm + msecs_to_jiffies(250);
			unsigned long rem;

			if (arm && time_before(jiffies, target)) {
				rem = jiffies_to_msecs(target - jiffies);
				if (rem)
					usleep_range(rem * 1000, rem * 1000 + 2000);
			}
		}
		usleep_range(250, 400);
		sync_ret = readl_poll_timeout(p->xgpon + XPON_XG_DBG_RESYNC,
					      sync,
					      sync & XPON_XG_DBG_TX_SYNC_RDY,
					      10, 3000);
		xpon_xg_dump_key_bank_unlocked(p, "O5 entry");
		/*
		 * The ranging ACK sits in the PLOAMU FIFO but the MAC never
		 * dequeues it: O5 software PLOAMu has no burst grant of its
		 * own, so force a non-disruptive TX resync (quiesce MBI/MPI,
		 * reload EqD, resubmit DBG_RESYNC) to re-latch upstream burst
		 * timing and let the MAC pop the queued ACK.  The vendor
		 * reference sends the ACK straight after the TX_SYNC_READY
		 * poll (resync only on O6 recovery / tx_late IRQ); clear
		 * xgpon_o5_resync to match that sequence.
		 */
		if (READ_ONCE(xgpon_o5_resync)) {
			resync_ret = xpon_xg_tx_resync_run_unlocked(p);
			sync_ret = readl_poll_timeout(p->xgpon + XPON_XG_DBG_RESYNC,
						      sync,
						      sync & XPON_XG_DBG_TX_SYNC_RDY,
						      10, 3000);
		}
		ret = xpon_xg_send_ack(p, b[3], XPON_XG_ACK_OK);
		/*
		 * Prove the MAC actually dequeued the ACK: TX_PLOAMU /
		 * TX_ACK_PLOAMU must advance and the PLOAMU FIFO must refill
		 * (i.e. the MAC popped the queued words).
		 */
		{
			u32 pre_tx = readl(p->xgpon + XPON_XG_TX_PLOAMU_CNT);
			u32 pre_ack = readl(p->xgpon + XPON_XG_TX_ACK_PLOAMU_CNT);
			u32 pre_burst = readl(p->xgpon + XPON_XG_TX_BURST_CNT);
			u32 int0 = readl(p->xgpon + XPON_XG_INT_STATUS);
			u32 fifo_st = 0;
			int drain_ret;

			drain_ret = readl_poll_timeout(p->xgpon + XPON_XG_PLOAMU_FIFO,
						       fifo_st,
						       (fifo_st & XPON_PLOAMU_FIFO_AVAIL_MASK) >= XPON_XG_PLOAMU_WORDS,
						       100, 50000);
			dev_info(p->dev,
				 "XG(S)-PON ranging ACK queued (ret=%d seq=%u resync=%d%s): fifo_refill=%d avail=%u tx_ploamu %u->%u ack_ploamu %u->%u burst %u->%u int %08x->%08x\n",
				 ret, b[3], resync_ret,
				 READ_ONCE(xgpon_o5_resync) ? "" : " (skipped, param off)",
				 drain_ret,
				 fifo_st & XPON_PLOAMU_FIFO_AVAIL_MASK,
				 pre_tx, readl(p->xgpon + XPON_XG_TX_PLOAMU_CNT),
				 pre_ack, readl(p->xgpon + XPON_XG_TX_ACK_PLOAMU_CNT),
				 pre_burst, readl(p->xgpon + XPON_XG_TX_BURST_CNT),
				 int0, readl(p->xgpon + XPON_XG_INT_STATUS));
		}
		xpon_netlink_event(p, AIROHA_XPON_EVENT_LINE_UP, 0, p->onu_id);
		dev_info(p->dev,
			 "XG(S)-PON Ranging_Time -> entered O5 (onu_id=%u eqd=0x%08x tx_sync=%d ack=%d resync=%d%s kidx=0x%08x)\n",
			 p->onu_id, eqd, sync_ret, ret, resync_ret,
			 READ_ONCE(xgpon_o5_resync) ? "" : "(skipped) ",
			 readl(p->xgpon + XPON_XG_CUR_KIDX));
		return ret;
	}

	if (p->ploam_state != AIROHA_PLOAM_O5_OPERATION)
		return -EINVAL;
	if (dst != p->onu_id && (absolute || !xpon_xg_is_bcast(p, dst)))
		return -EINVAL;

	if (absolute) {
		p->xg_eqd = eqd;
	} else if (positive) {
		if (check_add_overflow(p->xg_eqd, eqd, &adjusted))
			return -ERANGE;
		p->xg_eqd = adjusted;
	} else {
		p->xg_eqd -= min(eqd, p->xg_eqd);
	}
	writel(p->xg_eqd, p->xgpon + XPON_XG_EQD);

	/* G.987.3: a directed Ranging_Time in O5 is always ACKed. */
	if (dst == p->onu_id) {
		ret = xpon_xg_send_ack(p, b[3], XPON_XG_ACK_OK);
		dev_info(p->dev,
			 "XG(S)-PON O5 Ranging_Time ACK queued (retrans=%u ret=%d seq=%u eqd=0x%08x ctrl=0x%02x)\n",
			 p->xg_rt_retrans, ret, b[3], eqd, b[4]);
		return ret;
	}
	dev_info(p->dev,
		 "XG(S)-PON O5 Ranging_Time accepted without ACK (retrans=%u dst=%u eqd=0x%08x ctrl=0x%02x)\n",
		 p->xg_rt_retrans, dst, eqd, b[4]);
	return 0;
}

static int xpon_xg_accept_alloc_id(struct airoha_xpon_dev *p, const u8 *b)
{
	u16 dst = get_unaligned_be16(b) & XPON_XG_ONU_ID_MASK;
	u16 alloc_id = ((u16)(b[4] & 0x3fU) << 8) | b[5];
	u8 type = b[6];
	int ch, free_ch = -1, ret = -EINVAL;

	if (p->ploam_state != AIROHA_PLOAM_O5_OPERATION || dst != p->onu_id)
		return -EINVAL;

	/* T-CONT 0 permanently holds the default OMCC Alloc-ID (== ONU-ID). */
	if (alloc_id == p->onu_id)
		return xpon_xg_send_ack(p, b[3], XPON_XG_ACK_OK);

	if (type == XPON_PLOAM_ALLOC_ASSIGN) {
		for (ch = 1; ch < 32; ch++) {
			if (READ_ONCE(p->tconts[ch].valid) &&
			    READ_ONCE(p->tconts[ch].alloc_id) == alloc_id) {
				ret = xpon_xg_write_tcont_unlocked(p, (u32)ch,
								   alloc_id,
								   true);
				if (!ret)
					xpon_netlink_event(p,
							   AIROHA_XPON_EVENT_ALLOC_ASSIGNED,
							   (u32)ch, alloc_id);
				goto ack;
			}
			if (!READ_ONCE(p->tconts[ch].valid) && free_ch < 0)
				free_ch = ch;
		}
		if (free_ch < 0) {
			ret = -ENOSPC;
			goto ack;
		}
		ret = xpon_xg_write_tcont_unlocked(p, (u32)free_ch, alloc_id,
						   true);
		if (!ret) {
			u16 keep_gem = p->tconts[free_ch].gem_or_llid;
			u16 keep_vid = p->tconts[free_ch].outer_vid;

			memset(&p->tconts[free_ch], 0,
			       sizeof(p->tconts[free_ch]));
			p->tconts[free_ch].alloc_id = alloc_id;
			p->tconts[free_ch].gem_or_llid = keep_gem;
			p->tconts[free_ch].outer_vid = keep_vid;
			p->tconts[free_ch].pbit_override = 0xff;
			p->tconts[free_ch].ani_tpid = 0x8100;
			WRITE_ONCE(p->tconts[free_ch].valid, 1);
			smp_wmb();
			xpon_netlink_event(p, AIROHA_XPON_EVENT_ALLOC_ASSIGNED,
					   (u32)free_ch, alloc_id);
			dev_info(p->dev,
				 "XG(S)-PON Assign_Alloc-ID %u -> T-CONT %d\n",
				 alloc_id, free_ch);
		}
	} else if (type == XPON_XG_PLOAM_ALLOC_DEASSIGN) {
		ret = -ENOENT;
		for (ch = 1; ch < 32; ch++) {
			if (!READ_ONCE(p->tconts[ch].valid) ||
			    READ_ONCE(p->tconts[ch].alloc_id) != alloc_id)
				continue;
			ret = xpon_tcont_retire_unlocked(p, (u8)ch, true);
			if (!ret)
				xpon_netlink_event(p,
						   AIROHA_XPON_EVENT_TCONT_RETIRED,
						   (u32)ch, alloc_id);
			break;
		}
	}

ack:
	if (ret) {
		/* Alloc-ID not found / no free T-CONT is a parameter error. */
		xpon_xg_send_ack(p, b[3],
				 (ret == -ENOENT || ret == -ENOSPC) ?
				 XPON_XG_ACK_PARAM_ERR : XPON_XG_ACK_PROCESS_ERR);
		return ret;
	}
	return xpon_xg_send_ack(p, b[3], XPON_XG_ACK_OK);
}

static int xpon_xg_activate_us_data_key(struct airoha_xpon_dev *p, u8 key_idx)
{
	u32 val, st;
	int ret;

	writel(XPON_INT_AES_KEY_SWITCH_DONE, p->xgpon + XPON_XG_INT_STATUS);
	val = readl(p->xgpon + XPON_XG_AES_KEY_CTRL);
	val &= ~(XPON_XG_AES_KEY_VALID | XPON_XG_AES_KEY_IDX);
	if (key_idx == 2U)
		val |= XPON_XG_AES_KEY_IDX;
	writel(val, p->xgpon + XPON_XG_AES_KEY_CTRL);

	ret = readl_poll_timeout_atomic(p->xgpon + XPON_XG_INT_STATUS, st,
					st & XPON_INT_AES_KEY_SWITCH_DONE,
					1, 3000);
	if (!ret)
		writel(XPON_INT_AES_KEY_SWITCH_DONE,
		       p->xgpon + XPON_XG_INT_STATUS);
	return 0;
}

static void xpon_xg_retire_other_data_key(struct airoha_xpon_dev *p,
					  u8 active_idx)
{
	u8 old_idx = (active_idx == 1U) ? 2U : 1U;
	u32 base = (old_idx == 1U) ? XPON_XG_AES_UC_IDX0_KEY0 :
				     XPON_XG_AES_UC_IDX1_KEY0;
	u32 vbit = (old_idx == 1U) ? XPON_XG_AES_UC_IDX0_VLD :
				     XPON_XG_AES_UC_IDX1_VLD;
	unsigned int i;

	writel(readl(p->xgpon + XPON_XG_AES_KEY_VLD) & ~vbit,
	       p->xgpon + XPON_XG_AES_KEY_VLD);
	for (i = 0; i < 4; i++)
		writel(0, p->xgpon + base + i * 4);
	memzero_explicit(p->xg_data_keys[old_idx - 1U], 16);
}

static int xpon_xg_handle_key_control(struct airoha_xpon_dev *p, const u8 *b)
{
	static const u8 key_name[16] = "3141592653589793";
	u16 dst = get_unaligned_be16(b) & XPON_XG_ONU_ID_MASK;
	u8 ctrl = b[5] & 0x01U;
	u8 key_idx = b[6] & 0x03U;
	u8 key_len = b[7];
	u8 kek[16] = { 0 }, cmac_in[32] = { 0 };
	bool repeated;
	u32 base, vbit;
	int ret;

	if (p->ploam_state != AIROHA_PLOAM_O5_OPERATION || dst != p->onu_id)
		return -EINVAL;

	p->xg_key_ctrl_cnt++;
	if (key_idx != 1U && key_idx != 2U)
		return -EINVAL;
	if (!key_len) /* 0 requests 256-bit key; hardware slots are 128-bit */
		return -EOPNOTSUPP;

	xpon_xg_read_key_bytes(p, xpon_xg_cur_pik_idx(p) ? XPON_XG_KEK1_0 :
							   XPON_XG_KEK0_0,
			       kek);

	if (ctrl == 0U) {
		repeated = (p->xg_key_state == XPON_XG_KEY_STATE_WAIT_CONFIRM &&
			    p->xg_pending_key_idx == key_idx);
		if (p->xg_key_state == XPON_XG_KEY_STATE_WAIT_CONFIRM &&
		    !repeated) {
			ret = -EBUSY;
			goto out;
		}
		if (!repeated) {
			get_random_bytes(p->xg_data_keys[key_idx - 1U], 16);
			ret = xpon_xg_aes128_ecb(kek,
						 p->xg_data_keys[key_idx - 1U],
						 p->xg_enc_data_key);
			if (ret)
				goto out;
			base = (key_idx == 1U) ? XPON_XG_AES_UC_IDX0_KEY0 :
						 XPON_XG_AES_UC_IDX1_KEY0;
			xpon_xg_write_key_bytes(p, base,
						p->xg_data_keys[key_idx - 1U]);
			wmb();
			p->xg_pending_key_idx = key_idx;
			p->xg_key_state = XPON_XG_KEY_STATE_WAIT_CONFIRM;
		}
		ret = xpon_xg_send_key_report(p, b[3], 0U, key_idx,
					      p->xg_enc_data_key);
		if (ret)
			goto out;
		vbit = (key_idx == 1U) ? XPON_XG_AES_UC_IDX0_VLD :
					 XPON_XG_AES_UC_IDX1_VLD;
		writel(readl(p->xgpon + XPON_XG_AES_KEY_VLD) | vbit,
		       p->xgpon + XPON_XG_AES_KEY_VLD);
		goto out;
	}

	/* ctrl == 1: Confirm existing pending key and switch active slot. */
	repeated = (p->xg_key_state == XPON_XG_KEY_STATE_ACTIVE &&
		    p->xg_active_key_idx == key_idx);
	if (!repeated) {
		if (p->xg_key_state != XPON_XG_KEY_STATE_WAIT_CONFIRM ||
		    p->xg_pending_key_idx != key_idx) {
			ret = -EINVAL;
			goto out;
		}
		memcpy(cmac_in, p->xg_data_keys[key_idx - 1U], 16);
		memcpy(cmac_in + 16, key_name, 16);
		ret = xpon_xg_aes128_cmac32(kek, cmac_in, p->xg_confirm_digest);
		if (ret)
			goto out;

		xpon_xg_activate_us_data_key(p, key_idx);
		xpon_xg_retire_other_data_key(p, key_idx);
		p->xg_active_key_idx = key_idx;
		p->active_key_slot = key_idx - 1U;
		p->xg_key_state = XPON_XG_KEY_STATE_ACTIVE;
		xpon_netlink_event(p, AIROHA_XPON_EVENT_KEY_ROTATED,
				   p->active_key_slot, 0);
	}
	ret = xpon_xg_send_key_report(p, b[3], 1U, key_idx,
				      p->xg_confirm_digest);

out:
	memzero_explicit(kek, sizeof(kek));
	memzero_explicit(cmac_in, sizeof(cmac_in));
	if (ret)
		dev_warn_ratelimited(p->dev,
			"XG(S)-PON Key_Control failed: seq=%u ctrl=%u idx=%u len=%u ret=%d\n",
			b[3], ctrl, key_idx, key_len, ret);
	return ret;
}

static void xpon_xg_deactivate_unlocked(struct airoha_xpon_dev *p, u32 reason,
					bool emergency_o7)
{
	dev_info(p->dev,
		 "XG(S)-PON deactivated by OLT (reason=0x%02x onu_id=%u line_state=%d -> %s)\n",
		 reason, p->onu_id, p->line_state,
		 emergency_o7 ? "O7" : "O2/3");
	if (p->line_state == 2)
		xpon_netlink_event(p, AIROHA_XPON_EVENT_LINE_DOWN, reason, 0);
	if (p->netdev)
		netif_carrier_off(p->netdev);

	cancel_delayed_work(&p->to1_work);
	writel(XPON_XG_BROADCAST_ONU_ID, p->xgpon + XPON_XG_ONU_ID);
	xpon_xg_reset_data_keys_unlocked(p);
	xpon_xg_clear_nondefault_tconts(p);
	WRITE_ONCE(p->tconts[0].valid, 0);
	smp_wmb();

	p->onu_id = XPON_XG_BROADCAST_ONU_ID;
	p->omci_gem = 0;
	p->omci_gem_set = false;
	p->xg_eqd = 0;
	p->xg_profile_ready = false;
	p->xg_keys_ready = false;
	p->line_state = 0;

	if (emergency_o7) {
		writel(0, p->xgpon + XPON_XG_US_PROF_VLD);
		xpon_xg_set_onu_state_unlocked(p, XPON_XG_ACT_ST_O7);
	} else {
		xpon_xg_set_onu_state_unlocked(p, XPON_XG_ACT_ST_O2_3);
	}
}

void xpon_xg_mac_init_unlocked(struct airoha_xpon_dev *p, u32 mode)
{
	u32 val;

	writel(0, p->xgpon + XPON_XG_INT_ENABLE);

	/* Release active-low MAC reset and clear MBI/MPI stop bits. */
	val = readl(p->xgpon + XPON_XG_SW_RST);
	writel(val | XPON_XG_SW_RST_N, p->xgpon + XPON_XG_SW_RST);
	wmb();
	udelay(10);

	val = readl(p->xgpon + XPON_XG_MBI_MPI_STOP_V2);
	writel(val & ~XPON_XG_MBI_MPI_STOP_ALL,
	       p->xgpon + XPON_XG_MBI_MPI_STOP_V2);
	writel(0, p->xgpon + XPON_XG_US_PROF_VLD);

	/* Response time (in 64 upstream bit periods): 0x0551 XG, 0x1600 XGS. */
	val = readl(p->xgpon + XPON_XG_RSP_TIME);
	val = (val & ~XPON_XG_RSP_TIME_MASK) |
	      (mode == AIROHA_PON_XGSPON ? XPON_XG_RSP_TIME_XGSPON :
					   XPON_XG_RSP_TIME_XGPON);
	writel(val, p->xgpon + XPON_XG_RSP_TIME);

	/*
	 * Software-reply mode (default) keeps the O23_O4_PLOAMU_CTRL bit0 set
	 * so SN/Ranging/ACK all flow through the PLOAMU FIFO and the MAC pops
	 * each reply.  Hardware-burst mode clears it for cycle-accurate O2/O3
	 * SN and O4 Ranging bursts but strands the O5 software ACK.
	 */
	xpon_xg_set_ploamu_reply_path_unlocked(p);

	/* Enable hardware OMCI MIC generation/verification; O5.2 idle-only
	 * is optional so the software ranging-ACK burst can be tested. */
	xpon_xg_program_dbg_caps_unlocked(p);

	/* Disable uncontrolled auto TX late resync (software manages resync). */
	val = readl(p->xgpon + XPON_XG_DBG_RESYNC);
	writel(val & ~XPON_XG_DBG_TX_LATE_EN, p->xgpon + XPON_XG_DBG_RESYNC);

	/* Apply stock BWmap check control baseline to avoid spurious BWM_ERR. */
	if (READ_ONCE(xgpon_stock_bwmap))
		writel(XPON_XG_STOCK_BWM_CHK_CTRL,
		       p->xgpon + XPON_XG_DBG_BWM_CHK_CTRL);
	p->xg_fifo_err_masked = false;

	dev_info(p->dev,
		 "XG(S)-PON DBG caps: cap=0x%08x o52_idle_only=%d sw_reply=%d\n",
		 readl(p->xgpon + XPON_XG_DBG_CAP_SETTING),
		 READ_ONCE(xgpon_o52_idle_only) ? 1 : 0,
		 READ_ONCE(xgpon_sw_reply) ? 1 : 0);

	xpon_xg_program_identity_unlocked(p);
	xpon_xg_reset_data_keys_unlocked(p);
	writel(XPON_XG_BROADCAST_ONU_ID, p->xgpon + XPON_XG_ONU_ID);
	xpon_xg_clear_nondefault_tconts(p);

	p->onu_id = XPON_XG_BROADCAST_ONU_ID;
	p->omci_gem = 0;
	p->omci_gem_set = false;
	p->xg_eqd = 0;
	p->xg_profile_ready = false;
	p->xg_keys_ready = false;
	p->xg_tx_armed = false;
	p->xg_pon_tag0 = 0;
	p->xg_pon_tag1 = 0;

	cancel_delayed_work(&p->to1_work);
	xpon_xg_set_onu_state_unlocked(p, XPON_XG_ACT_ST_O2_3);

	/* Drain any stale words left in PLOAMd FIFO and clear W1C error flags. */
	while ((readl(p->xgpon + XPON_XG_PLOAMD_FIFO) &
		XPON_PLOAMD_FIFO_USED_MASK) >= XPON_XG_PLOAMD_WORDS) {
		unsigned int i;

		for (i = 0; i < XPON_XG_PLOAMD_WORDS; i++)
			(void)readl(p->xgpon + XPON_XG_PLOAMD_RDATA);
	}
	xpon_xg_clear_err_regs(p);

	dev_info(p->dev,
		 "XG(S)-PON MAC initialized (mode=%u rsp=0x%x cap=0x%x state=O2/3)\n",
		 mode, readl(p->xgpon + XPON_XG_RSP_TIME) & XPON_XG_RSP_TIME_MASK,
		 readl(p->xgpon + XPON_XG_DBG_CAP_SETTING));
}

void xpon_xg_handle_ploamd_unlocked(struct airoha_xpon_dev *p)
{
	unsigned int msg;

	for (msg = 0; msg < XPON_XG_PLOAMD_MAX_DRAIN; msg++) {
		u8 b[XPON_XG_PLOAMD_BYTES];
		u32 fifo, i;
		u16 dst;
		int ret = -EOPNOTSUPP;

		fifo = readl(p->xgpon + XPON_XG_PLOAMD_FIFO);
		if ((fifo & XPON_PLOAMD_FIFO_USED_MASK) < XPON_XG_PLOAMD_WORDS)
			break;

		for (i = 0; i < XPON_XG_PLOAMD_WORDS; i++)
			put_unaligned_be32(readl(p->xgpon + XPON_XG_PLOAMD_RDATA),
					   b + i * 4);

		/* G.987.3 11.2.1: the dst field is a 10-bit ONU-ID; the
		 * upper 6 bits are reserved and must be ignored. */
		dst = get_unaligned_be16(b) & XPON_XG_ONU_ID_MASK;

		/* Hardware places the MIC verification verdict in byte 51 bit 0. */
		if (!(b[XPON_XG_PLOAMD_BYTES - 1] & BIT(0))) {
			dev_warn_ratelimited(p->dev,
				"XG(S)-PON PLOAMd MIC verdict fail: msg=0x%02x seq=%u dst=%u\n",
				b[2], b[3], dst);
			p->xg_ploamd_rej++;
			continue;
		}
		switch (b[2]) {
		case XPON_PLOAM_MSG_OVERHEAD_PROFILE:
			if (dst != p->onu_id && !xpon_xg_is_bcast(p, dst))
				ret = -EADDRNOTAVAIL;
			else {
				ret = xpon_xg_apply_profile(p, b);
				/* O5 unicast re-profile expects an ACK. */
				if (!ret &&
				    p->ploam_state == AIROHA_PLOAM_O5_OPERATION &&
				    dst == p->onu_id)
					ret = xpon_xg_send_ack(p, b[3],
							       XPON_XG_ACK_OK);
			}
			break;
		case XPON_PLOAM_MSG_ASSIGN_ONU_ID:
			ret = xpon_xg_accept_assign_onu_id(p, b);
			break;
		case XPON_PLOAM_MSG_RANGING_TIME:
			ret = xpon_xg_accept_ranging_time(p, b);
			break;
		case XPON_PLOAM_MSG_ASSIGN_ALLOC_ID:
			ret = xpon_xg_accept_alloc_id(p, b);
			break;
		case XPON_PLOAM_MSG_REQ_REGISTRATION:
			/*
			 * Registration-ID (LOID+Password) OLTs may request
			 * registration right after Assign_ONU-ID, i.e. already
			 * in O4 before Ranging_Time arrives.
			 */
			if ((p->ploam_state != AIROHA_PLOAM_O4_RANGING &&
			     p->ploam_state != AIROHA_PLOAM_O5_OPERATION) ||
			    dst != p->onu_id)
				ret = -EINVAL;
			else {
				ret = xpon_xg_send_registration(p, b[3]);
				if (!ret)
					dev_info(p->dev,
						 "XG(S)-PON Request_Registration seq=%u accepted; replying Registration (reg_id_len=%u line_state=%d)\n",
						 b[3], p->auth.reg_id_len,
						 p->line_state);
			}
			if (ret == -EACCES)
				ret = 0;
			break;
		case XPON_PLOAM_MSG_KEY_CONTROL:
			ret = xpon_xg_handle_key_control(p, b);
			break;
		case XPON_PLOAM_MSG_DEACTIVATE_ONU:
			if (dst == p->onu_id ||
			    dst == XPON_XG_BROADCAST_ONU_ID ||
			    dst == XPON_XG_ALL_ONU_ID) {
				/*
				 * G.987.3 DeactivateONU: octets 5-6 (b[4..5])
				 * are the two-byte reason code.  Dump the MAC
				 * TX counters before the reset path clears them.
				 */
				dev_info(p->dev,
					 "XG(S)-PON DeactivateONU payload: seq=%u reason=0x%02x%02x mic=%02x burst=%u ack_ploamu=%u ploamu_tx=%u rx_ploamd=%u\n",
					 b[3], b[4], b[5],
					 b[XPON_XG_PLOAMD_BYTES - 1],
					 readl(p->xgpon + XPON_XG_TX_BURST_CNT),
					 readl(p->xgpon + XPON_XG_TX_ACK_PLOAMU_CNT),
					 readl(p->xgpon + XPON_XG_TX_PLOAMU_CNT),
					 readl(p->xgpon + XPON_XG_RX_PLOAMD_CNT));
				xpon_xg_deactivate_unlocked(
					p, XPON_PLOAM_MSG_DEACTIVATE_ONU, false);
				ret = 0;
			} else {
				ret = -EINVAL;
			}
			break;
		case XPON_PLOAM_MSG_DISABLE_SN:
			/*
			 * G.987.3 11.3.3.5 Disable_SN mode code (octet 5):
			 * 0xFF = disable this ONU (serial in octets 5..12),
			 * 0x0F = disable all ONUs (no serial field),
			 * 0x00 = enable this ONU (serial in octets 5..12),
			 * 0xF0 = enable all ONUs.  The enable codes only act
			 * from O7.
			 */
			if (b[4] == 0xffU || b[4] == 0x0fU) {
				if (b[4] == 0x0fU ||
				    !xpon_xg_has_serial(p) ||
				    memcmp(b + 5, p->auth.serial, 8) == 0) {
					xpon_xg_deactivate_unlocked(
						p, XPON_PLOAM_MSG_DISABLE_SN, true);
					ret = 0;
				} else {
					ret = -EINVAL;
				}
			} else if ((b[4] == 0x00U || b[4] == 0xf0U) &&
				   p->ploam_state == AIROHA_PLOAM_O7_EMERGENCY &&
				   (b[4] == 0xf0U ||
				    !xpon_xg_has_serial(p) ||
				    memcmp(b + 5, p->auth.serial, 8) == 0)) {
				xpon_xg_set_onu_state_unlocked(
					p, XPON_XG_ACT_ST_O2_3);
				ret = 0;
			} else {
				ret = -EINVAL;
			}
			break;
		default:
			if (p->ploam_state == AIROHA_PLOAM_O5_OPERATION &&
			    dst == p->onu_id && b[2] != 0U) {
				dev_info_ratelimited(p->dev,
					"XG(S)-PON unsupported unicast PLOAMd msg=0x%02x seq=%u; replying ACK(0x03)\n",
					b[2], b[3]);
				ret = xpon_xg_send_ack(p, b[3],
						       XPON_XG_ACK_UNKNOWN_MSG);
			} else {
				ret = -EOPNOTSUPP;
			}
			break;
		}

		if (!ret)
			p->xg_ploamd_ok++;
		else {
			dev_warn_ratelimited(p->dev,
				"XG(S)-PON PLOAMd msg=0x%02x seq=%u dst=%u rejected (%d)\n",
				b[2], b[3], dst, ret);
			p->xg_ploamd_rej++;
		}

		if (fifo & XPON_XG_PLOAMD_FIFO_OVERRUN)
			dev_warn_ratelimited(p->dev,
				"XG(S)-PON PLOAMd FIFO overrun\n");
	}
}
