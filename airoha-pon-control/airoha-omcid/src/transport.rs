// SPDX-License-Identifier: GPL-2.0-only
//! OMCC transport over the xPON `pon0` netdev.
//!
//! The xPON driver classifies EtherType 0x88e5 on the PON netdev as the OMCI
//! control channel and forwards it on the OMCI T-CONT/GEM with `oam=true` and
//! `nodrop=true`; received OMCI GEM payloads are delivered to the network
//! stack on the same netdev.  Userspace therefore speaks raw AF_PACKET
//! Ethernet frames whose payload is the G.988 OMCI PDU.

use std::ffi::c_void;
use std::fs;
use std::io;
use std::mem;
use std::time::{Duration, Instant};

use crate::error::Error;
use crate::omci;

pub const OMCI_ETHERTYPE: u16 = 0x88e5;
pub const DEFAULT_DESTINATION_MAC: [u8; 6] = [0xff; 6];

const AF_PACKET: i32 = 17;
const SOCK_RAW: i32 = 3;
const SOCK_CLOEXEC: i32 = 0x80000;
const PACKET_OUTGOING: u8 = 4;
const POLLIN: i16 = 0x0001;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct SockAddrLl {
    sll_family: u16,
    sll_protocol: u16,
    sll_ifindex: i32,
    sll_hatype: u16,
    sll_pkttype: u8,
    sll_halen: u8,
    sll_addr: [u8; 8],
}

#[repr(C)]
struct PollFd {
    fd: i32,
    events: i16,
    revents: i16,
}

type SockLen = u32;

extern "C" {
    fn socket(domain: i32, ty: i32, protocol: i32) -> i32;
    fn bind(fd: i32, addr: *const c_void, len: SockLen) -> i32;
    fn sendto(
        fd: i32,
        buf: *const c_void,
        len: usize,
        flags: i32,
        addr: *const c_void,
        addrlen: SockLen,
    ) -> isize;
    fn recvfrom(
        fd: i32,
        buf: *mut c_void,
        len: usize,
        flags: i32,
        addr: *mut c_void,
        addrlen: *mut SockLen,
    ) -> isize;
    fn close(fd: i32) -> i32;
    fn poll(fds: *mut PollFd, nfds: u64, timeout: i32) -> i32;
}

fn ifindex_of(netdev: &str) -> Result<i32, Error> {
    let path = format!("/sys/class/net/{netdev}/ifindex");
    let text = fs::read_to_string(&path)
        .map_err(|err| Error::HardwareUnavailable(format!("{path}: {err}")))?;
    text.trim()
        .parse::<i32>()
        .map_err(|_| Error::Protocol(format!("invalid ifindex in {path}")))
}

fn mac_of(netdev: &str) -> Result<[u8; 6], Error> {
    let path = format!("/sys/class/net/{netdev}/address");
    let text = fs::read_to_string(&path)
        .map_err(|err| Error::HardwareUnavailable(format!("{path}: {err}")))?;
    let digits: Vec<u8> = text
        .trim()
        .split(':')
        .map(|part| u8::from_str_radix(part, 16))
        .collect::<Result<_, _>>()
        .map_err(|_| Error::Protocol(format!("invalid MAC in {path}")))?;
    if digits.len() != 6 {
        return Err(Error::Protocol(format!("MAC in {path} is not six octets")));
    }
    let mut mac = [0u8; 6];
    mac.copy_from_slice(&digits);
    Ok(mac)
}

/// Baseline PDU length as delivered by the XG(S)-PON hardware when the
/// trailing 4-octet CRC32 is stripped (48 - 4).  The CPCS-SDU length field
/// 0x0028 at octets 42-43 is intact and anchors the reconstruction.
const BASELINE_NO_CRC_LEN: usize = 44;

/// Extract and trim an OMCI PDU from an Ethernet frame on the OMCC netdev.
/// Ethernet padding is removed using the baseline fixed length or the
/// extended message content-length field.  The XG(S)-PON QDMA delivery path
/// may strip the trailing 4-octet CRC32 from both message formats; a frame
/// that is exactly 4 octets short of the declared length is accepted and the
/// CRC is recomputed so downstream decoding sees a full-length PDU.
pub fn extract_omci_pdu(frame: &[u8]) -> Result<Vec<u8>, Error> {
    if frame.len() < 14 {
        return Err(Error::Protocol("Ethernet frame shorter than 14 bytes".into()));
    }
    let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
    if ethertype != OMCI_ETHERTYPE {
        return Err(Error::Protocol(format!(
            "Ethernet frame EtherType 0x{ethertype:04x} is not OMCI 0x{OMCI_ETHERTYPE:04x}"
        )));
    }
    let payload = &frame[14..];
    if payload.len() < 14 {
        return Err(Error::Protocol("OMCI payload shorter than 14 bytes".into()));
    }
    let pdu = match payload[3] {
        omci::DEVICE_ID_BASELINE => {
            if payload.len() >= omci::BASELINE_LEN {
                payload[..omci::BASELINE_LEN].to_vec()
            } else if payload.len() >= BASELINE_NO_CRC_LEN
                && u16::from_be_bytes([payload[42], payload[43]]) == 0x0028
            {
                // CRC-stripped delivery: header + content + CPCS-SDU length,
                // with the 4-octet CRC32 removed by the hardware.
                let mut pdu = payload[..BASELINE_NO_CRC_LEN].to_vec();
                let crc = omci::crc32_ieee(&pdu);
                pdu.extend_from_slice(&crc.to_be_bytes());
                pdu
            } else {
                return Err(Error::Protocol("truncated OMCI baseline frame".into()));
            }
        }
        omci::DEVICE_ID_EXTENDED => {
            let content_len = u16::from_be_bytes([payload[8], payload[9]]) as usize;
            let total = 10usize
                .checked_add(content_len)
                .and_then(|value| value.checked_add(4))
                .ok_or_else(|| Error::Protocol("OMCI extended length overflow".into()))?;
            if total > omci::EXTENDED_MAX_LEN {
                return Err(Error::Protocol("OMCI extended PDU exceeds 1980 bytes".into()));
            }
            if payload.len() >= total {
                payload[..total].to_vec()
            } else if payload.len() + 4 == total {
                // CRC-stripped delivery, same as the baseline case above.
                let mut pdu = payload.to_vec();
                let crc = omci::crc32_ieee(&pdu);
                pdu.extend_from_slice(&crc.to_be_bytes());
                pdu
            } else {
                return Err(Error::Protocol("truncated OMCI extended frame".into()));
            }
        }
        other => {
            return Err(Error::Protocol(format!("unknown OMCI device identifier 0x{other:02x}")));
        }
    };
    Ok(pdu)
}

pub trait OmciTransport {
    fn send_pdu(&mut self, pdu: &[u8]) -> Result<(), Error>;
    fn recv_pdu(&mut self, timeout: Duration) -> Result<Option<Vec<u8>>, Error>;
    fn local_mac(&self) -> [u8; 6];
}

pub struct AfPacketTransport {
    fd: i32,
    ifindex: i32,
    mac: [u8; 6],
    destination: [u8; 6],
}

impl AfPacketTransport {
    pub fn open(netdev: &str, destination: [u8; 6]) -> Result<Self, Error> {
        if netdev.is_empty() || netdev.len() > 15 || netdev.contains('/') {
            return Err(Error::InvalidInput(format!("invalid netdev name {netdev:?}")));
        }
        let ifindex = ifindex_of(netdev)?;
        let mac = mac_of(netdev)?;
        // SAFETY: fixed Linux AF_PACKET socket arguments; bind directly to OMCI_ETHERTYPE (0x88e5).
        let fd = unsafe {
            socket(AF_PACKET, SOCK_RAW | SOCK_CLOEXEC, i32::from(OMCI_ETHERTYPE.to_be()))
        };
        if fd < 0 {
            return Err(Error::HardwareUnavailable(format!(
                "AF_PACKET socket for {netdev}: {}",
                io::Error::last_os_error()
            )));
        }
        let bind_addr = SockAddrLl {
            sll_family: AF_PACKET as u16,
            sll_protocol: OMCI_ETHERTYPE.to_be(),
            sll_ifindex: ifindex,
            sll_hatype: 0,
            sll_pkttype: 0,
            sll_halen: 0,
            sll_addr: [0; 8],
        };
        // SAFETY: bind_addr is a valid sockaddr_ll and its size is passed.
        if unsafe { bind(fd, &bind_addr as *const SockAddrLl as *const c_void, mem::size_of::<SockAddrLl>() as SockLen) } < 0 {
            let err = io::Error::last_os_error();
            // SAFETY: fd is owned here.
            unsafe { close(fd) };
            return Err(Error::HardwareUnavailable(format!("bind {netdev}: {err}")));
        }
        Ok(Self { fd, ifindex, mac, destination })
    }

    pub fn fd(&self) -> i32 {
        self.fd
    }

    fn build_frame(&self, pdu: &[u8]) -> Vec<u8> {
        let mut frame = Vec::with_capacity(14 + pdu.len().max(46));
        frame.extend_from_slice(&self.destination);
        frame.extend_from_slice(&self.mac);
        frame.extend_from_slice(&OMCI_ETHERTYPE.to_be_bytes());
        frame.extend_from_slice(pdu);
        // Ethernet minimum frame without FCS is 60 bytes; the NIC appends the
        // FCS.  The receiver trims OMCI padding from the baseline length or
        // extended content length field.
        while frame.len() < 60 {
            frame.push(0);
        }
        frame
    }

    fn poll_ready(&self, timeout: Duration) -> Result<bool, Error> {
        let mut pfd = PollFd { fd: self.fd, events: POLLIN, revents: 0 };
        let millis = timeout.as_millis().min(i32::MAX as u128) as i32;
        loop {
            // SAFETY: pfd is a valid one-element pollfd array.
            let rc = unsafe { poll(&mut pfd, 1, millis) };
            if rc < 0 {
                let err = io::Error::last_os_error();
                if err.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(Error::Io(err));
            }
            return Ok(rc > 0 && (pfd.revents & POLLIN) != 0);
        }
    }
}

impl OmciTransport for AfPacketTransport {
    fn send_pdu(&mut self, pdu: &[u8]) -> Result<(), Error> {
        if pdu.len() > omci::EXTENDED_MAX_LEN {
            return Err(Error::InvalidInput("OMCI PDU exceeds 1980 bytes".into()));
        }
        let frame = self.build_frame(pdu);
        let dst = SockAddrLl {
            sll_family: AF_PACKET as u16,
            sll_protocol: 0,
            sll_ifindex: self.ifindex,
            sll_hatype: 0,
            sll_pkttype: 0,
            sll_halen: 6,
            sll_addr: [self.destination[0], self.destination[1], self.destination[2], self.destination[3], self.destination[4], self.destination[5], 0, 0],
        };
        // SAFETY: frame and dst are valid for the sendto call.
        let sent = unsafe {
            sendto(
                self.fd,
                frame.as_ptr() as *const c_void,
                frame.len(),
                0,
                &dst as *const SockAddrLl as *const c_void,
                mem::size_of::<SockAddrLl>() as SockLen,
            )
        };
        if sent < 0 {
            return Err(Error::Io(io::Error::last_os_error()));
        }
        if sent as usize != frame.len() {
            return Err(Error::Protocol("short AF_PACKET send".into()));
        }
        Ok(())
    }

    fn recv_pdu(&mut self, timeout: Duration) -> Result<Option<Vec<u8>>, Error> {
        let start = Instant::now();
        loop {
            let remaining = if timeout.is_zero() {
                Duration::from_millis(0)
            } else {
                timeout.saturating_sub(start.elapsed())
            };
            if !self.poll_ready(remaining)? {
                return Ok(None);
            }
            let mut buf = vec![0u8; 4096];
            let mut src = SockAddrLl::default();
            let mut src_len = mem::size_of::<SockAddrLl>() as SockLen;
            // SAFETY: buf and src are writable for their full declared lengths.
            let got = unsafe {
                recvfrom(
                    self.fd,
                    buf.as_mut_ptr() as *mut c_void,
                    buf.len(),
                    0,
                    &mut src as *mut SockAddrLl as *mut c_void,
                    &mut src_len,
                )
            };
            if got < 0 {
                let err = io::Error::last_os_error();
                if err.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(Error::Io(err));
            }
            buf.truncate(got as usize);
            if src.sll_pkttype == PACKET_OUTGOING {
                if !timeout.is_zero() && start.elapsed() >= timeout {
                    return Ok(None);
                }
                continue;
            }
            match extract_omci_pdu(&buf) {
                Ok(pdu) => return Ok(Some(pdu)),
                Err(_) => {
                    if !timeout.is_zero() && start.elapsed() >= timeout {
                        return Ok(None);
                    }
                }
            }
        }
    }

    fn local_mac(&self) -> [u8; 6] {
        self.mac
    }
}

impl Drop for AfPacketTransport {
    fn drop(&mut self) {
        // SAFETY: fd is owned by AfPacketTransport and closed once.
        unsafe { close(self.fd) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ethernet(payload: &[u8]) -> Vec<u8> {
        let mut frame = vec![0xaa; 6];
        frame.extend_from_slice(&[0xbb; 6]);
        frame.extend_from_slice(&OMCI_ETHERTYPE.to_be_bytes());
        frame.extend_from_slice(payload);
        frame
    }

    #[test]
    fn extracts_baseline_pdu_and_trims_ethernet_padding() {
        let msg = omci::OmciMessage::get(256, 0, 0x22, 0x8000);
        let pdu = msg.encode().unwrap();
        let mut frame = ethernet(&pdu);
        frame.extend_from_slice(&[0u8; 12]);
        let extracted = extract_omci_pdu(&frame).unwrap();
        assert_eq!(extracted, pdu);
        let decoded = omci::OmciMessage::decode(&extracted).unwrap();
        assert_eq!(decoded.transaction_id, msg.transaction_id);
        assert_eq!(decoded.action, msg.action);
        assert_eq!(&decoded.content[..2], &[0x80, 0x00]);
    }

    #[test]
    fn extracts_extended_pdu_without_padding() {
        let mut msg = omci::OmciMessage::get(171, 1, 0x23, 0x0400);
        msg.extended = true;
        msg.device_id = omci::DEVICE_ID_EXTENDED;
        msg.content = vec![0x11; 40];
        let pdu = msg.encode().unwrap();
        let mut frame = ethernet(&pdu);
        while frame.len() < 60 {
            frame.push(0);
        }
        assert_eq!(extract_omci_pdu(&frame).unwrap(), pdu);
    }

    #[test]
    fn accepts_baseline_pdu_with_stripped_crc() {
        let msg = omci::OmciMessage::get(301, 0, 0x22, 0x8001);
        let pdu = msg.encode().unwrap();
        assert_eq!(pdu.len(), omci::BASELINE_LEN);
        // Simulate the XG(S)-PON QDMA delivery that strips the CRC32.
        let frame = ethernet(&pdu[..BASELINE_NO_CRC_LEN]);
        let extracted = extract_omci_pdu(&frame).unwrap();
        assert_eq!(extracted.len(), omci::BASELINE_LEN);
        assert_eq!(
            &extracted[..BASELINE_NO_CRC_LEN],
            &pdu[..BASELINE_NO_CRC_LEN]
        );
        let decoded = omci::OmciMessage::decode(&extracted).unwrap();
        assert_eq!(decoded.transaction_id, msg.transaction_id);
        assert!(omci::OmciMessage::integrity_valid(&extracted));

        // Without the 0x0028 CPCS-SDU length anchor the frame stays rejected.
        let mut bad = pdu[..BASELINE_NO_CRC_LEN].to_vec();
        bad[43] = 0x27;
        let frame = ethernet(&bad);
        assert!(extract_omci_pdu(&frame).is_err());
    }

    #[test]
    fn accepts_extended_pdu_with_stripped_crc() {
        let mut msg = omci::OmciMessage::get(302, 1, 0x23, 0x0401);
        msg.extended = true;
        msg.device_id = omci::DEVICE_ID_EXTENDED;
        msg.content = vec![0x22; 40];
        let pdu = msg.encode().unwrap();
        let frame = ethernet(&pdu[..pdu.len() - 4]);
        let extracted = extract_omci_pdu(&frame).unwrap();
        assert_eq!(extracted, pdu);
        let decoded = omci::OmciMessage::decode(&extracted).unwrap();
        assert!(decoded.extended);
        assert_eq!(decoded.content.len(), 40);
        assert!(omci::OmciMessage::integrity_valid(&extracted));
    }

    #[test]
    fn rejects_other_ethertypes_and_truncated_pdus() {
        let mut frame = ethernet(&[0u8; 48]);
        frame[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
        assert!(extract_omci_pdu(&frame).is_err());
        let mut frame = ethernet(&[0u8; 16]);
        frame[14 + 3] = omci::DEVICE_ID_BASELINE;
        assert!(extract_omci_pdu(&frame).is_err());
    }
}
