//! The three metadata words of the packet kinds 14 and 25 to 33, in the records of a partition
//! channel and of both device backends. The older kinds have theirs in `partition::codec`, `cuda`
//! and `metal`. A decoder returns `None` if the words belong to no header.

use crate::{
    PacketKind, RoceNackReason, RoceNsccAckHeader, RoceSelectiveNackHeader, RoceTrimmedHeader,
    TcpSackAckHeader,
};

/// Word 2 holds the packet size (bits `0..32`), the ECN echo (bit `32`), the reason (bits `33..35`)
/// and the retransmission flag (bit `35`). The kernels take all bits above the size for the ECN
/// echo, so a kernel that receives a reason or a retransmission must test bit `32` alone.
#[inline(always)]
pub(crate) const fn roce_selective_nack_words(header: RoceSelectiveNackHeader) -> [u64; 3] {
    [
        header.acknowledgment,
        header.echoed_sent_time_ns,
        header.acknowledged_bytes as u64
            | (header.ce_echo as u64) << 32
            | (header.reason as u64) << 33
            | (header.retransmission as u64) << 35,
    ]
}

#[inline(always)]
pub(crate) const fn roce_selective_nack_of_words(words: &[u64]) -> Option<RoceSelectiveNackHeader> {
    if words[2] >> 36 != 0 {
        return None;
    }
    let reason = match words[2] >> 33 & 3 {
        0 => RoceNackReason::Missing,
        1 => RoceNackReason::Trimmed,
        2 => RoceNackReason::TrimmedLastHop,
        _ => return None,
    };
    Some(RoceSelectiveNackHeader {
        acknowledgment: words[0],
        echoed_sent_time_ns: words[1],
        acknowledged_bytes: words[2] as u32,
        ce_echo: words[2] >> 32 & 1 != 0,
        reason,
        retransmission: words[2] >> 35 != 0,
    })
}

/// Word 2 holds the retransmission flag (bit `0`) and the last-hop flag (bit `1`).
pub(crate) const fn roce_trimmed_words(header: RoceTrimmedHeader) -> [u64; 3] {
    [
        header.psn,
        header.sent_time_ns,
        header.retransmission as u64 | (header.last_hop as u64) << 1,
    ]
}

pub(crate) const fn roce_trimmed_of_words(words: &[u64]) -> Option<RoceTrimmedHeader> {
    if words[2] > 3 {
        return None;
    }
    Some(RoceTrimmedHeader {
        psn: words[0],
        sent_time_ns: words[1],
        retransmission: words[2] & 1 != 0,
        last_hop: words[2] & 2 != 0,
    })
}

pub(crate) const fn roce_nscc_ack_words(header: RoceNsccAckHeader) -> [u64; 3] {
    [
        header.sack_bitmap,
        header.expected_ord as u64 | (header.rcvd_units as u64) << 32,
        header.stamp,
    ]
}

pub(crate) const fn roce_nscc_ack_of_words(words: &[u64]) -> Option<RoceNsccAckHeader> {
    let header = RoceNsccAckHeader {
        sack_bitmap: words[0],
        expected_ord: words[1] as u32,
        rcvd_units: (words[1] >> 32) as u32,
        stamp: words[2],
    };
    if header.valid() { Some(header) } else { None }
}

pub(crate) const fn tcp_sack_ack_words(header: TcpSackAckHeader) -> [u64; 3] {
    [
        header.acknowledgment,
        header.echoed_sent_time_ns,
        header.block_count as u64,
    ]
}

pub(crate) const fn tcp_sack_ack_of_words(words: &[u64]) -> Option<TcpSackAckHeader> {
    if words[2] > 4 {
        return None;
    }
    Some(TcpSackAckHeader {
        acknowledgment: words[0],
        echoed_sent_time_ns: words[1],
        block_count: words[2] as u8,
    })
}

/// The words of a Falcon packet of any kind.
pub(crate) const fn falcon_words(kind: PacketKind) -> [u64; 3] {
    match kind {
        PacketKind::FalconData(header) => falcon_data_words(header),
        PacketKind::FalconAck(header)
        | PacketKind::FalconExtendedAck(header)
        | PacketKind::FalconNack(header) => [header.acknowledgment, header.t1_ns, header.meta],
        _ => [0; 3],
    }
}

/// The Falcon packet of kind `code` with these words, or `None` for words that no packet has.
pub(crate) const fn falcon_of_words(code: u64, words: &[u64]) -> Option<PacketKind> {
    if code == 28 {
        return match falcon_data_of_words(words) {
            Some(header) => Some(PacketKind::FalconData(header)),
            None => None,
        };
    }
    if code > 31 {
        return match (code, words[0] | words[1] | words[2]) {
            (32, 0) => Some(PacketKind::FalconPacingTimer),
            (33, 0) => Some(PacketKind::FalconAckTimer),
            _ => None,
        };
    }
    if !crate::swift::ack_meta_valid(words[2]) {
        return None;
    }
    let header = crate::SwiftAckHeader {
        acknowledgment: words[0],
        t1_ns: words[1],
        meta: words[2],
    };
    match code {
        29 => Some(PacketKind::FalconAck(header)),
        30 => Some(PacketKind::FalconExtendedAck(header)),
        31 => Some(PacketKind::FalconNack(header)),
        _ => None,
    }
}

/// The bits AR and ER of a Falcon data packet are the two lowest ones of the third word.
const fn falcon_data_words(header: crate::falcon::FalconDataHeader) -> [u64; 3] {
    [
        header.psn as u64,
        header.t1_ns,
        header.ack_request as u64 | (header.eack_request as u64) << 1,
    ]
}

const fn falcon_data_of_words(words: &[u64]) -> Option<crate::falcon::FalconDataHeader> {
    if words[0] > u32::MAX as u64 || words[2] > 3 {
        return None;
    }
    Some(crate::falcon::FalconDataHeader {
        psn: words[0] as u32,
        ack_request: words[2] & 1 != 0,
        eack_request: words[2] & 2 != 0,
        t1_ns: words[1],
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The layout that both kernels read (`PK_META_2` of a selective NACK): without a reason and
    /// a retransmission, the word is that of a RoCE ACK.
    #[test]
    fn a_nack_without_a_reason_has_the_words_of_a_roce_ack() {
        for ce_echo in [false, true] {
            let words = roce_selective_nack_words(RoceSelectiveNackHeader {
                acknowledgment: 5,
                echoed_sent_time_ns: 6,
                acknowledged_bytes: u32::MAX,
                ce_echo,
                reason: RoceNackReason::Missing,
                retransmission: false,
            });
            assert_eq!(
                words,
                [5, 6, u64::from(u32::MAX) | u64::from(ce_echo) << 32]
            );
        }
    }

    #[test]
    fn words_that_belong_to_no_header_are_refused() {
        assert_eq!(roce_selective_nack_of_words(&[0, 0, 3 << 33]), None);
        assert_eq!(roce_selective_nack_of_words(&[0, 0, 1 << 36]), None);
        assert_eq!(roce_trimmed_of_words(&[0, 0, 4]), None);
        assert_eq!(roce_nscc_ack_of_words(&[0, 0, 1 << 44]), None);
        assert_eq!(tcp_sack_ack_of_words(&[0, 0, 5]), None);
    }
}
