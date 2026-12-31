//! Host codec for the 11-word channel record.
//!
//! A cross-partition event travels as the record the device keeps in a channel ring
//! (`device_event_record`'s channel class), so one format runs from a producer of either kind to a
//! consumer of either kind:
//!
//! ```text
//! [time, phase, origin node, origin seq, payload (= packet id), flow, size,
//!  kind word (packet-kind code | ECN flag << 63), meta0, meta1, meta2]
//! ```
//!
//! The target LP and the event kind are implicit: the channel names the target, and a channel
//! carries only `RemoteArrival` events. The encoder therefore rejects any other event kind, and a
//! packet whose id differs from the event's payload (the record keeps one word for both). The
//! decoder checks the arrival phase, packet kind and metadata before import.

use crate::device_event_record::CHANNEL_EVENT_WORDS;
use crate::packet_words;
use crate::scalar::ExecutionError;
use crate::{
    CreditReturnHeader, Event, EventKey, EventKind, FlowId, HpccDataHeader, LinkId, NodeId,
    PacketDescriptor, PacketKind, PayloadId, PfcHeader, RoceAckHeader, RoceDataHeader,
    RoceSelectiveAckHeader, SwiftAckHeader, SwiftDataHeader, TcpAckHeader, TcpDataHeader,
};

/// Words of one channel record.
pub const CHANNEL_RECORD_WORDS: usize = CHANNEL_EVENT_WORDS;

/// The ECN flag of the record's kind word (the device's `PACKET_ECN_FLAG`).
const PACKET_ECN_FLAG: u64 = 1 << 63;
const PACKET_KIND_MASK: u64 = !PACKET_ECN_FLAG;
const ARRIVAL_PHASE: u16 = crate::event_phase(EventKind::RemoteArrival);

/// Encodes one cross-LP event and its packet as a channel record.
pub(crate) fn encode_channel_record(
    event: Event,
    packet: PacketDescriptor,
) -> Result<[u64; CHANNEL_RECORD_WORDS], ExecutionError> {
    if event.kind != EventKind::RemoteArrival || event.key.phase != ARRIVAL_PHASE {
        return Err(ExecutionError::InvalidFrame(
            "a channel record carries only a RemoteArrival",
        ));
    }
    if event.payload != packet.id {
        return Err(ExecutionError::InvalidFrame(
            "a channel record's payload is its packet's id",
        ));
    }
    let metadata = packet_metadata(packet.kind);
    Ok([
        event.key.time_ns,
        u64::from(event.key.phase),
        event.key.origin_node.0,
        event.key.origin_seq,
        packet.id.0,
        packet.flow.0,
        packet.size_bytes,
        u64::from(packet.kind.code())
            | if packet.ecn_marked {
                PACKET_ECN_FLAG
            } else {
                0
            },
        metadata[0],
        metadata[1],
        metadata[2],
    ])
}

/// Decodes one channel record delivered to `target`, the channel's consumer LP.
pub(crate) fn decode_channel_record(
    words: &[u64],
    target: NodeId,
) -> Result<(Event, PacketDescriptor), ExecutionError> {
    if words.len() != CHANNEL_RECORD_WORDS {
        return Err(ExecutionError::InvalidFrame(
            "a channel record has eleven words",
        ));
    }
    let key = record_key(words)?;
    let packet = PacketDescriptor {
        id: PayloadId(words[4]),
        flow: FlowId(words[5]),
        size_bytes: words[6],
        ecn_marked: words[7] & PACKET_ECN_FLAG != 0,
        kind: decode_packet_kind(words[7] & PACKET_KIND_MASK, &words[8..11])?,
    };
    Ok((
        Event {
            key,
            target,
            kind: EventKind::RemoteArrival,
            payload: packet.id,
        },
        packet,
    ))
}

/// The key words of a channel record.
pub(crate) fn record_key(words: &[u64]) -> Result<EventKey, ExecutionError> {
    if words[1] != u64::from(ARRIVAL_PHASE) {
        return Err(ExecutionError::InvalidFrame(
            "a record has the wrong arrival phase",
        ));
    }
    Ok(EventKey {
        time_ns: words[0],
        phase: ARRIVAL_PHASE,
        origin_node: NodeId(words[2]),
        origin_seq: words[3],
    })
}

/// The three metadata words of a packet kind: the device's `packet_metadata`.
fn packet_metadata(kind: PacketKind) -> [u64; 3] {
    match kind {
        PacketKind::Data
        | PacketKind::Feedback
        | PacketKind::RocePacingTimer
        | PacketKind::StageNotify
        | PacketKind::SwiftPacingTimer
        | PacketKind::SwiftDrainTimer
        | PacketKind::HpccPacingTimer
        | PacketKind::TcpPacingTimer => [0; 3],
        PacketKind::TcpData(header) => [
            header.sequence,
            header.sent_time_ns,
            u64::from(header.retransmission),
        ],
        PacketKind::TcpAck(header) => [
            header.acknowledgment,
            header.acknowledged_bytes,
            header.echoed_sent_time_ns,
        ],
        PacketKind::Pfc(header) => [
            header.controlled_link.0,
            u64::from(header.priority),
            u64::from(header.pause),
        ],
        PacketKind::CreditReturn(header) => [header.controlled_link.0, header.credits, 0],
        PacketKind::RoceData(header) => [
            header.psn,
            header.sent_time_ns,
            u64::from(header.retransmission),
        ],
        PacketKind::RoceAck(header)
        | PacketKind::RoceNack(header)
        | PacketKind::HpccAck(header)
        | PacketKind::HpccNack(header) => [
            header.acknowledgment,
            header.echoed_sent_time_ns,
            u64::from(header.acknowledged_bytes) | u64::from(header.ce_echo) << 32,
        ],
        PacketKind::HpccData(header) => [
            header.psn,
            header.sent_time_ns,
            u64::from(header.payload_bytes) | u64::from(header.retransmission) << 32,
        ],
        PacketKind::RoceSelectiveAck(header) => [
            header.acknowledgment,
            header.sack_bitmap,
            u64::from(header.trigger_offset as u32)
                | (u64::from(header.sack_offset) << 32)
                | (u64::from(header.ce_echo) << 48),
        ],
        PacketKind::SwiftData(header) => [
            header.psn,
            header.t1_ns,
            u64::from(header.retransmission) | (u64::from(header.departed) << 1),
        ],
        PacketKind::SwiftAck(header)
        | PacketKind::SwiftNack(header)
        | PacketKind::SwiftResourceNack(header) => {
            [header.acknowledgment, header.t1_ns, header.meta]
        }
        PacketKind::RoceSelectiveNack(header) => packet_words::roce_selective_nack_words(header),
        PacketKind::RoceTrimmed(header) => packet_words::roce_trimmed_words(header),
        PacketKind::RoceNsccAck(header) => packet_words::roce_nscc_ack_words(header),
        PacketKind::TcpSackAck(header) => packet_words::tcp_sack_ack_words(header),
        PacketKind::FalconData(_)
        | PacketKind::FalconAck(_)
        | PacketKind::FalconExtendedAck(_)
        | PacketKind::FalconNack(_)
        | PacketKind::FalconPacingTimer
        | PacketKind::FalconAckTimer => packet_words::falcon_words(kind),
    }
}

/// Decodes the device packet kind and checks that flag words are canonical.
fn decode_packet_kind(code: u64, metadata: &[u64]) -> Result<PacketKind, ExecutionError> {
    let roce_ack = || {
        (metadata[2] >> 33 == 0)
            .then(|| RoceAckHeader {
                acknowledgment: metadata[0],
                echoed_sent_time_ns: metadata[1],
                acknowledged_bytes: metadata[2] as u32,
                ce_echo: metadata[2] >> 32 != 0,
            })
            .ok_or(ExecutionError::InvalidFrame(
                "a RoCE ACK's size word is corrupt",
            ))
    };
    let roce_selective_ack = || {
        (metadata[2] >> 49 == 0)
            .then(|| RoceSelectiveAckHeader {
                acknowledgment: metadata[0],
                sack_bitmap: metadata[1],
                trigger_offset: metadata[2] as u32 as i32,
                sack_offset: (metadata[2] >> 32) as u16,
                ce_echo: (metadata[2] >> 48) & 1 != 0,
            })
            .ok_or(ExecutionError::InvalidFrame(
                "a selective RoCE ACK's metadata word is corrupt",
            ))
    };
    let corrupt = ExecutionError::InvalidFrame("a record's packet kind or its metadata is invalid");
    match code {
        0 => Ok(PacketKind::Data),
        1 => Ok(PacketKind::Feedback),
        2 if metadata[2] <= 1 => Ok(PacketKind::TcpData(TcpDataHeader {
            sequence: metadata[0],
            sent_time_ns: metadata[1],
            retransmission: metadata[2] != 0,
        })),
        3 => Ok(PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: metadata[0],
            acknowledged_bytes: metadata[1],
            echoed_sent_time_ns: metadata[2],
        })),
        4 if metadata[1] < 8 && metadata[2] <= 1 => Ok(PacketKind::Pfc(PfcHeader {
            controlled_link: LinkId(metadata[0]),
            priority: metadata[1] as u8,
            pause: metadata[2] != 0,
        })),
        7 if metadata[2] <= 1 => Ok(PacketKind::RoceData(RoceDataHeader {
            psn: metadata[0],
            sent_time_ns: metadata[1],
            retransmission: metadata[2] != 0,
        })),
        8 => roce_ack().map(PacketKind::RoceAck),
        9 => roce_ack().map(PacketKind::RoceNack),
        10 if metadata == [0, 0, 0] => Ok(PacketKind::RocePacingTimer),
        11 if metadata == [0, 0, 0] => Ok(PacketKind::StageNotify),
        12 if metadata[1] != 0 && metadata[2] == 0 => {
            Ok(PacketKind::CreditReturn(CreditReturnHeader {
                controlled_link: LinkId(metadata[0]),
                credits: metadata[1],
            }))
        }
        13 => roce_selective_ack().map(PacketKind::RoceSelectiveAck),
        14 => packet_words::roce_selective_nack_of_words(metadata)
            .map(PacketKind::RoceSelectiveNack)
            .ok_or(corrupt),
        15 if metadata[2] <= 3 => Ok(PacketKind::SwiftData(SwiftDataHeader {
            psn: metadata[0],
            t1_ns: metadata[1],
            retransmission: (metadata[2] & 1) != 0,
            departed: (metadata[2] & 2) != 0,
        })),
        16 if crate::swift::ack_meta_valid(metadata[2]) => {
            Ok(PacketKind::SwiftAck(SwiftAckHeader {
                acknowledgment: metadata[0],
                t1_ns: metadata[1],
                meta: metadata[2],
            }))
        }
        17 if crate::swift::ack_meta_valid(metadata[2]) => {
            Ok(PacketKind::SwiftNack(SwiftAckHeader {
                acknowledgment: metadata[0],
                t1_ns: metadata[1],
                meta: metadata[2],
            }))
        }
        18 if crate::swift::ack_meta_valid(metadata[2]) => {
            Ok(PacketKind::SwiftResourceNack(SwiftAckHeader {
                acknowledgment: metadata[0],
                t1_ns: metadata[1],
                meta: metadata[2],
            }))
        }
        19 if metadata == [0, 0, 0] => Ok(PacketKind::SwiftPacingTimer),
        20 if metadata == [0, 0, 0] => Ok(PacketKind::SwiftDrainTimer),
        21 if metadata[2] >> 33 == 0 => Ok(PacketKind::HpccData(HpccDataHeader {
            psn: metadata[0],
            sent_time_ns: metadata[1],
            payload_bytes: metadata[2] as u32,
            retransmission: metadata[2] >> 32 != 0,
        })),
        22 => roce_ack().map(PacketKind::HpccAck),
        23 => roce_ack().map(PacketKind::HpccNack),
        24 if metadata == [0, 0, 0] => Ok(PacketKind::HpccPacingTimer),
        25 => packet_words::roce_trimmed_of_words(metadata)
            .map(PacketKind::RoceTrimmed)
            .ok_or(corrupt),
        26 => packet_words::roce_nscc_ack_of_words(metadata)
            .map(PacketKind::RoceNsccAck)
            .ok_or(corrupt),
        27 => packet_words::tcp_sack_ack_of_words(metadata)
            .map(PacketKind::TcpSackAck)
            .ok_or(corrupt),
        34 if metadata == [0, 0, 0] => Ok(PacketKind::TcpPacingTimer),
        28..=33 => packet_words::falcon_of_words(code, metadata).ok_or(corrupt),
        _ => Err(corrupt),
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{
        RoceNackReason, RoceNsccAckHeader, RoceSelectiveNackHeader, RoceTrimmedHeader,
        TcpSackAckHeader,
    };

    /// One packet of every kind code (0 to 27, codes 5 and 6 reserved), with non-zero metadata where the
    /// kind has any, and the synthetic descriptor the device readback builds for a TCP timeout
    /// (`cuda.rs` `timer_packet_for`: no flow, zero bytes, a retransmitted `TcpData`).
    pub(crate) fn every_packet_kind() -> Vec<PacketDescriptor> {
        let falcon = SwiftAckHeader {
            acknowledgment: crate::falcon::reply_word(3, 1),
            t1_ns: 4_444,
            meta: crate::swift::pack_ack_meta(777, 5, true),
        };
        let kinds = [
            PacketKind::Data,
            PacketKind::Feedback,
            PacketKind::TcpData(TcpDataHeader {
                sequence: 9_000,
                sent_time_ns: 1_234,
                retransmission: true,
            }),
            PacketKind::TcpAck(TcpAckHeader {
                acknowledgment: 18_000,
                acknowledged_bytes: 9_000,
                echoed_sent_time_ns: 1_111,
            }),
            PacketKind::Pfc(PfcHeader {
                controlled_link: LinkId(17),
                priority: 3,
                pause: true,
            }),
            PacketKind::RoceData(RoceDataHeader {
                psn: 72_000,
                sent_time_ns: 2_222,
                retransmission: false,
            }),
            PacketKind::RoceAck(RoceAckHeader {
                acknowledgment: 81_000,
                echoed_sent_time_ns: 3_333,
                acknowledged_bytes: 9_000,
                ce_echo: true,
            }),
            PacketKind::RoceNack(RoceAckHeader {
                acknowledgment: 63_000,
                echoed_sent_time_ns: 4_444,
                acknowledged_bytes: 64,
                ce_echo: false,
            }),
            PacketKind::RocePacingTimer,
            PacketKind::StageNotify,
            PacketKind::CreditReturn(CreditReturnHeader {
                controlled_link: LinkId(29),
                credits: 4,
            }),
            PacketKind::RoceSelectiveAck(RoceSelectiveAckHeader {
                acknowledgment: 72_000,
                sack_bitmap: 0x0000_0000_0000_0005,
                trigger_offset: 2,
                sack_offset: 0,
                ce_echo: true,
            }),
            PacketKind::RoceSelectiveNack(RoceSelectiveNackHeader {
                acknowledgment: 63_000,
                echoed_sent_time_ns: 0,
                acknowledged_bytes: 64,
                ce_echo: true,
                reason: RoceNackReason::TrimmedLastHop,
                retransmission: true,
            }),
            PacketKind::SwiftData(SwiftDataHeader {
                psn: 8_000,
                t1_ns: 12_345,
                retransmission: true,
                departed: true,
            }),
            PacketKind::SwiftAck(SwiftAckHeader {
                acknowledgment: 16_000,
                t1_ns: 12_345,
                meta: crate::swift::pack_ack_meta(500, 7, true),
            }),
            PacketKind::SwiftNack(SwiftAckHeader {
                acknowledgment: 8_000,
                t1_ns: 12_345,
                meta: crate::swift::pack_ack_meta(600, 3, true),
            }),
            PacketKind::SwiftResourceNack(SwiftAckHeader {
                acknowledgment: 8_000,
                t1_ns: 12_345,
                meta: crate::swift::pack_ack_meta(700, 31, true),
            }),
            PacketKind::SwiftPacingTimer,
            PacketKind::SwiftDrainTimer,
            PacketKind::HpccData(HpccDataHeader {
                psn: 9_000,
                sent_time_ns: 5_555,
                payload_bytes: 1_000,
                retransmission: true,
            }),
            PacketKind::HpccAck(RoceAckHeader {
                acknowledgment: 9_000,
                echoed_sent_time_ns: 5_555,
                acknowledged_bytes: 1_000,
                ce_echo: false,
            }),
            PacketKind::HpccNack(RoceAckHeader {
                acknowledgment: 9_000,
                echoed_sent_time_ns: 5_555,
                acknowledged_bytes: 1_000,
                ce_echo: true,
            }),
            PacketKind::HpccPacingTimer,
            PacketKind::RoceTrimmed(RoceTrimmedHeader {
                psn: 72_000,
                sent_time_ns: 2_222,
                retransmission: false,
                last_hop: true,
            }),
            PacketKind::RoceNsccAck(RoceNsccAckHeader {
                sack_bitmap: u64::MAX,
                expected_ord: 7,
                rcvd_units: u32::MAX,
                stamp: 0xfffe_0fff_ffff_ffff,
            }),
            PacketKind::TcpSackAck(TcpSackAckHeader {
                acknowledgment: 18_000,
                echoed_sent_time_ns: 1_111,
                block_count: 4,
            }),
            PacketKind::FalconData(crate::falcon::FalconDataHeader {
                psn: 7,
                ack_request: true,
                eack_request: false,
                t1_ns: 5_555,
            }),
            PacketKind::FalconAck(falcon),
            PacketKind::FalconExtendedAck(falcon),
            PacketKind::FalconNack(falcon),
            PacketKind::FalconPacingTimer,
            PacketKind::FalconAckTimer,
            PacketKind::TcpPacingTimer,
        ];
        let mut packets = kinds
            .into_iter()
            .enumerate()
            .map(|(index, kind)| PacketDescriptor {
                id: PayloadId(1_000 + index as u64),
                flow: FlowId(index as u64),
                size_bytes: 64 + index as u64,
                ecn_marked: index % 2 == 0,
                kind,
            })
            .collect::<Vec<_>>();
        packets.push(PacketDescriptor {
            id: PayloadId(77),
            flow: FlowId(u64::MAX),
            size_bytes: 0,
            ecn_marked: false,
            kind: PacketKind::TcpData(TcpDataHeader {
                sequence: 0,
                sent_time_ns: 5_000,
                retransmission: true,
            }),
        });
        packets
    }

    pub(crate) fn arrival(packet: PacketDescriptor, target: u64, seq: u64) -> Event {
        Event {
            key: EventKey {
                time_ns: 10_000 + seq,
                phase: ARRIVAL_PHASE,
                origin_node: NodeId(5),
                origin_seq: seq,
            },
            target: NodeId(target),
            kind: EventKind::RemoteArrival,
            payload: packet.id,
        }
    }

    #[test]
    fn every_packet_kind_round_trips_through_a_channel_record() {
        for (seq, packet) in every_packet_kind().into_iter().enumerate() {
            let event = arrival(packet, 9, seq as u64);
            let words = encode_channel_record(event, packet).expect("encodes");
            assert_eq!(words.len(), CHANNEL_RECORD_WORDS);
            assert_eq!(
                decode_channel_record(&words, NodeId(9)).expect("decodes"),
                (event, packet),
                "{packet:?}"
            );
            assert_eq!(record_key(&words).expect("key"), event.key);
        }
    }

    #[test]
    fn the_record_layout_is_the_device_channel_record() {
        let packet = every_packet_kind()[6];
        let event = arrival(packet, 9, 4);
        let words = encode_channel_record(event, packet).expect("encodes");
        assert_eq!(
            words,
            [
                10_004,
                0,
                5,
                4,
                packet.id.0,
                packet.flow.0,
                packet.size_bytes,
                8 | (1 << 63),
                81_000,
                3_333,
                9_000 | 1 << 32,
            ]
        );
    }

    #[test]
    fn only_arrivals_of_their_own_packet_encode() {
        let packet = every_packet_kind()[0];
        for kind in [
            EventKind::PacketArrival,
            EventKind::TxReady,
            EventKind::TxComplete,
            EventKind::RetransmissionTimeout,
            EventKind::PacingTimer,
        ] {
            let event = Event {
                kind,
                ..arrival(packet, 9, 0)
            };
            assert!(matches!(
                encode_channel_record(event, packet),
                Err(ExecutionError::InvalidFrame(_))
            ));
        }
        let mut wrong_phase = arrival(packet, 9, 0);
        wrong_phase.key.phase = crate::event_phase(EventKind::PacingTimer);
        assert!(matches!(
            encode_channel_record(wrong_phase, packet),
            Err(ExecutionError::InvalidFrame(_))
        ));
        let other = Event {
            payload: PayloadId(packet.id.0 + 1),
            ..arrival(packet, 9, 0)
        };
        assert!(matches!(
            encode_channel_record(other, packet),
            Err(ExecutionError::InvalidFrame(_))
        ));
    }

    #[test]
    fn malformed_records_are_rejected() {
        let packet = every_packet_kind()[4];
        let words = encode_channel_record(arrival(packet, 9, 0), packet).expect("encodes");
        let reject = |mutate: &dyn Fn(&mut [u64; CHANNEL_RECORD_WORDS])| {
            let mut bad = words;
            mutate(&mut bad);
            assert!(matches!(
                decode_channel_record(&bad, NodeId(9)),
                Err(ExecutionError::InvalidFrame(_))
            ));
        };
        reject(&|bad| bad[1] = u64::from(u16::MAX) + 1);
        for code in [5, 6] {
            reject(&|bad| {
                bad[7] = code;
                bad[8..].fill(0);
            });
        }
        reject(&|bad| bad[7] = 34);
        reject(&|bad| bad[9] = 8);
        reject(&|bad| bad[10] = 2);
        let selective_ack = every_packet_kind()[11];
        assert!(matches!(
            selective_ack.kind,
            PacketKind::RoceSelectiveAck(_)
        ));
        let sack_words = encode_channel_record(arrival(selective_ack, 9, 0), selective_ack)
            .expect("selective ack encodes");
        let mut bad_sack = sack_words;
        bad_sack[10] |= 1 << 49;
        assert!(matches!(
            decode_channel_record(&bad_sack, NodeId(9)),
            Err(ExecutionError::InvalidFrame(_))
        ));
        let selective_nack = every_packet_kind()[12];
        assert!(matches!(
            selective_nack.kind,
            PacketKind::RoceSelectiveNack(_)
        ));
        let snack_words = encode_channel_record(arrival(selective_nack, 9, 0), selective_nack)
            .expect("selective nack encodes");
        let mut bad_snack = snack_words;
        bad_snack[10] |= 1 << 33;
        assert!(matches!(
            decode_channel_record(&bad_snack, NodeId(9)),
            Err(ExecutionError::InvalidFrame(_))
        ));
        let credit = every_packet_kind()[10];
        assert!(matches!(credit.kind, PacketKind::CreditReturn(_)));
        let credit_words =
            encode_channel_record(arrival(credit, 9, 0), credit).expect("credit encodes");
        let reject_credit = |mutate: &dyn Fn(&mut [u64; CHANNEL_RECORD_WORDS])| {
            let mut bad = credit_words;
            mutate(&mut bad);
            assert!(matches!(
                decode_channel_record(&bad, NodeId(9)),
                Err(ExecutionError::InvalidFrame(_))
            ));
        };
        reject_credit(&|bad| bad[9] = 0);
        reject_credit(&|bad| bad[10] = 1);
        assert!(matches!(
            decode_channel_record(&words[..10], NodeId(9)),
            Err(ExecutionError::InvalidFrame(_))
        ));
    }
}
