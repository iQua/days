//! The host codec of the 11-word channel record (P17 partition design §2.3.5).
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
//! decoder is the inverse and validates what the device's readback decoder validates (the packet
//! kind codes and their metadata words).

use crate::device_event_record::CHANNEL_EVENT_WORDS;
use crate::scalar::ExecutionError;
use crate::{Event, EventKey, EventKind, NodeId, PacketDescriptor};

/// Words of one channel record.
pub const CHANNEL_RECORD_WORDS: usize = CHANNEL_EVENT_WORDS;

/// Encodes one cross-LP event and its packet as a channel record.
pub(crate) fn encode_channel_record(
    _event: Event,
    _packet: PacketDescriptor,
) -> Result<[u64; CHANNEL_RECORD_WORDS], ExecutionError> {
    Err(ExecutionError::InvalidFrame("channel record encoding is not implemented"))
}

/// Decodes one channel record delivered to `target`, the channel's consumer LP.
pub(crate) fn decode_channel_record(
    _words: &[u64],
    _target: NodeId,
) -> Result<(Event, PacketDescriptor), ExecutionError> {
    Err(ExecutionError::InvalidFrame("channel record decoding is not implemented"))
}

/// The key words of a channel record.
pub(crate) fn record_key(words: &[u64]) -> Result<EventKey, ExecutionError> {
    let _ = words;
    Err(ExecutionError::InvalidFrame("channel record keys are not implemented"))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{
        DcqcnCnpHeader, FlowId, LinkId, PacketKind, PayloadId, PfcHeader, RoceAckHeader,
        RoceDataHeader, TcpAckHeader, TcpDataHeader,
    };

    /// One packet of every kind code (0 to 11, code 6 retired), with non-zero metadata where the
    /// kind has any, and the synthetic descriptor the device readback builds for a TCP timeout
    /// (`cuda.rs` `timer_packet_for`: no flow, zero bytes, a retransmitted `TcpData`).
    pub(crate) fn every_packet_kind() -> Vec<PacketDescriptor> {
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
            PacketKind::DcqcnCnp(DcqcnCnpHeader {
                trigger_payload: PayloadId(4_242),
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
                phase: 3,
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
        let packet = every_packet_kind()[7];
        let event = arrival(packet, 9, 4);
        let words = encode_channel_record(event, packet).expect("encodes");
        assert_eq!(
            words,
            [
                10_004,
                3,
                5,
                4,
                packet.id.0,
                packet.flow.0,
                packet.size_bytes,
                8,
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
        reject(&|bad| bad[7] = 6);
        reject(&|bad| bad[7] = 12);
        reject(&|bad| bad[9] = 8);
        reject(&|bad| bad[10] = 2);
        assert!(matches!(
            decode_channel_record(&words[..10], NodeId(9)),
            Err(ExecutionError::InvalidFrame(_))
        ));
    }
}
