use super::super::{ExecutionError, tcp};
use crate::{
    FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState, GeneratorStatus, NodeId,
    PacketDescriptor, PacketKind, PayloadId, ScheduledEmission, TcpCongestionControl,
    TcpDataHeader, TcpGenerator,
};

const NODE: NodeId = NodeId(0);
const FLOW: FlowId = FlowId(3);
const TOKEN: PayloadId = PayloadId(4);
const NOW: u64 = 1_000;
const LEFT: u64 = 500;

#[test]
fn a_first_tcp_segment_must_be_the_next_one() {
    let first = |size_bytes| {
        let sender = TcpGenerator::new(LEFT, 1_000, 64, TcpCongestionControl::reno(1_000));
        let mut generator = FlowGeneratorState {
            flow: FLOW,
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: NOW,
                payload: TOKEN,
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Tcp(sender),
        };
        let packet = PacketDescriptor {
            id: TOKEN,
            flow: FLOW,
            size_bytes,
            ecn_marked: false,
            kind: PacketKind::Data,
        };
        let header = TcpDataHeader {
            sequence: 0,
            sent_time_ns: NOW,
            retransmission: false,
        };
        tcp::initial(NODE, NOW, packet, header, &mut generator, &mut 0)
            .map(|()| generator.bytes_emitted)
    };
    const REFUSED: ExecutionError = ExecutionError::InconsistentSourcePacket {
        flow: FLOW,
        payload: TOKEN,
    };
    assert_eq!(first(LEFT), Ok(LEFT));
    assert_eq!(first(LEFT - 1), Err(REFUSED));
    assert_eq!(first(1_000), Err(REFUSED));
}
