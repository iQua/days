use super::super::{ExecutionError, dcqcn, source, tcp};
use crate::{
    DCQCN_ALPHA_ONE, DcqcnController, DcqcnControllerConfig, DcqcnGenerator, Event, EventKey,
    EventKind, FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState,
    GeneratorStatus, NodeId, PacketDescriptor, PacketKind, PayloadId, RateGenerator,
    ScheduledEmission, TcpCongestionControl, TcpDataHeader, TcpGenerator,
};

const NODE: NodeId = NodeId(0);
const FLOW: FlowId = FlowId(3);
const TOKEN: PayloadId = PayloadId(4);
const NOW: u64 = 1_000;
/// The flow sends packets of 1,000 bytes. It has sent two of them and 500 bytes are left.
const LEFT: u64 = 500;

fn rate() -> RateGenerator {
    RateGenerator {
        first_pacing_time_ns: 0,
        pacing_interval_ns: 1_000,
        packet_size_bytes: 1_000,
        total_bytes: 2_000 + LEFT,
        rate_numerator_bits_per_second: 8_000_000_000,
        rate_denominator: 1,
        credit_quanta: 0,
    }
}

fn controller() -> DcqcnController {
    DcqcnController::new(DcqcnControllerConfig {
        initial_rate_bps: 10_000_000_000,
        minimum_rate_bps: 1_000_000_000,
        maximum_rate_bps: 20_000_000_000,
        additive_rate_bps: 500_000_000,
        hyper_rate_bps: 1_000_000_000,
        g_q63: DCQCN_ALPHA_ONE >> 8,
        alpha_interval_ns: 1_000,
        decrease_interval_ns: 4_000,
        increase_interval_ns: 300_000,
        fast_recovery_steps: 1,
        clamp_target_rate: false,
    })
    .unwrap()
}

/// The source with a pending tick at `NOW`, the event of that tick, and its packet of
/// `size_bytes`.
fn pending(
    kind: FlowGeneratorKind,
    size_bytes: u64,
) -> (FlowGeneratorState, Event, PacketDescriptor) {
    let generator = FlowGeneratorState {
        flow: FLOW,
        packets_emitted: 2,
        bytes_emitted: 2_000,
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
        kind,
    };
    let parent = Event {
        key: EventKey {
            time_ns: NOW,
            phase: 1,
            origin_node: NODE,
            origin_seq: 0,
        },
        target: NODE,
        kind: EventKind::PacingTimer,
        payload: TOKEN,
    };
    let packet = PacketDescriptor {
        id: TOKEN,
        flow: FLOW,
        size_bytes,
        ecn_marked: false,
        kind: PacketKind::Data,
    };
    (generator, parent, packet)
}

const REFUSED: ExecutionError = ExecutionError::InconsistentSourcePacket {
    flow: FLOW,
    payload: TOKEN,
};

/// The packet of the pending tick must have `min(packet size, bytes left)` bytes. A longer packet
/// would send more than the flow has, and a shorter one would leave a packet that is not whole.
#[test]
fn a_rate_tick_refuses_a_packet_that_is_not_the_next_one() {
    let tick = |size_bytes| {
        let (mut generator, parent, packet) = pending(FlowGeneratorKind::Rate(rate()), size_bytes);
        source::rate(
            NODE,
            2,
            u64::MAX,
            parent,
            packet,
            &mut generator,
            &mut 1,
            &mut 2,
        )
        .map(|tick| (tick.emitted, generator.bytes_emitted))
    };
    assert_eq!(tick(LEFT), Ok((true, 2_000 + LEFT)));
    assert_eq!(tick(LEFT - 1), Err(REFUSED));
    assert_eq!(tick(1_000), Err(REFUSED));
}

#[test]
fn a_dcqcn_tick_refuses_a_packet_that_is_not_the_next_one() {
    let tick = |size_bytes| {
        let sender = DcqcnGenerator {
            rate: rate(),
            controller: controller(),
            cnp_size_bytes: 64,
        };
        let (mut generator, parent, packet) = pending(FlowGeneratorKind::Dcqcn(sender), size_bytes);
        dcqcn::tick(
            NODE,
            2,
            u64::MAX,
            false,
            parent,
            packet,
            &mut generator,
            &mut 1,
            &mut 2,
            &mut None,
        )
        .map(|tick| (tick.emitted, generator.bytes_emitted))
    };
    assert_eq!(tick(LEFT), Ok((true, 2_000 + LEFT)));
    assert_eq!(tick(LEFT - 1), Err(REFUSED));
    assert_eq!(tick(1_000), Err(REFUSED));
}

/// A timer that is not the next one of its source: the generator is another kind, or it waits for
/// no tick, or its next tick has another payload or another time.
fn assert_only_the_next_tick(
    kind: FlowGeneratorKind,
    tick: impl Fn(FlowGeneratorState, Event, PacketDescriptor) -> Result<(), ExecutionError>,
) {
    let unexpected = |payload| {
        Err(ExecutionError::UnexpectedGeneratorEmission {
            node: NODE,
            flow: FLOW,
            payload,
        })
    };
    let (generator, parent, packet) = pending(kind, LEFT);
    assert_eq!(tick(generator, parent, packet), Ok(()));

    let mut other = generator;
    other.kind = FlowGeneratorKind::Tcp(TcpGenerator::new(
        LEFT,
        1_000,
        64,
        TcpCongestionControl::reno(1_000),
    ));
    assert_eq!(tick(other, parent, packet), unexpected(TOKEN));
    let mut finished = generator;
    finished.next_emission.status = GeneratorStatus::Finished;
    assert_eq!(tick(finished, parent, packet), unexpected(TOKEN));
    let mut event = parent;
    event.payload = PayloadId(5);
    assert_eq!(tick(generator, event, packet), unexpected(PayloadId(5)));
    let mut event = parent;
    event.key.time_ns = NOW - 1;
    assert_eq!(tick(generator, event, packet), unexpected(TOKEN));
}

#[test]
fn a_rate_timer_that_is_not_the_next_one_is_an_error() {
    assert_only_the_next_tick(
        FlowGeneratorKind::Rate(rate()),
        |mut generator, parent, packet| {
            source::rate(
                NODE,
                2,
                u64::MAX,
                parent,
                packet,
                &mut generator,
                &mut 1,
                &mut 2,
            )
            .map(|_| ())
        },
    );
}

#[test]
fn a_dcqcn_timer_that_is_not_the_next_one_is_an_error() {
    let sender = DcqcnGenerator {
        rate: rate(),
        controller: controller(),
        cnp_size_bytes: 64,
    };
    assert_only_the_next_tick(
        FlowGeneratorKind::Dcqcn(sender),
        |mut generator, parent, packet| {
            dcqcn::tick(
                NODE,
                2,
                u64::MAX,
                false,
                parent,
                packet,
                &mut generator,
                &mut 1,
                &mut 2,
                &mut None,
            )
            .map(|_| ())
        },
    );
}

/// The same rule for the first segment of a TCP flow, which the image holds.
#[test]
fn a_first_tcp_segment_must_be_the_next_one() {
    let first = |size_bytes| {
        let sender = TcpGenerator::new(LEFT, 1_000, 64, TcpCongestionControl::reno(1_000));
        let (mut generator, _, packet) = pending(FlowGeneratorKind::Tcp(sender), size_bytes);
        generator.packets_emitted = 0;
        generator.bytes_emitted = 0;
        let header = TcpDataHeader {
            sequence: 0,
            sent_time_ns: NOW,
            retransmission: false,
        };
        tcp::initial(NODE, NOW, packet, header, &mut generator, &mut 0)
            .map(|()| generator.bytes_emitted)
    };
    assert_eq!(first(LEFT), Ok(LEFT));
    assert_eq!(first(LEFT - 1), Err(REFUSED));
    assert_eq!(first(1_000), Err(REFUSED));
}
