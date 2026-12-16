#![cfg(all(feature = "metal", target_vendor = "apple"))]

#[path = "support/checkpoint_admission.rs"]
mod admission;
#[path = "support/continuation.rs"]
mod continuation;

use days_executor::{
    Backend, DcqcnController, EventKind, FlowGeneratorKind, FlowId, MetalConfig, PacketKind,
    PayloadId, RoceCongestionControl, RoceGenerator, RocePacer, RoceReceiverState, SimulationImage,
    ValidatedImage, event_phase, run_metal, run_scalar, validate,
};

fn roce_image(start: u64, rto_ns: u64) -> SimulationImage {
    // Reuse the direct two-host link, replacing TCP with a single-packet queue pair.
    let mut image = continuation::tcp_service_continuation_image();
    image.stop_time_ns = start;
    let generator = &mut image.host_states[0].generators[0];
    generator.next_emission.departure_time_ns = start;
    generator.kind = FlowGeneratorKind::Roce(RoceGenerator {
        pacer: RocePacer {
            first_pacing_time_ns: start,
            pacing_interval_ns: 4096,
            mtu_bytes: 512,
            total_bytes: 512,
            credit_quanta: 0,
        },
        controller: DcqcnController::fixed_rate(1_000_000_000),
        pacing_timer_payload: PayloadId(0),
        next_psn: 0,
        snd_una: 0,
        rto_deadline_ns: 0,
        rto_ns,
        window_bytes: 0,
        pacer_armed: true,
        variable_window: false,
        window_parked: false,
        congestion_control: RoceCongestionControl::None,
    });
    image.host_states[1].tcp_receivers.clear();
    image.host_states[1].roce_receivers = Some(Box::new([RoceReceiverState {
        flow: FlowId(0),
        total_bytes: 512,
        expected_psn: 0,
        ack_every_packets: 1,
        packets_since_ack: 0,
        ack_size_bytes: 40,
        nack_interval_ns: 1,
        last_nack: None,
        duplicate_ack: true,
    }]));
    image.initial_packets[0].kind = PacketKind::RocePacingTimer;
    image.initial_packets[0].size_bytes = 0;
    let tick = &mut image.initial_events[0];
    tick.kind = EventKind::PacingTimer;
    tick.key.phase = event_phase(tick.kind);
    tick.key.time_ns = start;
    image
}

#[test]
fn roce_timeout_at_max_ns_remains_pending_on_metal() {
    let image = roce_image(1, u64::MAX - 1);
    let scalar = run_scalar(&image, None).unwrap();
    assert!(scalar.pending_events.iter().any(|event| {
        event.kind == EventKind::RetransmissionTimeout && event.key.time_ns == u64::MAX
    }));
    admission::reject(&image, "service and timer horizon");

    let deadline = u64::MAX - 1_000_000;
    let image = roce_image(1, deadline - 1);
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        validate(&image, backend).unwrap();
        ValidatedImage::new(image.clone(), backend).unwrap();
    }
    let scalar = run_scalar(&image, None).unwrap();
    assert!(scalar.pending_events.iter().any(|event| {
        event.kind == EventKind::RetransmissionTimeout && event.key.time_ns == deadline
    }));
    let metal = run_metal(&image, None, MetalConfig::default()).unwrap();
    assert_eq!(metal.result.pending_events, scalar.pending_events);
    assert_eq!(metal.result, scalar);
}

#[test]
fn marked_data_does_not_turn_a_roce_receiver_into_a_dcqcn_notification_point() {
    let mut image = roce_image(1000, 0);
    let source = &mut image.host_states[0];
    source.next_payload_seq += 1;
    source.next_origin_seq += 1;

    let mut data = image.initial_packets[0];
    data.id = PayloadId(2);
    data.kind = PacketKind::Data;
    data.size_bytes = 512;
    data.ecn_marked = true;
    // Keep the sink busy until after the horizon to expose any spurious enqueues.
    let mut feedback = data;
    feedback.id = PayloadId(1);
    feedback.kind = PacketKind::Feedback;
    feedback.size_bytes = 40;
    feedback.ecn_marked = false;
    image.initial_packets.extend([feedback, data]);
    let sink = &mut image.host_states[1];
    sink.in_service = Some(feedback.id);
    sink.next_payload_seq = 1;
    sink.next_origin_seq = 1;
    sink.sourced_packets = 1;

    let mut arrival = image.initial_events[0];
    arrival.kind = EventKind::RemoteArrival;
    arrival.key.phase = event_phase(arrival.kind);
    arrival.key.origin_seq = 1;
    arrival.target = image.flows[0].target;
    arrival.payload = data.id;
    image.initial_events.insert(0, arrival);

    let mut completion = arrival;
    completion.kind = EventKind::TxComplete;
    completion.key.phase = event_phase(completion.kind);
    completion.key.origin_node = completion.target;
    completion.key.origin_seq = 0;
    completion.key.time_ns += 1;
    completion.payload = feedback.id;
    image.initial_events.push(completion);

    admission::reject(&image, "generic Data on a RoCE flow");

    let mut fresh = roce_image(1000, 0);
    fresh.stop_time_ns = 2000;
    let prefix = admission::checkpoint(fresh, 1001);
    assert!(
        prefix
            .initial_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::RoceData(_)))
    );
    let drained = admission::resume(&prefix, None);
    assert_eq!(drained.host_states[1].received_packets, 1);
    assert_eq!(drained.host_states[1].sourced_packets, 1);
}

#[test]
fn tcp_rearm_canonicalizes_an_imported_timeout_with_the_same_identity() {
    let mut image = continuation::tcp_service_continuation_image();
    let FlowGeneratorKind::Tcp(tcp) = &mut image.host_states[0].generators[0].kind else {
        unreachable!();
    };
    tcp.total_bytes = 2 * tcp.mss_bytes;
    let prefix = run_scalar(&image, Some(1)).unwrap();
    image.host_states = prefix.host_states;
    image.initial_events = prefix.pending_events;
    image.initial_packets = prefix.resident_packets;

    // ACK 1 arrives at 45 ns (41 ns data plus 4 ns ACK) and rearms the same attempt.
    // This imported timeout will then carry the same identity as the new timer.
    let mut imported = *image
        .initial_events
        .iter()
        .find(|event| event.kind == EventKind::RetransmissionTimeout)
        .unwrap();
    imported.key.time_ns = 45 + 1_000_000_000;
    imported.key.origin_seq = image.host_states[0].next_origin_seq;
    image.host_states[0].next_origin_seq += 1;
    image.initial_events.push(imported);
    image.initial_events.sort_by_key(|event| event.key);

    validate(&image, Backend::Scalar).unwrap();
    validate(&image, Backend::Metal).unwrap();
    let scalar = run_scalar(&image, None).unwrap();
    // ACK 2 must cancel the earlier event of that identity, leaving the later one.
    assert_eq!(scalar.pending_events.len(), 1);
    assert!(scalar.pending_events[0].key.origin_seq > imported.key.origin_seq);
    let metal = run_metal(&image, None, MetalConfig::default()).unwrap();
    assert_eq!(metal.result.pending_events, scalar.pending_events);
    assert_eq!(metal.result, scalar);
}
