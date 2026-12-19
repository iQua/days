use super::*;
use days_executor::{
    DcqcnController, RoceCongestionControl, RoceGenerator, RocePacer, RoceReceiverState,
};

const REPLY_CLASS: u8 = 1;
const FIRST_TICK: u64 = 1_000;

// Both fixtures have one TCP flow into host 0. Replace it with a single-packet
// queue pair whose ACKs use a different class from generic Feedback.
fn split_priorities(image: &mut SimulationImage, flow: FlowId, bytes: u64, ack_bytes: u64) {
    image.stop_time_ns = FIRST_TICK;
    let desc = &mut image.flows[flow.0 as usize];
    desc.feedback_priority = REPLY_CLASS;
    let slot = image.nodes[desc.source.0 as usize].state_slot as usize;
    let sender = &mut image.host_states[slot].generators[0];
    let token = sender.next_emission.payload;
    sender.next_emission.departure_time_ns = FIRST_TICK;
    sender.kind = FlowGeneratorKind::Roce(RoceGenerator {
        pacer: RocePacer {
            first_pacing_time_ns: FIRST_TICK,
            pacing_interval_ns: 4096,
            mtu_bytes: bytes,
            total_bytes: bytes,
            credit_quanta: 0,
        },
        controller: DcqcnController::fixed_rate(1_000_000_000),
        pacing_timer_payload: token,
        next_psn: 0,
        snd_una: 0,
        rto_deadline_ns: 0,
        rto_ns: 0,
        window_bytes: 0,
        pacer_armed: true,
        variable_window: false,
        window_parked: false,
        congestion_control: RoceCongestionControl::None,
    });
    let receiver = &mut image.host_states[0];
    receiver.tcp_receivers.clear();
    receiver.roce_receivers = Some(Box::new([RoceReceiverState {
        flow,
        total_bytes: bytes,
        expected_psn: 0,
        ack_every_packets: 1,
        packets_since_ack: 0,
        ack_size_bytes: ack_bytes,
        nack_interval_ns: 1,
        last_nack: None,
        duplicate_ack: true,
    }]));
    let packet = image
        .initial_packets
        .iter_mut()
        .find(|p| p.id == token)
        .unwrap();
    packet.kind = PacketKind::RocePacingTimer;
    packet.size_bytes = 0;
    let tick = image
        .initial_events
        .iter_mut()
        .find(|e| e.payload == token)
        .unwrap();
    tick.kind = EventKind::PacingTimer;
    tick.key.phase = event_phase(tick.kind);
    tick.key.time_ns = FIRST_TICK;
    image.initial_events.sort_unstable_by_key(|e| e.key);
}

fn monitor_replies(ingress: &mut PfcIngressState) {
    for bounds in [
        &mut ingress.buffer_capacity_bytes,
        &mut ingress.max_frame_bytes,
        &mut ingress.xoff_threshold_bytes,
        &mut ingress.xon_threshold_bytes,
    ] {
        bounds.swap(usize::from(PRIORITY), usize::from(REPLY_CLASS));
    }
}

fn feedback_path() -> SimulationImage {
    let mut image = tcp_ack_image();
    split_priorities(&mut image, FlowId(1), 512, 40);
    add_xoff_arrival(&mut image, 1);
    let packet = &mut image.initial_packets[0];
    packet.flow = FlowId(1);
    packet.kind = PacketKind::Feedback;
    packet.size_bytes = 64;
    let ingress = monitor(&mut image);
    ingress.xoff_threshold_bytes = frame_bounds(64);
    ingress.xon_threshold_bytes = frame_bounds(32);
    image
}

#[test]
fn generic_feedback_reserves_pause_identities_on_the_data_class() {
    let mut image = feedback_path();
    assert_admission(&image, None);
    let cut = days_executor::run_scalar(&image, Some(2)).unwrap();
    assert!(
        cut.resident_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::Pfc(h) if h.priority == PRIORITY && h.pause))
    );
    image.switch_states[1].next_origin_seq = u64::MAX / image.nodes.len() as u64 + 1;
    assert_admission(&image, Some("PFC payload identity space"));
}

#[test]
fn generic_feedback_needs_no_pause_identity_on_a_reply_only_monitor() {
    let mut image = feedback_path();
    image.stop_time_ns = FIRST_TICK - 1;
    let ingress = monitor(&mut image);
    monitor_replies(ingress);
    image.switch_states[1].next_origin_seq = u64::MAX / image.nodes.len() as u64 + 1;
    assert_admission(&image, None);
}

#[test]
fn generic_feedback_adds_only_remaining_reverse_dependencies_on_the_data_class() {
    let mut image = reverse_route_cycle_image();
    split_priorities(&mut image, FLOW, 1, 1);
    assert_admission(&image, None);

    // TCP replies already contribute BC -> CA -> AB. Only a generic
    // packet still crossing AB can add AB -> BC and close the cycle.
    let payload = PayloadId(9);
    image.host_states[0].next_payload_seq = 2;
    image.initial_packets.push(PacketDescriptor {
        id: payload,
        flow: FLOW,
        size_bytes: 1,
        ecn_marked: false,
        kind: PacketKind::Feedback,
    });
    for (origin_node, target, error) in [
        (NodeId(5), NodeId(8), None),
        (NodeId(3), NodeId(5), Some("PFC circular pause dependency")),
    ] {
        let mut pending = image.clone();
        let slot = pending.nodes[origin_node.0 as usize].state_slot as usize;
        pending.switch_states[slot].next_origin_seq = 1;
        pending.initial_events.push(Event {
            key: EventKey {
                time_ns: 1,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node,
                origin_seq: 0,
            },
            target,
            kind: EventKind::RemoteArrival,
            payload,
        });
        pending.initial_events.sort_unstable_by_key(|e| e.key);
        assert_admission(&pending, error);
    }
}

fn stopped_pair() -> SimulationImage {
    let mut image = tcp_ack_image();
    split_priorities(&mut image, FlowId(1), 512, 40);
    image.stop_time_ns = 2_000;
    let sender = &mut image.host_states[1].generators[0];
    let FlowGeneratorKind::Roce(qp) = &mut sender.kind else {
        unreachable!()
    };
    sender.next_emission.status = GeneratorStatus::Stopped;
    sender.next_emission.departure_time_ns = FIRST_TICK + qp.pacer.pacing_interval_ns;
    qp.pacer_armed = false;
    image.initial_packets[0] = PacketDescriptor {
        id: DATA_0,
        flow: FlowId(1),
        size_bytes: 40,
        ecn_marked: false,
        kind: PacketKind::RoceNack(days_executor::RoceAckHeader {
            acknowledgment: 0,
            echoed_sent_time_ns: 0,
            acknowledged_bytes: 0,
            ce_echo: false,
        }),
    };
    image.initial_events[0] = Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: DOWNSTREAM,
            origin_seq: 0,
        },
        target: SINK,
        kind: EventKind::RemoteArrival,
        payload: DATA_0,
    };
    image.switch_states[1].next_origin_seq = 1;
    let ingress = monitor(&mut image);
    ingress.xoff_threshold_bytes = frame_bounds(40);
    ingress.xon_threshold_bytes = frame_bounds(20);
    monitor_replies(ingress);
    image
}

#[test]
fn stopped_pair_cannot_restart_before_the_cutoff() {
    // Its stored departure is 5096 and the stop is 2000. A NACK one
    // nanosecond before the grid would rearm the 1000 ns tick and
    // generate an unbudgeted ACK on the monitored reverse path.
    let mut image = stopped_pair();
    image.switch_states[1].next_origin_seq = u64::MAX / image.nodes.len() as u64 + 1;
    image.initial_events[0].key.time_ns = FIRST_TICK - 1;
    assert_admission(&image, Some("Stopped with a pacing tick still reachable"));
    // A rewind exactly on the grid restarts strictly after it.
    image.initial_events[0].key.time_ns = FIRST_TICK;
    let after = checkpoint(image, 2001);
    let sender = &after.host_states[1].generators[0];
    assert_eq!(sender.next_emission.status, GeneratorStatus::Stopped);
    assert_eq!(sender.packets_emitted, 0);
}

#[test]
fn window_floor_cannot_stop_a_pair_with_a_live_grid_point() {
    let mut image = stopped_pair();
    let sender = &mut image.host_states[1].generators[0];
    sender.packets_emitted = 1;
    sender.bytes_emitted = 512;
    sender.feedback.outstanding_bytes = 512;
    sender.feedback.unacknowledged_bytes = 512;
    sender.next_emission.status = GeneratorStatus::Blocked;
    let FlowGeneratorKind::Roce(qp) = &mut sender.kind else {
        unreachable!()
    };
    qp.next_psn = 512;
    qp.pacer.total_bytes = 1024;
    qp.window_bytes = 512;
    qp.window_parked = true;
    image.host_states[0].roce_receivers.as_mut().unwrap()[0].total_bytes = 1024;
    image.host_states[1].sourced_packets = 1;
    image.host_states[1].next_payload_seq = 2;
    // A NACK before this imported floor will turn it into a stopped
    // departure. An on-grid floor beyond stop cannot skip a live tick.
    assert_admission(&image, Some("pacing tick still reachable"));
    image.host_states[1].generators[0]
        .next_emission
        .departure_time_ns = FIRST_TICK;
    let _ = checkpoint(image, 2);
}

#[test]
fn stopped_pair_needs_a_representable_restart() {
    let mut image = stopped_pair();
    // The first NACK is exactly on a grid whose next point is 2^64.
    image.stop_time_ns = 1 << 63;
    image.initial_events[0].key.time_ns = image.stop_time_ns;
    let sender = &mut image.host_states[1].generators[0];
    sender.next_emission.departure_time_ns = image.stop_time_ns + 1;
    let FlowGeneratorKind::Roce(qp) = &mut sender.kind else {
        unreachable!()
    };
    qp.pacer.first_pacing_time_ns = 0;
    qp.pacer.pacing_interval_ns = image.stop_time_ns;
    assert_admission(&image, Some("cannot represent its next pacing tick"));
}
