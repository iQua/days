//! Device pacing timers must match Scalar's dispatch and packet lifetime.

#![cfg(all(feature = "metal", target_vendor = "apple"))]

#[path = "../executor/tests/support/checkpoint_admission.rs"]
mod admission;

use days::scenario::compile_config;
use days_executor::{
    EventKind, FlowGeneratorKind, GeneratorStatus, PacketKind, PayloadId, SimulationImage,
};

fn blocked_pacer() -> SimulationImage {
    let mut image = compile_config("configs/dcqcn/dcqcn_single_flow.toml").unwrap();
    let generator = &mut image.host_states[0].generators[0];
    let FlowGeneratorKind::Dcqcn(dcqcn) = &mut generator.kind else {
        panic!("expected the fixture's DCQCN source");
    };
    // At 10 Gbit/s, each 400 ns tick earns half of a 1,000-byte packet.
    dcqcn.rate.pacing_interval_ns = 400;
    generator.next_emission.status = GeneratorStatus::Blocked;
    image.initial_packets[0].ecn_marked = true;
    image
}

fn check_first_tick(mut image: SimulationImage) {
    admission::reject(&image, "unissued pacing token is ECN-marked");

    // The first emission at 400 ns produces a new, still-blocked token.
    image.initial_packets[0].ecn_marked = false;
    let prefix = admission::checkpoint(image, 401);
    let generator = &prefix.host_states[0].generators[0];
    assert_eq!(generator.next_emission.status, GeneratorStatus::Blocked);
    let token = generator.next_emission.payload;
    let packet = prefix
        .initial_packets
        .iter()
        .find(|p| p.id == token)
        .unwrap();
    assert!(!packet.ecn_marked);
    let result = admission::resume(&prefix, Some(801));
    assert_eq!(result.summary.sourced_packets, 0);
    assert!(result.resident_packets.contains(packet));
    assert!(
        result
            .pending_events
            .iter()
            .any(|event| event.kind == EventKind::PacingTimer
                && event.key.time_ns == 1200
                && event.payload == token)
    );
}

#[test]
fn metal_blocked_dcqcn_tick_preserves_ecn() {
    check_first_tick(blocked_pacer());
}

#[test]
fn metal_blocked_rate_tick_preserves_ecn() {
    let mut image = blocked_pacer();
    let generator = &mut image.host_states[0].generators[0];
    let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind else {
        unreachable!();
    };
    generator.kind = FlowGeneratorKind::Rate(dcqcn.rate);
    image.host_states[1].dcqcn_receivers.clear();
    image
        .channels
        .retain(|channel| image.flows[0].route.contains(&channel.link));
    check_first_tick(image);
}

#[test]
fn metal_notify_stage_ignores_an_unrelated_data_timer() {
    // A notify is a Constant generator, but it is not a compute stage. Only its
    // StageNotify packet can fire it. A second Data timer has no owner.
    let mut image = compile_config("configs/rail/rail_mini_tcp_allgather.toml").unwrap();
    let mut packet = *image
        .initial_packets
        .iter()
        .find(|packet| packet.kind == PacketKind::StageNotify)
        .unwrap();
    let mut timer = *image
        .initial_events
        .iter()
        .find(|event| event.kind == EventKind::PacingTimer && event.payload == packet.id)
        .unwrap();
    let host = &mut image.host_states[image.nodes[timer.target.0 as usize].state_slot as usize];
    packet.kind = PacketKind::Data;
    packet.id = PayloadId::from_node_sequence(
        timer.target,
        image.nodes.len() as u64,
        host.next_payload_seq,
    )
    .unwrap();
    host.next_payload_seq += 1;
    timer.payload = packet.id;
    timer.key.time_ns = 0;
    timer.key.origin_seq = host.next_origin_seq;
    host.next_origin_seq += 1;
    image.initial_packets.push(packet);
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events.insert(0, timer);
    admission::reject(&image, "PacingTimer has no matching generator");

    let fresh = compile_config("configs/rail/rail_mini_tcp_allgather.toml").unwrap();
    let prefix = admission::checkpoint(fresh, 5001);
    let notify = prefix
        .initial_events
        .iter()
        .find(|e| {
            e.kind == EventKind::PacingTimer
                && prefix
                    .initial_packets
                    .iter()
                    .any(|p| p.id == e.payload && p.kind == PacketKind::StageNotify)
        })
        .unwrap();
    let sent = admission::resume(&prefix, Some(notify.key.time_ns + 1));
    assert!(
        sent.pending_events
            .iter()
            .any(|e| e.kind == EventKind::RemoteArrival && e.payload == notify.payload)
    );
}
