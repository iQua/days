//! Device pacing timers must match Scalar's dispatch and packet lifetime.

#![cfg(all(feature = "metal", target_vendor = "apple"))]

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, FlowGeneratorKind, GeneratorStatus, MetalConfig, PacketKind, PayloadId,
    SimulationImage, run_metal, run_scalar, validate,
};

fn blocked_pacer() -> SimulationImage {
    let mut image = compile_config("configs/p14/dcqcn_t26.toml").unwrap();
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

fn check_first_tick(image: SimulationImage) {
    for backend in [Backend::Scalar, Backend::Metal, Backend::Cuda] {
        validate(&image, backend).unwrap();
    }
    let expected = run_scalar(&image, Some(1)).unwrap();
    assert_eq!(expected.summary.sourced_packets, 0);
    assert_eq!(expected.pending_events[0].key.time_ns, 400);
    assert_eq!(expected.resident_packets, image.initial_packets);
    let actual = run_metal(&image, Some(1), MetalConfig::default())
        .unwrap()
        .result;
    assert_eq!(actual.pending_events, expected.pending_events);
    assert_eq!(
        actual.resident_packets, expected.resident_packets,
        "rearming a blocked token must preserve the packet's ECN mark"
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
    // StageNotify packet can fire it. An ordinary data timer must be ignored.
    let mut image = compile_config("configs/p16/rail_mini_tcp_allgather.toml").unwrap();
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
    for backend in [Backend::Scalar, Backend::Metal, Backend::Cuda] {
        validate(&image, backend).unwrap();
    }
    let expected = run_scalar(&image, Some(1)).unwrap();
    assert_eq!(expected.pending_events, image.initial_events[1..]);
    assert_eq!(expected.resident_packets, image.initial_packets);
    let actual = run_metal(&image, Some(1), MetalConfig::default())
        .unwrap()
        .result;
    assert_eq!(actual, expected);
}
