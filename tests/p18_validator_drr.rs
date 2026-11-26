use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, FlowGeneratorKind, PacketKind, PayloadId, SchedulerKind, SimulationImage, validate,
};

fn reno_checkpoint(first_quantum: u64) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/leanguard/tcp_reno.toml");
    let mut image = compile_config(path).unwrap();
    let flow = &image.flows[1];
    let shared_egress = *flow.route.last().unwrap();
    let owner = image.links[shared_egress.0 as usize].source;
    let switch = &mut image.switch_states[image.nodes[owner.0 as usize].state_slot as usize];
    switch.queues[0].scheduler = SchedulerKind::deficit_round_robin(vec![first_quantum, 1]);

    let host = &mut image.host_states[image.nodes[flow.source.0 as usize].state_slot as usize];
    let generator = &mut host.generators[0];
    assert_eq!(generator.flow, flow.id);
    let FlowGeneratorKind::Tcp(tcp) = &mut generator.kind else {
        panic!("the fixture requires a TCP generator");
    };
    tcp.highest_ack = 2_000;
    tcp.next_sequence = 2_000;
    generator.bytes_emitted = 2_000;
    generator.packets_emitted = 2;

    // Keep the fully acknowledged [0, 1000) descriptor and schedule [2000, 3000).
    let old_payload = generator.next_emission.payload;
    let mut scheduled = *image
        .initial_packets
        .iter()
        .find(|packet| packet.id == old_payload)
        .unwrap();
    let PacketKind::TcpData(header) = &mut scheduled.kind else {
        panic!("the scheduled payload must be TCP data");
    };
    assert_eq!((header.sequence, scheduled.size_bytes), (0, 1_000));
    header.sequence = 2_000;
    scheduled.id = PayloadId::from_node_sequence(flow.source, image.nodes.len() as u64, 2).unwrap();
    image
        .initial_events
        .iter_mut()
        .find(|event| event.payload == old_payload)
        .unwrap()
        .payload = scheduled.id;
    generator.next_emission.payload = scheduled.id;
    host.next_payload_seq = 3;
    image.initial_packets.push(scheduled);
    image
        .initial_packets
        .sort_unstable_by_key(|packet| packet.id);
    image
}

#[test]
fn shared_drr_reports_class_zero_before_a_later_class_with_acknowledged_tcp_data() {
    let image = reno_checkpoint(u64::MAX);
    assert_eq!(
        validate(&image, Backend::Scalar).unwrap_err().to_string(),
        "switch node NodeId(13) queue 0 DRR class 0 cannot accumulate enough deficit for a 1000-byte packet without overflowing"
    );
}

#[test]
fn shared_drr_accepts_fully_acknowledged_resident_tcp_data() {
    validate(&reno_checkpoint(1), Backend::Scalar).unwrap();
}
