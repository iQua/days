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

#[test]
fn drr_bounds_include_a_larger_in_service_frame_only_downstream() {
    use days_executor::{ObservationMode, run_scalar_with_observations};

    // A frame of 1001 bytes and then one of 1000 traverse the backlog fixture's path without PFC.
    let template = include_str!("fixtures/validator_backlog.toml");
    let (topology, rest) = template.split_once("[link]").unwrap();
    let (_, traffic) = rest.split_once("[[flow]]").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("two-frames.toml");
    let one_frame = |bytes: &str, delay: &str| {
        let traffic = traffic
            .replace("size = 6000000", &format!("size = {bytes}"))
            .replace(
                "low = 1000, high = 1000",
                &format!("low = {bytes}, high = {bytes}"),
            )
            .replace("initial_delay = 0.0", &format!("initial_delay = {delay}"));
        format!("[[flow]]{traffic}")
    };
    let flows = one_frame("1001", "0.0") + &one_frame("1000", "0.000000010");
    std::fs::write(&path, topology.to_owned() + &flows).unwrap();
    let mut image = compile_config(path).unwrap();
    let cut = run_scalar_with_observations(&image, Some(1500), ObservationMode::Summary).unwrap();
    image.host_states = cut.host_states;
    image.switch_states = cut.switch_states;
    image.initial_packets = cut.resident_packets;
    image.initial_events = cut.pending_events;
    assert_eq!(image.initial_packets.len(), 2);

    let route = &image.flows[0].route;
    let early_owner = image.links[route[1].0 as usize].source;
    let late_owner = image.links[route[2].0 as usize].source;
    let early = image.nodes[early_owner.0 as usize].state_slot as usize;
    let late = image.nodes[late_owner.0 as usize].state_slot as usize;
    let in_service = image.switch_states[early].queues[0].in_service.unwrap();
    let larger = image.initial_packets.iter().find(|p| p.id == in_service);
    assert_eq!(larger.unwrap().size_bytes, 1001);

    // The early scheduler has already selected the larger frame. Its remaining 1000-byte
    // frame can accumulate its quantum without overflow. The downstream scheduler must select both.
    let near_limit = SchedulerKind::deficit_round_robin(vec![u64::MAX - 999]);
    image.switch_states[early].queues[0].scheduler = near_limit.clone();
    validate(&image, Backend::Scalar).unwrap();
    image.switch_states[late].queues[0].scheduler = near_limit;
    assert_eq!(
        validate(&image, Backend::Scalar).unwrap_err().to_string(),
        format!(
            "switch node {late_owner:?} queue 0 DRR class 0 cannot accumulate enough deficit for a 1001-byte packet without overflowing"
        )
    );
}
