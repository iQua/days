use super::*;

fn tcp_state(sender: &mut FlowGeneratorState) -> &mut TcpGenerator {
    let FlowGeneratorKind::Tcp(tcp) = &mut sender.kind else {
        panic!("expected the fixture's TCP sender")
    };
    tcp
}

fn tcp_ack_path() -> SimulationImage {
    let mut image = tcp_ack_image();
    // Remove the unrelated one-byte data packet so a drained flow needs no headroom.
    image.initial_packets.retain(|packet| packet.flow != FLOW);
    image.stop_time_ns = 800;
    tcp_state(&mut image.host_states[1].generators[0]).rto_ns = 300;
    monitor(&mut image).max_frame_bytes = frame_bounds(128);
    image
}

fn tcp_data_path() -> SimulationImage {
    let mut image = tcp_ack_path();
    // Reverse the TCP endpoints, keeping the monitored link and host ports fixed.
    let flow = &mut image.flows[1];
    std::mem::swap(&mut flow.source, &mut flow.target);
    std::mem::swap(&mut flow.route, &mut flow.reverse_route);
    image.host_states.swap(0, 1);
    image.host_states[0].egress_link = SOURCE_LINK;
    image.host_states[1].egress_link = SINK_EGRESS;
    image.host_states[0].generators[0].next_emission.payload = DATA_0;
    image.initial_packets[0].id = DATA_0;
    let event = &mut image.initial_events[0];
    event.target = SOURCE;
    event.key.origin_node = SOURCE;
    event.payload = DATA_0;
    image
}

fn tcp_frame_boundary(mut image: SimulationImage, bytes: u64) {
    monitor(&mut image).max_frame_bytes = frame_bounds(bytes);
    assert_admission(&image, None);
    let reason = format!("below reachable frame size {bytes} on controlled link");
    for bound in [0, bytes - 1] {
        monitor(&mut image).max_frame_bytes = frame_bounds(bound);
        assert_admission(&image, Some(&reason));
    }
}

#[test]
fn tcp_retransmit_after_the_last_fresh_send() {
    let mut image = checkpoint(tcp_data_path(), 220);
    let sender = &mut image.host_states[0].generators[0];
    assert_eq!(sender.next_emission.status, GeneratorStatus::Blocked);
    let tcp = tcp_state(sender);
    assert_eq!(tcp.next_sequence, tcp.total_bytes);
    assert_eq!(tcp.bytes_in_flight, 100);
    assert_eq!(tcp.active_timer.expect("armed RTO").deadline_ns, 300);
    tcp_frame_boundary(image, 100);
}

#[test]
fn tcp_partial_ack_leaves_only_the_unacknowledged_suffix() {
    let mut image = checkpoint(tcp_data_path(), 220);
    // The 100-byte original has crossed the monitor. Only its ledger entry remains.
    let sender = &mut image.host_states[0].generators[0];
    sender.feedback.outstanding_bytes = 60;
    sender.feedback.unacknowledged_bytes = 60;
    let tcp = tcp_state(sender);
    tcp.highest_ack = 40;
    tcp.bytes_in_flight = 60;
    tcp.active_timer.as_mut().expect("armed RTO").sequence = 40;
    tcp_frame_boundary(image, 60);
}

#[test]
fn tcp_imported_retransmit_can_exceed_the_mss_with_fresh_data_left() {
    let mut image = checkpoint(tcp_data_path(), 220);
    let tcp = tcp_state(&mut image.host_states[0].generators[0]);
    tcp.total_bytes = 101;
    tcp.mss_bytes = 64;
    tcp.control = TcpCongestionControl::reno(64);
    tcp_frame_boundary(image, 100);
}

#[test]
fn tcp_short_fresh_send_retains_the_mss_bound() {
    let mut image = tcp_data_path();
    tcp_state(&mut image.host_states[0].generators[0]).total_bytes = 1;
    image.initial_packets[0].size_bytes = 1;
    tcp_frame_boundary(image, 100);
}

#[test]
fn tcp_duplicate_in_flight_still_generates_an_ack_after_finish() {
    let mut image = checkpoint(tcp_ack_path(), 390);
    let sender = &mut image.host_states[1].generators[0];
    assert_eq!(sender.next_emission.status, GeneratorStatus::Finished);
    assert_eq!(tcp_state(sender).bytes_in_flight, 0);
    let retry = image
        .initial_packets
        .iter()
        .find(|p| matches!(p.kind, PacketKind::TcpData(header) if header.retransmission))
        .expect("the retransmission is still on the wire");
    assert!(
        image
            .initial_events
            .iter()
            .any(|event| { event.kind == EventKind::RemoteArrival && event.payload == retry.id })
    );
    tcp_frame_boundary(image, 128);
}

#[test]
fn tcp_drained_flow_needs_no_ack_frame() {
    let mut image = checkpoint(tcp_ack_path(), 800);
    assert!(image.initial_events.is_empty());
    monitor(&mut image).max_frame_bytes = frame_bounds(0);
    assert_admission(&image, None);
}
