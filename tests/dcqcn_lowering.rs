#[path = "../executor/tests/support/checkpoint_admission.rs"]
mod admission;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, LinkId, NodeId, ObservationMode, PacketKind, PayloadId, PfcHeader,
    PfcQueueState, RemoteChannel, SchedulerKind, run_scalar_with_observations, sp_transitions_csv,
    validate,
};

#[test]
fn sp_pfc_rejects_a_shared_directed_egress_only_for_distinct_classes() {
    let mut image = compile_config("configs/leanguard/testgen/dcqcn_single_flow.toml").unwrap();
    // Reattach the two endpoints so both routes traverse directed link 3.
    // The last hop of each route is a different LP on physical switch 1.
    image.links[0].target = NodeId(3);
    image.links[1].target = NodeId(3);
    image.switch_states[0].physical_switch = 1;
    image.flows[0].reverse_route = vec![LinkId(1), LinkId(3), LinkId(2)];
    image.channels[1].target = NodeId(3);
    image.channels[5] = RemoteChannel::for_packet_link_to(image.links[3], NodeId(2), 64).unwrap();
    image.flows[0].feedback_priority = 1;

    let queue = &mut image.switch_states[1].queues[0];
    assert_eq!(queue.egress_link, Some(LinkId(3)));
    queue.pfc = Some(PfcQueueState::default().into());
    validate(&image, Backend::Scalar).expect("FIFO uses the packet kind");

    image.switch_states[1].queues[0].scheduler = SchedulerKind::StaticPriority {
        priorities: vec![7],
    };
    admission::reject(&image, "ambiguous SP PFC priority");

    image.flows[0].feedback_priority = 0;
    validate(&image, Backend::Scalar).expect("both directions use the same class");
    image.flows[0].feedback_priority = 1;
    image.switch_states[1].queues[0].pfc = None;
    validate(&image, Backend::Scalar).expect("unmonitored SP has no PFC column");
}

#[test]
fn sp_pfc_records_the_packet_class_across_a_service_cut() {
    let image = compile_config("tests/sp_pfc.toml").unwrap();
    let cut = admission::checkpoint(image.clone(), 753);
    admission::resume(&cut, Some(759));
    for (start, resumed) in [(&image, false), (&cut, true)] {
        let result = run_scalar_with_observations(start, None, ObservationMode::Full).unwrap();
        let records = &result.diagnostics.unwrap().mechanism_transitions;
        let csv = sp_transitions_csv(records, start).unwrap();
        let mut reader = csv::Reader::from_reader(csv.as_bytes());
        let header = reader.headers().unwrap().clone();
        let col = |name: &str| header.iter().position(|field| field == name).unwrap();
        let mut seen = std::collections::BTreeSet::new();
        for row in reader.records().map(Result::unwrap) {
            if row[col("packet_id")].is_empty() {
                continue;
            }
            // Only 1,000-byte data and 64-byte ACKs cross these queues.
            let class = match &row[col("size_bytes")] {
                "1000" => "0",
                "64" => "1",
                other => panic!("unexpected frame size {other}"),
            };
            assert_eq!(&row[col("priority")], "7");
            assert_eq!(&row[col("pfc_priority")], class);
            seen.insert((class, row[col("kind")].to_owned()));
        }
        for class in ["0", "1"] {
            for action in ["enqueue", "schedule", "depart"] {
                assert!(seen.contains(&(class, action.to_owned())));
            }
        }
        assert_eq!(
            seen.contains(&("1", "initial_in_service".to_owned())),
            resumed
        );
    }
}

#[test]
fn sp_pfc_rejects_generic_feedback_only_before_its_last_monitored_departure() {
    let image = compile_config("tests/sp_pfc.toml").unwrap();
    // The ACK leaves its first SP egress at 652 ns and its last at 758 ns.
    for end in [541, 653, 753, 759] {
        let mut cut = admission::checkpoint(image.clone(), end);
        validate(&cut, Backend::Scalar).unwrap();
        let packet = cut
            .initial_packets
            .iter_mut()
            .find(|p| matches!(p.kind, PacketKind::RoceAck(_)))
            .unwrap();
        // Generic feedback follows the same reverse route but rides the data class.
        packet.kind = PacketKind::Feedback;
        if end == 759 {
            validate(&cut, Backend::Scalar).expect("only the terminal arrival remains");
        } else {
            admission::reject(&cut, "ambiguous SP PFC priority");
        }
    }
}

#[test]
fn sp_pfc_rejects_a_control_frame_in_the_service_slot() {
    let image = compile_config("tests/sp_pfc.toml").unwrap();
    let mut cut = admission::checkpoint(image, 753);
    validate(&cut, Backend::Scalar).unwrap();
    // Replace an ACK in service at node 2 by a RESUME with the same completion
    // and arrival times. The out-of-band lane alone cannot justify SP service.
    let node = NodeId(2);
    let payload = PayloadId(2);
    let packet = cut
        .initial_packets
        .iter_mut()
        .find(|p| matches!(p.kind, PacketKind::RoceAck(_)))
        .unwrap();
    let old = packet.id;
    packet.id = payload;
    packet.kind = PacketKind::Pfc(PfcHeader {
        controlled_link: LinkId(0),
        priority: 1,
        pause: false,
    });
    cut.initial_packets.sort_by_key(|p| p.id);
    for event in &mut cut.initial_events {
        if event.payload == old {
            event.payload = payload;
        }
    }

    let mut ingress = cut
        .switch_states
        .iter()
        .flat_map(|state| &state.queues)
        .filter_map(|queue| queue.pfc_state())
        .flat_map(|pfc| &pfc.ingresses)
        .find(|ingress| ingress.controlled_link == LinkId(0))
        .unwrap()
        .clone();
    let mut lane = cut.channels[ingress.control_channel_index as usize];
    lane.source = node;
    ingress.control_channel_index = cut.channels.len() as u32;
    cut.channels.push(lane);
    let slot = cut.nodes[node.0 as usize].state_slot as usize;
    let queue = &mut cut.switch_states[slot].queues[0];
    assert_eq!(queue.in_service, Some(old));
    queue.in_service = Some(payload);
    queue.pfc_state_mut().unwrap().ingresses.push(ingress);
    admission::reject(&cut, "ambiguous SP PFC priority");

    // A pending control arrival alone is valid.
    cut.switch_states[slot].queues[0].in_service = None;
    cut.initial_events
        .retain(|e| !(e.payload == payload && e.kind == EventKind::TxComplete));
    validate(&cut, Backend::Scalar).unwrap();
}
