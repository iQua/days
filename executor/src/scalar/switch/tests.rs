use super::*;
use crate::WfqSchedulerState;
use num_bigint::BigUint;
use num_rational::Ratio;

/// In Summary mode the switch skips both the snapshot and the diagnostic row.
/// Out-of-line calls here cost instructions on every round-robin service.
#[test]
fn round_robin_observation_helpers_stay_inlined() {
    let source = include_str!("../round_robin.rs");
    for helper in ["snapshot", "record"] {
        assert!(
            source.contains(&format!("#[inline(always)]\npub(super) fn {helper}<")),
            "round_robin::{helper} must stay inlined"
        );
    }
}

/// Out-of-line calls here cost instructions on every service.
#[test]
fn service_steps_stay_inlined() {
    let source = include_str!("../switch.rs");
    for step in [
        "serve<",
        "serve_head<",
        "serve_first<",
        "serve_round_robin<",
        "eligible_packets<",
        "observe_service(",
        "launch<",
        "queued_arrival<",
        "decide_arrival<",
        "arrival_place(",
    ] {
        assert!(
            source.contains(&format!("    #[inline(always)]\n    fn {step}")),
            "{step}"
        );
    }
}

/// An arrival and a service find their queue once and read no route to find it.
#[test]
fn handlers_resolve_each_egress_queue_once() {
    let source = include_str!("../switch.rs");
    let body = |name: &str| {
        let (_, tail) = source.split_once(&format!("fn {name}<")).unwrap();
        tail.split_once("\n    }").unwrap().0
    };
    let arrival = ["switch_remote_arrival", "queued_arrival", "decide_arrival"].map(body);
    for (name, packets, body) in [
        ("switch_remote_arrival", 1, arrival.concat()),
        (
            "switch_tx_ready_with",
            0,
            body("switch_tx_ready_with").into(),
        ),
    ] {
        assert_eq!(body.matches("self.switch_port(").count(), 1, "{name}");
        assert_eq!(body.matches("self.packet(").count(), packets, "{name}");
        for lookup in [
            "switch_slot_and_state(",
            "switch_state(",
            "packet_egress_link(",
            "self.link(",
        ] {
            assert!(!body.contains(lookup), "{name}: {lookup}");
        }
    }
}

/// A completion finds its queue once, by the packet in service, and reads no route.
#[test]
fn completion_resolves_its_queue_by_the_packet_in_service() {
    let source = include_str!("../switch.rs");
    let (_, tail) = source.split_once("fn switch_completion(").unwrap();
    let (body, _) = tail.split_once("\n    }").unwrap();
    assert_eq!(body.matches("serving_queue(").count(), 1);
    assert_eq!(body.matches("switch_slot_and_state(").count(), 1);
    assert!(!body.contains("packet_egress_link("));
    assert!(!body.contains("self.flow("));
    let (_, tail) = source.split_once("fn switch_tx_complete").unwrap();
    let (body, _) = tail.split_once("\n    }").unwrap();
    assert_eq!(body.matches("self.switch_completion(").count(), 1);
    for lookup in ["switch_slot_and_state(", "switch_state(", "self.link("] {
        assert!(!body.contains(lookup), "{lookup}");
    }
}

#[test]
fn a_route_follows_the_logical_port_in_both_directions() {
    let mut image = crate::cpu::target_interleaved_outbox_image();
    image.flows[0].reverse_route = vec![LinkId(4)];
    image.flows[2].source = NodeId(4);
    image.flows[2].target = NodeId(0);
    image.flows[2].route = vec![LinkId(4)];
    image.flows[2].reverse_route = vec![LinkId(0), LinkId(2)];
    let state = TransitionState::new(&image, ObservationMode::Summary).unwrap();
    let mut packet = image.initial_packets[0];
    // The physical target of link 0 is node 1. Flow 0 instead reaches
    // the logical port for link 2 at node 2.
    for (kind, node, incoming, outgoing) in [
        (PacketKind::Data, 0, None, Some(0)),
        (PacketKind::Data, 2, Some(0), Some(2)),
        (PacketKind::Data, 4, Some(2), None),
        (PacketKind::Feedback, 4, None, Some(4)),
        (PacketKind::Feedback, 0, Some(4), None),
    ] {
        packet.kind = kind;
        let node = NodeId(node);
        let egress = state.packet_egress_link(packet, node).unwrap();
        assert_eq!(egress, outgoing.map(LinkId));
        for egress in [egress, None] {
            assert_eq!(
                state.packet_ingress::<false>(
                    &state.image.flows[packet.flow.0 as usize],
                    packet,
                    node,
                    egress
                ),
                Ok(incoming.map(LinkId))
            );
        }
    }
    let mut feedback = image.initial_packets[2];
    feedback.kind = PacketKind::Feedback;
    assert_eq!(
        state.packet_incoming_link(feedback, NodeId(2)),
        Ok(Some(LinkId(0)))
    );
    assert_eq!(
        state.packet_egress_link(feedback, NodeId(2)),
        Ok(Some(LinkId(2)))
    );

    packet.kind = PacketKind::Data;
    assert!(matches!(
        state.packet_egress_link(packet, NodeId(1)),
        Err(ExecutionError::FlowRouteMiss {
            node: NodeId(1),
            ..
        })
    ));
}

#[test]
fn pfc_ingress_is_the_link_before_the_egress() {
    let mut image = crate::cpu::target_interleaved_outbox_image();
    image.flows[0].reverse_route = vec![LinkId(4)];
    let source = image.flows[0].source;
    let state = TransitionState::new(&image, ObservationMode::Summary).unwrap();
    let ingress = |kind, node, egress| {
        let packet = PacketDescriptor {
            kind,
            ..image.initial_packets[0]
        };
        state.packet_ingress::<false>(
            &state.image.flows[packet.flow.0 as usize],
            packet,
            node,
            egress,
        )
    };
    // Without the egress, the next hop's source identifies this switch, even on a split physical
    // link.
    for egress in [Some(LinkId(2)), None] {
        assert_eq!(
            ingress(PacketKind::Data, NodeId(2), egress),
            Ok(Some(LinkId(0)))
        );
    }
    assert_eq!(ingress(PacketKind::Data, NodeId(1), None), Ok(None));
    assert_eq!(
        ingress(PacketKind::Feedback, source, None),
        Ok(Some(LinkId(4)))
    );
}

#[test]
fn pfc_arrival_checks_the_next_link_when_a_route_starts_at_the_switch() {
    let mut image = crate::cpu::target_interleaved_outbox_image();
    image.switch_states[1].queues[0].pfc = Some(crate::SwitchLinkControl::Pfc(Default::default()));
    image.flows[0].route = vec![LinkId(2), LinkId(99)];
    let mut event = image.initial_events[0];
    event.kind = EventKind::RemoteArrival;
    event.target = NodeId(2);
    let mut state = TransitionState::new(&image, ObservationMode::Summary).unwrap();
    let mut children = Vec::new();
    assert_eq!(
        state.dispatch(event, &mut children),
        Err(ExecutionError::UnknownLink(LinkId(99)))
    );
    assert!(children.is_empty());
    assert_eq!(state.switch_states[1].arrived_packets, 0);
}

// A pause can leave an old packet in either half of the ring. Only an
// unvalidated image can lack a tag, and only a tag the search reads matters.
#[test]
fn wfq_insertion_respects_wrapped_ties_and_refuses_a_missing_tag() {
    let mut queue = std::collections::VecDeque::with_capacity(4);
    queue.extend([PayloadId(3), PayloadId(4)]);
    queue.push_front(PayloadId(2));
    queue.push_front(PayloadId(1));
    assert_eq!(queue.as_slices().1, &[PayloadId(3), PayloadId(4)]);

    let mut state = WfqSchedulerState::new(vec![1]);
    let packet = PacketDescriptor {
        id: PayloadId(5),
        flow: FlowId(0),
        kind: PacketKind::Data,
        size_bytes: 1,
        ecn_marked: false,
    };
    let insert = |state: &mut WfqSchedulerState, queue: &mut std::collections::VecDeque<_>| {
        wfq::enqueue::<wfq::Exact>(state, queue, packet, 0, 1_000_000, NodeId(2))
    };
    state
        .packet_finish_times
        .insert(PayloadId(1), Ratio::from_integer(BigUint::from(7_u8)));
    state.packet_finish_times.insert(
        PayloadId(2),
        Ratio::new_raw(BigUint::from(16_u8), BigUint::from(2_u8)),
    );
    for (missing, finish) in [(4, 10_u8), (3, 9)] {
        assert_eq!(
            insert(&mut state, &mut queue),
            Err(ExecutionError::MissingWfqFinishTag {
                node: NodeId(2),
                payload: PayloadId(missing)
            }),
        );
        assert_eq!(queue.len(), 4);
        state.packet_finish_times.insert(
            PayloadId(missing),
            Ratio::from_integer(BigUint::from(finish)),
        );
    }
    // The equal tag stays ahead.
    insert(&mut state, &mut queue).unwrap();
    assert_eq!(queue, [1, 2, 5, 3, 4].map(PayloadId));
}

#[test]
fn sp_insertion_preserves_wrapped_ties_and_reads_only_what_it_needs() {
    let mut image = crate::cpu::target_interleaved_outbox_image();
    let mut queue = image.switch_states[1].queues[0].clone();
    queue.scheduler = SchedulerKind::static_priority(vec![2, 2, 1]);
    let missing = PayloadId(99);
    queue.queue.push_back(image.initial_packets[2].id);
    queue.queue.push_back(image.initial_packets[2].id);
    queue.queue.push_back(missing);
    queue.queue.push_front(image.initial_packets[1].id);
    queue.queue.push_front(image.initial_packets[0].id);
    assert_eq!(queue.queue.as_slices().1.len(), 3);

    for indexed in [false, true] {
        if indexed {
            let packet = image.initial_packets[0];
            image
                .initial_packets
                .extend((100..132).map(|id| PacketDescriptor {
                    id: PayloadId(id),
                    ..packet
                }));
        }
        let state = TransitionState::new(&image, ObservationMode::Summary).unwrap();
        assert_eq!(state.packets.is_indexed(), indexed);
        let position = |queue: &crate::SwitchQueueState| {
            state.switch_sp_insertion_position(image.nodes[2], queue, &[2, 2, 1], FlowId(0))
        };
        assert_eq!(position(&queue), Ok(2));
        // Only an unvalidated image can lack a packet, and only one the search reads matters.
        queue.queue.swap(3, 4);
        assert_eq!(
            position(&queue),
            Err(ExecutionError::UnknownPacket(missing))
        );
        queue.queue.swap(3, 4);
    }
}

#[test]
fn service_uses_the_selected_packet_when_the_wakeup_names_another() {
    for pfc in [false, true] {
        let mut image = crate::cpu::target_interleaved_outbox_image();
        let node = image.nodes[2];
        let mut wakeup = image.initial_events[0];
        wakeup.target = node.id;
        wakeup.kind = EventKind::TxReady;
        let queue = &mut image.switch_states[1].queues[0];
        if pfc {
            queue.pfc = Some(crate::SwitchLinkControl::Pfc(
                crate::PfcQueueState::default(),
            ));
        }
        // The selected packet continues through a different logical port.
        image.flows[2].route.push(LinkId(3));
        queue.tx_ready_pending = true;
        image.initial_packets[2].size_bytes = 2;
        let selected = image.initial_packets[2].id;
        assert_ne!(wakeup.payload, selected);
        queue.queue.push_back(selected);
        let mut state = TransitionState::new(&image, ObservationMode::Full).unwrap();
        let mut children = vec![];
        state
            .switch_tx_ready::<false>(node, wakeup, &mut children)
            .unwrap();
        assert_eq!(children.len(), 2);
        assert_eq!(children[0].kind, EventKind::TxComplete);
        assert_eq!(children[0].key.time_ns, wakeup.key.time_ns + 2);
        assert_eq!(children[1].target, NodeId(3));
        assert!(children.iter().all(|child| child.payload == selected));
    }
}

#[test]
fn bad_next_hop_is_reported_only_after_the_completion_child() {
    for exhausted in [false, true] {
        let mut image = crate::cpu::target_interleaved_outbox_image();
        let node = image.nodes[2];
        let mut event = image.initial_events[0];
        event.target = node.id;
        event.kind = EventKind::TxReady;
        image.flows[0].route.push(LinkId(99));
        let port = &mut image.switch_states[1];
        if exhausted {
            port.next_origin_seq = u64::MAX;
        }
        port.queues[0].queue.push_back(event.payload);
        port.queues[0].tx_ready_pending = true;
        let mut state = TransitionState::new(&image, ObservationMode::Summary).unwrap();
        let mut children = vec![];
        let error = state
            .switch_tx_ready::<false>(node, event, &mut children)
            .unwrap_err();
        if exhausted {
            assert_eq!(error, ExecutionError::OriginSequenceOverflow(node.id));
            assert!(children.is_empty());
        } else {
            assert_eq!(error, ExecutionError::UnknownLink(LinkId(99)));
            assert_eq!(children.len(), 1);
            assert_eq!(children[0].kind, EventKind::TxComplete);
            assert_eq!(children[0].payload, event.payload);
        }
    }
}

/// `proofs/Proof/Dispatch/SwitchArmWitness.lean` replays this completion through the model of the
/// arm. A wake names the packet the port may serve next, not the one that completed.
#[test]
fn a_completion_wakes_for_the_next_packet() {
    let mut image = crate::cpu::target_interleaved_outbox_image();
    // The switches send four times slower than the source, so packets wait.
    image.stop_time_ns = 100;
    for link in &mut image.links[1..3] {
        link.rate_bps /= 4;
    }
    let mut seen = Vec::new();
    run_scalar_events(
        &image,
        None,
        ObservationMode::Full,
        |state, event, children| {
            let node = state.node_descriptor(event.target).unwrap();
            if (node.kind, event.kind) == (NodeKind::Switch, EventKind::TxComplete) {
                let port = &state.switch_states[node.state_slot as usize];
                let queue = &port.queues[0];
                assert_eq!(queue.in_service, None);
                seen.push((
                    event,
                    children.to_vec(),
                    queue.queue.iter().map(|id| id.0).collect::<Vec<_>>(),
                    (
                        queue.tx_ready_pending,
                        port.next_origin_seq,
                        port.departed_packets,
                    ),
                ));
            }
        },
    )
    .unwrap();
    let event = |phase, origin_seq, kind, payload| Event {
        key: EventKey {
            time_ns: 5,
            phase,
            origin_node: NodeId(2),
            origin_seq,
        },
        target: NodeId(2),
        kind,
        payload: PayloadId(payload),
    };
    assert_eq!(seen.len(), 3);
    // Packet 0 completes while packet 10 waits.
    assert_eq!(
        seen[0],
        (
            event(1, 1, EventKind::TxComplete, 0),
            vec![event(2, 3, EventKind::TxReady, 10)],
            vec![10],
            (true, 4, 1),
        )
    );
}
