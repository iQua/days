use super::*;
use std::collections::VecDeque;

fn arrival() -> Event {
    Event {
        key: EventKey {
            time_ns: 42,
            phase: 0,
            origin_node: NodeId(4),
            origin_seq: 1,
        },
        target: NodeId(8),
        kind: EventKind::RemoteArrival,
        payload: PayloadId(77),
    }
}

fn data() -> PacketDescriptor {
    PacketDescriptor {
        id: arrival().payload,
        flow: FlowId(2),
        size_bytes: 10,
        kind: PacketKind::Data,
        ecn_marked: false,
    }
}

fn flow() -> FlowDescriptor {
    FlowDescriptor {
        id: data().flow,
        source: NodeId(1),
        target: NodeId(2),
        priority: 2,
        feedback_priority: 6,
        dctcp: false,
        route: vec![LinkId(7)],
        reverse_route: Vec::new(),
    }
}

fn monitor(id: u64) -> PfcIngressState {
    PfcIngressState {
        controlled_link: LinkId(id),
        control_channel_index: 0,
        buffer_capacity_bytes: [120; 8],
        max_frame_bytes: [60; 8],
        xoff_threshold_bytes: [100; 8],
        xon_threshold_bytes: [90; 8],
        occupancy_bytes: [90; 8],
        pause_asserted: [false; 8],
    }
}

#[test]
fn admission_and_service_use_the_actual_ingress_and_selected_packet() {
    let mut ingress = [monitor(3), monitor(7)];
    let mut sets: [BTreeSet<NodeId>; 8] = Default::default();
    sets[6].insert(NodeId(9));
    let (mut bytes, mut dropped, mut ready, mut busy) = (90, 0, false, None);
    let mut q = VecDeque::from([PayloadId(31)]);
    let mut order: order::PfcClassOrder =
        order::PfcClassOrder::build(Default::default(), &[PayloadId(31)], &[], |_| Ok(6)).unwrap();
    let response = arrive(
        arrival(),
        0,
        data(),
        &flow(),
        Some(LinkId(7)),
        Buffer {
            ingresses: &mut ingress,
            order: Some(&mut order),
            bytes: &mut bytes,
        },
        PortState {
            sets: Some(&sets),
            link: Some(LinkId(6)),
            busy,
        },
        &mut ready,
        &mut dropped,
        || {
            q.push_back(data().id);
            Ok(QueueAdmissionAction::Mark)
        },
    )
    .unwrap();
    assert!(response.kept && response.mark && ready);
    assert_eq!(response.token, Some(data().id));
    assert!(response.update.0.unwrap().header.pause);
    assert_eq!(ingress[0], monitor(3));
    assert_eq!(ingress[1].occupancy_bytes[2], 100);
    assert_eq!(bytes, 100);
    assert_eq!(order.classes[2], [1]);

    let parent = Event {
        payload: PayloadId(31),
        kind: EventKind::TxReady,
        ..arrival()
    };
    claim(parent, LinkId(6), busy, &mut ready).unwrap();
    let (id, update) = start(
        parent,
        0,
        PfcSelection {
            position: 1,
            packet: data(),
            priority: 2,
            incoming_link: Some(LinkId(7)),
        },
        Buffer {
            ingresses: &mut ingress,
            order: Some(&mut order),
            bytes: &mut bytes,
        },
        &mut q,
        &mut busy,
        |rest, payload| {
            assert_eq!(payload, data().id);
            assert_eq!(rest, &[parent.payload]);
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(id, data().id);
    assert_eq!(busy, Some(id));
    assert!(!ready);
    assert_eq!(q, [parent.payload]);
    assert!(!update.0.unwrap().header.pause);
    assert_eq!(update.1.unwrap().amount_bytes, data().size_bytes);
    assert_eq!(ingress, [monitor(3), monitor(7)]);
    assert_eq!(bytes, 90);
    assert_eq!(order.classes[6], [0]);
    assert!(order.classes[2].is_empty());
}

#[test]
fn veto_bypasses_policy_and_does_not_reserve_service() {
    let mut ingress = [monitor(7)];
    let (mut dropped, mut bytes, mut pending) = (0, 90, false);
    let sets: [BTreeSet<NodeId>; 8] = Default::default();
    let response = arrive(
        arrival(),
        0,
        PacketDescriptor {
            size_bytes: 31,
            ..data()
        },
        &flow(),
        Some(LinkId(7)),
        Buffer {
            ingresses: &mut ingress,
            order: None::<&mut order::PfcClassOrder>,
            bytes: &mut bytes,
        },
        PortState {
            sets: Some(&sets),
            link: Some(LinkId(6)),
            busy: None,
        },
        &mut pending,
        &mut dropped,
        || panic!("vetoed"),
    )
    .unwrap();
    assert!(!response.kept && !response.mark);
    assert!(response.choice.is_none() && response.token.is_none());
    assert!(response.update.0.is_none() && response.update.1.is_none());
    assert_eq!((dropped, bytes, pending), (1, 90, false));
    assert_eq!(ingress, [monitor(7)]);
}

#[test]
fn completion_counts_after_reserving_and_does_not_replace_a_pending_ready() {
    for pending in [false, true] {
        let mut bit = pending;
        let mut busy = Some(arrival().payload);
        let mut departed = 2;
        let next = complete(
            arrival(),
            Some(PayloadId(9)),
            &mut busy,
            &mut bit,
            &mut departed,
            || Ok(()),
        )
        .unwrap();
        assert_eq!((busy, bit, departed), (None, true, 3));
        assert_eq!(next, (!pending).then_some(PayloadId(9)));
    }
    let mut busy = Some(arrival().payload);
    let (mut bit, mut departed) = (false, u64::MAX);
    assert!(matches!(
        complete(
            arrival(),
            Some(PayloadId(9)),
            &mut busy,
            &mut bit,
            &mut departed,
            || Ok(())
        ),
        Err(ExecutionError::CounterOverflow(NodeId(8)))
    ));
    assert!(bit && busy.is_none());
}

#[test]
fn control_and_data_children_share_one_cursor_in_production_order() {
    let parent = Event {
        kind: EventKind::TxReady,
        ..arrival()
    };
    let plan = PfcFramePlan {
        channel_index: 0,
        flow: data().flow,
        header: PfcHeader {
            controlled_link: LinkId(7),
            priority: 2,
            pause: false,
        },
    };
    let reverse = crate::RemoteChannel {
        source: parent.target,
        target: NodeId(3),
        link: LinkId(13),
        event_kind: EventKind::RemoteArrival,
        min_delay_ns: 12,
    };
    for failed_target in [false, true] {
        let (mut cursor, mut out, mut descriptors) = (4, vec![], vec![]);
        let error = ExecutionError::UnknownLink(LinkId(12));
        let target = if failed_target {
            Err(error)
        } else {
            Ok(NodeId(1))
        };
        let result = publish(
            parent,
            Some(plan),
            Suffix::Service {
                payload: PayloadId(97),
                departure: 43,
                delivery: 49,
                target,
            },
            &[reverse],
            10,
            &mut cursor,
            &mut |packet, time| {
                descriptors.push((packet, time));
                Ok(())
            },
            &mut out,
        );
        assert_eq!(descriptors.len(), 1);
        assert_eq!((descriptors[0].0.id, descriptors[0].1), (PayloadId(48), 42));
        assert_eq!(out[0].payload, descriptors[0].0.id);
        assert_eq!(out[0].key.time_ns, 54);
        assert_eq!(
            (out[1].kind, out[1].payload),
            (EventKind::TxComplete, PayloadId(97))
        );
        if failed_target {
            assert_eq!(result, Err(error));
            assert_eq!(cursor, 6);
        } else {
            result.unwrap();
            assert_eq!(
                (out[2].kind, out[2].payload),
                (EventKind::RemoteArrival, PayloadId(97))
            );
            assert_eq!(cursor, 7);
        }
        assert_eq!(cursor, 4 + out.len() as u64);
        for (i, child) in out.iter().enumerate() {
            assert_eq!(child.key.origin_seq, 4 + i as u64);
        }
    }
}
