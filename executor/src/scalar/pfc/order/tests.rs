use super::*;

#[test]
fn split_order_tracks_each_class_and_preserves_the_blocked_prefix() {
    let left = [PayloadId(91), PayloadId(30)];
    let right = [PayloadId(15), PayloadId(43)];
    let class = |p: PayloadId| Ok((p.0 % 8) as usize);
    let mut order: PfcClassOrder =
        PfcClassOrder::build(Default::default(), &left, &right, class).unwrap();
    assert_eq!(order.next_seq, 4);
    assert_eq!(order.classes[3], [0, 3]);
    let mut paused = [false; 8];
    paused[3] = true;
    let first = Waiting::from_slices((&left, &right), Some(&order))
        .first(NodeId(1), &paused, |_| {
            panic!("indexed selection read a packet")
        })
        .unwrap();
    assert_eq!(first, (Some((1, PayloadId(30))), 0));
    assert_eq!(order.pop(6), Some(1));
    order.push(3);
    assert_eq!(order.classes[3], [0, 3, 4]);
    assert_eq!(order.next_seq, 5);
}

#[test]
fn build_stops_at_the_first_unreadable_descriptor() {
    let bad = PayloadId(5);
    let fail = |p| {
        assert_eq!(p, bad);
        Err(ExecutionError::UnknownPacket(p))
    };
    let result: Result<PfcClassOrder, _> =
        PfcClassOrder::build(Default::default(), &[bad], &[PayloadId(9)], fail);
    assert!(matches!(
        result,
        Err(ExecutionError::UnknownPacket(PayloadId(5)))
    ));
}

#[test]
fn service_rechecks_the_gate_and_keeps_original_round_robin_positions() {
    let f = crate::FlowDescriptor {
        id: FlowId(9),
        source: NodeId(2),
        target: NodeId(1),
        priority: 1,
        feedback_priority: 4,
        dctcp: false,
        route: vec![LinkId(3)],
        reverse_route: vec![LinkId(7)],
    };
    let q = std::collections::VecDeque::from([PayloadId(12), PayloadId(8), PayloadId(5)]);
    let mut sets: [BTreeSet<NodeId>; 8] = Default::default();
    let packet = |id| {
        Ok(PacketDescriptor {
            id,
            flow: f.id,
            size_bytes: 64,
            ecn_marked: false,
            kind: if id == PayloadId(12) {
                PacketKind::Data
            } else {
                PacketKind::DcqcnCnp(crate::DcqcnCnpHeader {
                    trigger_payload: PayloadId(12),
                })
            },
        })
    };
    let flow = |_| Ok(&f);
    let (open, reads) = first(
        NodeId(2),
        &q,
        &sets,
        None::<&PfcClassOrder>,
        |_| panic!("unpaused service read a packet"),
        |_, _| panic!("unpaused service read a class"),
    )
    .unwrap();
    assert_eq!((open, reads), (Some((0, PayloadId(12))), 0));
    sets[1].insert(NodeId(18));
    let (hit, reads) = first(
        NodeId(2),
        &q,
        &sets,
        None::<&PfcClassOrder>,
        packet,
        |_, kind| Ok(usize::from(f.packet_priority(kind))),
    )
    .unwrap();
    assert_eq!((hit, reads), (Some((1, PayloadId(8))), 2));
    let winner = selected(hit, packet, |_| Ok((&f, Some(LinkId(7)))))
        .unwrap()
        .unwrap();
    assert_eq!(winner.priority, 4);
    assert_eq!(winner.packet.id, PayloadId(8));
    let eligible = candidates(&q, Some(&sets), packet, flow, |_, kind| {
        assert!(matches!(kind, PacketKind::DcqcnCnp(_)));
        Ok(Some(LinkId(7)))
    })
    .unwrap();
    assert_eq!(eligible.packets.len(), 2);
    let winner = eligible.winner(1);
    assert_eq!(winner.packet.id, PayloadId(5));
    assert_eq!(winner.position, 2);
    assert_eq!(winner.priority, 4);
    assert_eq!(winner.incoming_link, Some(LinkId(7)));
}

#[test]
fn restore_counts_split_slices_and_only_indexes_a_paused_fifo() {
    let mut sets: [BTreeSet<NodeId>; 8] = Default::default();
    sets[6].insert(NodeId(3));
    let left = [PayloadId(23)];
    let right = [PayloadId(4), PayloadId(65)];
    let state = |fifo, controllers| {
        restore(NodeId(7), fifo, controllers, (&left, &right), |id| {
            Some(id.0)
        })
    };
    assert_eq!(state(true, Some(&sets)).unwrap(), (92, true));
    assert_eq!(state(false, Some(&sets)).unwrap(), (92, false));
    assert_eq!(state(true, None).unwrap(), (92, false));
    let clear = [(); 8].map(|()| BTreeSet::new());
    assert_eq!(state(true, Some(&clear)).unwrap(), (92, false));

    let limited = restore(NodeId(7), true, Some(&sets), (&left, &right), |id| {
        assert_ne!(id, PayloadId(65));
        Some(u64::MAX)
    });
    assert!(matches!(
        limited,
        Err(ExecutionError::CounterOverflow(NodeId(7)))
    ));
    let missing = restore(NodeId(7), true, Some(&sets), (&left, &right), |_| None);
    assert!(matches!(
        missing,
        Err(ExecutionError::UnknownPacket(PayloadId(23)))
    ));
}
