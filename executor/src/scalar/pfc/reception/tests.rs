use super::*;

#[test]
fn mask_and_snapshot_use_the_addressed_set() {
    let mut sets: [BTreeSet<NodeId>; 8] = std::array::from_fn(|_| BTreeSet::new());
    for p in [7, 1, 5, 0] {
        sets[p].extend([NodeId(8), NodeId(2), NodeId(8)]);
    }
    assert_eq!(
        mask(&sets),
        [true, true, false, false, false, true, false, true]
    );
    assert_eq!(sets[7].members(), [NodeId(2), NodeId(8)]);
}

#[test]
fn class_reads_both_resident_descriptors_and_retains_lookup_errors() {
    let descriptor = crate::FlowDescriptor {
        id: FlowId(19),
        source: NodeId(8),
        target: NodeId(4),
        priority: 6,
        feedback_priority: 2,
        dctcp: false,
        route: vec![],
        reverse_route: vec![],
    };
    let header = crate::RoceAckHeader {
        acknowledgment: 1,
        echoed_sent_time_ns: 9,
        acknowledged_bytes: 1,
        ce_echo: false,
    };
    let payload = PayloadId(27);
    let packet = |id, kind| {
        assert_eq!(id, payload);
        Ok(PacketDescriptor {
            id,
            flow: descriptor.id,
            size_bytes: 64,
            ecn_marked: false,
            kind,
        })
    };
    let flow = |id| {
        assert_eq!(id, descriptor.id);
        Ok(&descriptor)
    };
    for (kind, expected) in [
        (PacketKind::Data, 6),
        (PacketKind::RoceAck(header), 2),
        (PacketKind::RoceNack(header), 2),
    ] {
        assert_eq!(class(payload, &|id| packet(id, kind), &flow), Ok(expected));
    }
    assert_eq!(
        class(
            payload,
            &|id| Err(ExecutionError::UnknownPacket(id)),
            &|_| panic!()
        ),
        Err(ExecutionError::UnknownPacket(payload))
    );
    let missing = |id| Err(ExecutionError::UnknownFlow(id));
    assert_eq!(
        class(payload, &|id| packet(id, PacketKind::Data), &missing),
        Err(ExecutionError::UnknownFlow(descriptor.id))
    );
}
