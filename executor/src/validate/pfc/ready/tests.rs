use std::collections::BTreeSet;

use super::{eligible, missing};
use crate::{FlowDescriptor, FlowId, NodeId, PacketDescriptor, PacketKind, PayloadId};

#[test]
fn split_queue_checks_the_packet_class_and_stops_at_the_first_eligible_waiter() {
    let flow = FlowDescriptor {
        id: FlowId(0),
        source: NodeId(0),
        target: NodeId(1),
        priority: 7,
        feedback_priority: 0,
        dctcp: false,
        route: vec![],
        reverse_route: vec![],
    };
    let data = PacketDescriptor {
        id: PayloadId(1),
        flow: flow.id,
        size_bytes: 100,
        ecn_marked: false,
        kind: PacketKind::Data,
    };
    let reply = PacketDescriptor {
        id: PayloadId(2),
        kind: PacketKind::RoceAck(crate::RoceAckHeader {
            acknowledgment: 0,
            echoed_sent_time_ns: 0,
            acknowledged_bytes: 0,
            ce_echo: true,
        }),
        ..data
    };
    let mut sets: [BTreeSet<NodeId>; 8] = Default::default();
    sets[7].extend([NodeId(3), NodeId(4)]);
    sets[0].insert(NodeId(5));
    let read = |id| match id {
        x if x == data.id => Some((&flow, &data)),
        x if x == reply.id => Some((&flow, &reply)),
        _ => panic!("read past the first eligible packet"),
    };
    let left = [data.id];
    let right = [reply.id];
    let both = (left.as_slice(), right.as_slice());
    assert!(!eligible(both, Some(&sets), BTreeSet::is_empty, read));
    sets[7].remove(&NodeId(3));
    assert!(!eligible(both, Some(&sets), BTreeSet::is_empty, read));
    sets[0].clear();
    assert!(eligible(
        (&left, &[reply.id, PayloadId(99)]),
        Some(&sets),
        BTreeSet::is_empty,
        read,
    ));
    sets[7].clear();
    assert!(eligible(
        (&left, &[PayloadId(99)]),
        Some(&sets),
        BTreeSet::is_empty,
        read,
    ));
    assert!(eligible(
        both,
        None::<&[BTreeSet<NodeId>; 8]>,
        BTreeSet::is_empty,
        read,
    ));
}

#[test]
fn host_keeps_unresolved_waiters_eligible_and_empty_queues_ineligible() {
    let sets: [BTreeSet<NodeId>; 8] = Default::default();
    assert!(!eligible(
        (&[], &[]),
        Some(&sets),
        BTreeSet::is_empty,
        |_| unreachable!(),
    ));
    assert!(eligible(
        (&[], &[PayloadId(0), PayloadId(1)]),
        Some(&sets),
        BTreeSet::is_empty,
        |id| {
            assert_eq!(id, PayloadId(0));
            None
        },
    ));
}

#[test]
fn missing_service_requires_an_eligible_packet_and_no_busy_or_pending_service() {
    for eligible in [false, true] {
        for busy in [None, Some(PayloadId(0))] {
            for pending in [false, true] {
                assert_eq!(
                    missing(eligible, busy, pending),
                    (eligible, busy, pending) == (true, None, false)
                );
            }
        }
    }
}
