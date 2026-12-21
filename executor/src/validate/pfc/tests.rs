use std::cell::Cell;

use super::*;
use crate::{DcqcnCnpHeader, FlowId, LinkId, NodeId, PacketKind, RoceAckHeader, TcpAckHeader};

fn monitor() -> PfcIngressState {
    let mut m = PfcIngressState {
        controlled_link: LinkId(0),
        control_channel_index: 1,
        buffer_capacity_bytes: [0; 8],
        max_frame_bytes: [0; 8],
        xoff_threshold_bytes: [0; 8],
        xon_threshold_bytes: [0; 8],
        occupancy_bytes: [0; 8],
        pause_asserted: [false; 8],
    };
    m.xoff_threshold_bytes[7] = 1_000;
    m.xon_threshold_bytes[7] = 500;
    m.buffer_capacity_bytes[7] = 3_005;
    m.max_frame_bytes[7] = 1_000;
    m
}

fn link() -> LinkDescriptor {
    LinkDescriptor {
        id: LinkId(0),
        source: NodeId(0),
        target: NodeId(1),
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    }
}

fn flow() -> FlowDescriptor {
    FlowDescriptor {
        id: FlowId(0),
        source: NodeId(0),
        target: NodeId(1),
        priority: 7,
        feedback_priority: 0,
        dctcp: false,
        route: vec![LinkId(0)],
        reverse_route: vec![],
    }
}

fn packet(id: u64, size_bytes: u64, kind: PacketKind) -> PacketDescriptor {
    PacketDescriptor {
        id: PayloadId(id),
        flow: FlowId(0),
        size_bytes,
        ecn_marked: false,
        kind,
    }
}

#[test]
fn split_queue_counts_only_enabled_waiters_on_this_link() {
    let mut m = monitor();
    let first = [PayloadId(1), PayloadId(2)];
    let second = [PayloadId(3), PayloadId(4)];
    let flow = flow();
    let data = packet(1, 250, PacketKind::Data);
    let cnp = packet(
        3,
        400,
        PacketKind::DcqcnCnp(DcqcnCnpHeader {
            trigger_payload: data.id,
        }),
    );
    let ack = packet(
        4,
        500,
        PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: 0,
            acknowledged_bytes: 0,
            echoed_sent_time_ns: 0,
        }),
    );
    let check = |m: &PfcIngressState| {
        let mut reachable = [0; 8];
        reachable[7] = 1_000;
        let reads = Cell::new(0);
        let result = validate_ingress(m, &link(), 6, &reachable, (&first, &second), |payload| {
            reads.set(reads.get() + 1);
            assert_eq!(payload.0, reads.get());
            match payload.0 {
                1 => Some((&flow, &data)),
                2 => None,                // another link
                3 => Some((&flow, &cnp)), // disabled feedback class
                4 => Some((&flow, &ack)), // TCP ACKs stay in the data class
                _ => unreachable!(),
            }
        });
        assert_eq!(reads.get(), 4);
        result
    };

    // Both histories are possible strictly between XON and XOFF.
    m.occupancy_bytes[7] = 750;
    assert_eq!(check(&m), Ok(()));
    m.pause_asserted[7] = true;
    assert_eq!(check(&m), Ok(()));
    m.buffer_capacity_bytes[7] -= 1;
    assert_eq!(check(&m), Err(IngressError::Headroom(7, 2_005)));

    // Occupancy precedes any priority diagnostic, including priority zero.
    m.pause_asserted[0] = true;
    assert_eq!(check(&m), Err(IngressError::Disabled(0)));
    m.occupancy_bytes[7] = 749;
    let mut expected = [0; 8];
    expected[7] = 750;
    assert_eq!(check(&m), Err(IngressError::Occupancy(expected)));
}

#[test]
fn receiver_feedback_counts_in_its_own_class() {
    let mut m = monitor();
    m.occupancy_bytes[7] = 64;
    let flow = FlowDescriptor {
        priority: 0,
        feedback_priority: 7,
        ..flow()
    };
    let reply = RoceAckHeader {
        acknowledgment: 0,
        echoed_sent_time_ns: 0,
        acknowledged_bytes: 0,
        ce_echo: false,
    };
    for kind in [
        PacketKind::RoceAck(reply),
        PacketKind::RoceNack(reply),
        PacketKind::DcqcnCnp(DcqcnCnpHeader {
            trigger_payload: PayloadId(1),
        }),
    ] {
        let p = packet(2, 64, kind);
        let result = validate_ingress(&m, &link(), 6, &[0; 8], (&[p.id], &[]), |_| {
            Some((&flow, &p))
        });
        assert_eq!(result, Ok(()));
    }
}

#[test]
fn ingress_checks_the_reaction_budget_before_the_waiting_bytes() {
    let mut controlled = link();
    let flow = flow();
    let first = packet(0, u64::MAX, PacketKind::Data);
    let second = packet(1, u64::MAX, PacketKind::Data);
    let check = |link: &LinkDescriptor, delay| {
        validate_ingress(
            &monitor(),
            link,
            delay,
            &[0; 8],
            (&[first.id], &[second.id]),
            |id| Some((&flow, if id == first.id { &first } else { &second })),
        )
    };
    assert_eq!(check(&controlled, 6), Err(IngressError::OccupancyOverflow));
    controlled.rate_bps = u64::MAX;
    controlled.propagation_ns = u64::MAX;
    assert_eq!(
        check(&controlled, 2),
        Err(IngressError::Arithmetic(
            "PFC headroom rounding overflows u128"
        ))
    );
    assert_eq!(
        check(&controlled, 3),
        Err(IngressError::Arithmetic(
            "PFC line-rate headroom product overflows u128"
        ))
    );
}
