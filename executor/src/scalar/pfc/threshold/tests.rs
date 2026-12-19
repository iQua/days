use super::*;

fn parent() -> Event {
    Event {
        key: EventKey {
            time_ns: 17,
            phase: 0,
            origin_node: NodeId(4),
            origin_seq: 1,
        },
        target: NodeId(5),
        kind: EventKind::RemoteArrival,
        payload: PayloadId(91),
    }
}

fn trigger(bytes: u64) -> Trigger {
    Trigger {
        key: parent().key,
        node: NodeId(5),
        queue_id: 0,
        priority: 6,
        flow: FlowId(12),
        bytes,
    }
}

fn monitor() -> PfcIngressState {
    PfcIngressState {
        controlled_link: LinkId(3),
        control_channel_index: 1,
        buffer_capacity_bytes: [120; 8],
        max_frame_bytes: [60; 8],
        xoff_threshold_bytes: [100; 8],
        xon_threshold_bytes: [90; 8],
        occupancy_bytes: [90; 8],
        pause_asserted: [false; 8],
    }
}

#[test]
fn capacity_precedes_queue_policy_and_only_accepted_bytes_count() {
    let mut m = monitor();
    for bytes in [31, u64::MAX] {
        let (action, (frame, trace)) =
            arrive(Some(&mut m), trigger(bytes), || panic!("queue consulted")).unwrap();
        assert!(action.is_none() && frame.is_none() && trace.is_none());
        assert_eq!(m, monitor());
    }
    for policy in [
        Ok(QueueAdmissionAction::Drop),
        Err(ExecutionError::CounterOverflow(NodeId(5))),
    ] {
        let result = arrive(Some(&mut m), trigger(30), || policy);
        assert_eq!(
            result.map(|(a, (f, r))| {
                assert!(f.is_none() && r.is_none());
                a.unwrap()
            }),
            policy
        );
        assert_eq!(m, monitor());
    }
    let (action, (plan, row)) =
        arrive(Some(&mut m), trigger(30), || Ok(QueueAdmissionAction::Mark)).unwrap();
    assert_eq!(action, Some(QueueAdmissionAction::Mark));
    assert!(plan.unwrap().header.pause);
    assert_eq!(row.unwrap().after_occupancy_bytes, 120);
    assert_eq!(m.occupancy_bytes[6], 120);
}

#[test]
fn inclusive_xoff_then_xon_with_hysteresis_and_exact_trace() {
    let mut m = monitor();
    let (_, (frame, row)) = arrive(Some(&mut m), trigger(10), || {
        Ok(QueueAdmissionAction::Enqueue)
    })
    .unwrap();
    let pause = frame.unwrap();
    assert_eq!(pause.channel_index, 1);
    assert_eq!(pause.flow, FlowId(12));
    assert_eq!(
        pause.header,
        PfcHeader {
            controlled_link: LinkId(3),
            priority: 6,
            pause: true
        }
    );
    let add = PfcThresholdTransitionRecord {
        key: parent().key,
        node: NodeId(5),
        queue_id: 0,
        controlled_link: LinkId(3),
        priority: 6,
        xon_bytes: 90,
        xoff_bytes: 100,
        buffer_capacity_bytes: 120,
        amount_bytes: 10,
        action: PfcOccupancyAction::Admit,
        before_occupancy_bytes: 90,
        before_asserted: false,
        after_occupancy_bytes: 100,
        after_asserted: true,
        emitted: Some(PfcControlAction::Pause),
    };
    assert_eq!(row, Some(add));
    let (_, (frame, row)) = arrive(Some(&mut m), trigger(1), || {
        Ok(QueueAdmissionAction::Enqueue)
    })
    .unwrap();
    assert!(frame.is_none() && row.unwrap().emitted.is_none());
    let key = EventKey {
        phase: 2,
        ..parent().key
    };
    let (frame, row) = drain(Some(&mut m), Trigger { key, ..trigger(10) }).unwrap();
    assert!(frame.is_none() && row.unwrap().after_asserted);
    let (frame, row) = drain(Some(&mut m), Trigger { key, ..trigger(1) }).unwrap();
    let resume = frame.unwrap();
    assert_eq!(
        resume.header,
        PfcHeader {
            pause: false,
            ..pause.header
        }
    );
    assert_eq!(
        row,
        Some(PfcThresholdTransitionRecord {
            key,
            action: PfcOccupancyAction::Drain,
            amount_bytes: 1,
            before_occupancy_bytes: 91,
            before_asserted: true,
            after_occupancy_bytes: 90,
            after_asserted: false,
            emitted: Some(PfcControlAction::Resume),
            ..add
        })
    );
    assert_eq!(m, monitor());
    assert_eq!(
        drain(Some(&mut m), trigger(91)).err(),
        Some(ExecutionError::CounterOverflow(NodeId(5)))
    );
    assert_eq!(m, monitor());
}

#[test]
fn disabled_and_absent_monitors_leave_the_decision_to_the_queue() {
    let mut disabled = monitor();
    disabled.xoff_threshold_bytes[6] = 0;
    let before = disabled.clone();
    for mut m in [Some(&mut disabled), None] {
        let (action, (frame, row)) = arrive(m.as_deref_mut(), trigger(u64::MAX), || {
            Ok(QueueAdmissionAction::Mark)
        })
        .unwrap();
        assert_eq!(action, Some(QueueAdmissionAction::Mark));
        assert!(frame.is_none() && row.is_none());
        let (frame, row) = drain(m, trigger(u64::MAX)).unwrap();
        assert!(frame.is_none() && row.is_none());
    }
    assert_eq!(disabled, before);
}

#[test]
fn reverse_lane_retains_the_trigger_and_checks_identity_before_time() {
    let channel = RemoteChannel {
        source: NodeId(5),
        target: NodeId(4),
        link: LinkId(8),
        event_kind: EventKind::RemoteArrival,
        min_delay_ns: 8,
    };
    let channels = [
        RemoteChannel {
            target: NodeId(0),
            ..channel
        },
        channel,
    ];
    let (_, (frame, _)) = arrive(Some(&mut monitor()), trigger(10), || {
        Ok(QueueAdmissionAction::Enqueue)
    })
    .unwrap();
    let plan = frame.unwrap();
    let mut children = vec![parent()];
    let mut seq = 2;
    let mut inserted = vec![];
    deliver(
        plan,
        &channels,
        8,
        parent(),
        &mut seq,
        &mut |packet, now| {
            inserted.push((packet, now));
            Ok(())
        },
        &mut children,
    )
    .unwrap();
    assert_eq!(
        inserted,
        [(
            PacketDescriptor {
                id: PayloadId(21),
                flow: FlowId(12),
                size_bytes: 64,
                ecn_marked: false,
                kind: PacketKind::Pfc(plan.header)
            },
            17
        )]
    );
    assert_eq!(seq, 3);
    assert_eq!(
        children,
        [
            parent(),
            Event {
                key: EventKey {
                    time_ns: 25,
                    phase: 0,
                    origin_node: NodeId(5),
                    origin_seq: 2
                },
                target: NodeId(4),
                kind: EventKind::RemoteArrival,
                payload: PayloadId(21),
            }
        ]
    );
    let before = children.clone();
    let mut late = parent();
    late.key.time_ns = u64::MAX;
    seq = u64::MAX;
    assert_eq!(
        deliver(
            plan,
            &[],
            8,
            late,
            &mut seq,
            &mut |_, _| panic!(),
            &mut children
        ),
        Err(ExecutionError::UnknownLink(LinkId(3)))
    );
    assert_eq!(
        deliver(
            plan,
            &channels,
            8,
            late,
            &mut seq,
            &mut |_, _| panic!(),
            &mut children
        ),
        Err(ExecutionError::PayloadSequenceOverflow(NodeId(5)))
    );
    assert_eq!(seq, u64::MAX);
    seq = 2;
    assert_eq!(
        deliver(
            plan,
            &channels,
            8,
            late,
            &mut seq,
            &mut |p, _| Err(ExecutionError::DuplicatePayload(p.id)),
            &mut children
        ),
        Err(ExecutionError::DuplicatePayload(PayloadId(21)))
    );
    assert_eq!(
        deliver(
            plan,
            &channels,
            8,
            late,
            &mut seq,
            &mut |packet, now| {
                inserted.push((packet, now));
                Ok(())
            },
            &mut children
        ),
        Err(ExecutionError::Time(TimeError::ArrivalOverflow))
    );
    assert_eq!(inserted[1], (inserted[0].0, u64::MAX));
    assert_eq!(children, before);
    assert_eq!(seq, 2);
}
