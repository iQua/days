use super::*;

fn arrival() -> Event {
    Event {
        key: EventKey {
            time_ns: 12,
            phase: 0,
            origin_node: NodeId(4),
            origin_seq: 7,
        },
        target: NodeId(8),
        kind: EventKind::RemoteArrival,
        payload: PayloadId(99),
    }
}

fn port() -> Port {
    Port {
        queue_id: 0,
        controllers: vec![NodeId(4)],
        paused: [false, false, true, true, false, false, false, false],
        in_service: None,
        ready: false,
        cursor: 13,
    }
}

fn control(pause: bool) -> PfcHeader {
    PfcHeader {
        controlled_link: LinkId(10),
        priority: 3,
        pause,
    }
}

// The second class stays paused. The first waiter of class three is beyond
// the ring boundary. The enqueue keys have gaps left by earlier service.
fn waiting(cached: bool) -> Waiting<'static> {
    let mut lanes = [Keys(&[], &[]); 8];
    lanes[2] = Keys(&[3], &[11, 22]);
    lanes[3] = Keys(&[19], &[32]);
    Waiting {
        payloads: (
            &[PayloadId(3), PayloadId(11)],
            &[PayloadId(19), PayloadId(22), PayloadId(32)],
        ),
        order: cached.then_some(lanes),
    }
}

#[test]
fn last_release_selects_the_same_wrapped_waiter_without_a_fifo_scan() {
    for cached in [false, true] {
        let parent = arrival();
        let mut children = vec![parent];
        let mut p = port();
        p.cursor = u64::MAX - 1;
        let step = p
            .receive(
                parent,
                control(false),
                waiting(cached),
                |id| {
                    assert!(!cached && id.0 <= 19);
                    Ok(if id.0 == 19 { 3 } else { 2 })
                },
                &mut children,
            )
            .unwrap();
        assert_eq!(step.emission, Ok(()));
        assert_eq!(step.reads, if cached { 0 } else { 3 });
        assert!(step.ready);
        assert_eq!(step.cursor, u64::MAX);
        assert_eq!(step.terminal, parent.payload);
        assert_eq!(step.record.before_controllers, [NodeId(4)]);
        assert!(step.record.after_controllers.is_empty());
        assert_eq!(step.record.action, PfcControlAction::Resume);
        assert_eq!(
            children,
            [
                parent,
                Event {
                    key: EventKey {
                        time_ns: 12,
                        phase: 2,
                        origin_node: NodeId(8),
                        origin_seq: u64::MAX - 1
                    },
                    target: NodeId(8),
                    kind: EventKind::TxReady,
                    payload: PayloadId(19),
                }
            ]
        );
    }
}

#[test]
fn stale_frames_other_holders_and_busy_or_pending_service_commit_only_the_edit() {
    for (before, pause, busy, pending, after) in [
        (vec![], false, false, false, vec![]),
        (vec![4], true, false, false, vec![4]),
        (vec![1, 9], true, false, false, vec![1, 4, 9]),
        (vec![1, 9], false, false, false, vec![1, 9]),
        (vec![1, 4, 9], false, false, false, vec![1, 9]),
        (vec![4], false, true, false, vec![]),
        (vec![4], false, false, true, vec![]),
    ] {
        let mut p = port();
        p.controllers = before.into_iter().map(NodeId).collect();
        p.paused[3] = !p.controllers.is_empty();
        p.in_service = busy.then_some(PayloadId(1));
        p.ready = pending;
        let mut children = vec![];
        let step = p
            .receive(
                arrival(),
                control(pause),
                waiting(false),
                |_| panic!("no search"),
                &mut children,
            )
            .unwrap();
        assert_eq!(
            step.record.after_controllers,
            after.into_iter().map(NodeId).collect::<Vec<_>>()
        );
        assert_eq!(step.ready, pending);
        assert_eq!((step.cursor, step.reads), (13, 0));
        assert_eq!(step.emission, Ok(()));
        assert!(children.is_empty());
    }
}

#[test]
fn an_exhausted_cursor_still_records_the_release_without_appending() {
    let mut p = port();
    p.cursor = u64::MAX;
    p.paused[2] = false;
    let mut children = vec![arrival()];
    let step = p
        .receive(
            arrival(),
            control(false),
            waiting(false),
            |_| panic!("all clear"),
            &mut children,
        )
        .unwrap();
    assert_eq!(
        step.emission,
        Err(ExecutionError::OriginSequenceOverflow(NodeId(8)))
    );
    assert!(step.record.after_controllers.is_empty());
    assert!(step.ready);
    assert_eq!((step.cursor, step.reads), (u64::MAX, 0));
    assert_eq!(children, [arrival()]);
}

#[test]
fn every_pause_mask_agrees_with_physical_order_across_both_ring_splits() {
    // A second pass over the classes gives each class a wrapped front and
    // includes every possible choice of the first serviceable class.
    let labels = [3, 6, 4, 1, 7, 2, 5, 0, 7, 5, 1, 6, 0, 3, 2, 4];
    let ids = std::array::from_fn::<_, 16, _>(|i| PayloadId(i as u64));
    let mut keys: [Vec<u64>; 8] = Default::default();
    for (i, class) in labels.into_iter().enumerate() {
        keys[class].push(3 * i as u64 + 8);
    }
    for split in 0..=ids.len() {
        for cut in 0..=2 {
            let order = keys.each_ref().map(|lane| {
                let (a, b) = lane.split_at(cut);
                Keys(a, b)
            });
            for mask in 0_u8..=u8::MAX {
                let paused = std::array::from_fn(|i| (mask >> i) & 1 == 1);
                let expected = ids
                    .iter()
                    .copied()
                    .enumerate()
                    .find(|(i, _)| !paused[labels[*i]]);
                let waiting = Waiting {
                    payloads: ids.split_at(split),
                    order: Some(order),
                };
                let result = waiting.first(NodeId(8), &paused, |_| {
                    panic!("indexed lookup scanned a packet")
                });
                assert_eq!(result, Ok((expected, 0)));

                let reads = if mask == 0 {
                    0
                } else {
                    expected.map_or(ids.len(), |(i, _)| i + 1)
                };
                let waiting = Waiting {
                    payloads: ids.split_at(split),
                    order: None,
                };
                let scan = waiting.first(NodeId(8), &paused, |id| Ok(labels[id.0 as usize]));
                assert_eq!(scan, Ok((expected, reads)));
            }
        }
    }
}

pub(super) fn parked(flow: u64, anchor: u64, interval: u64) -> crate::FlowGeneratorState {
    let token = PayloadId(100 + flow);
    crate::FlowGeneratorState {
        flow: FlowId(flow),
        packets_emitted: 0,
        bytes_emitted: 0,
        next_emission: crate::ScheduledEmission {
            status: GeneratorStatus::Blocked,
            departure_time_ns: anchor,
            payload: token,
        },
        rng_state: 17,
        feedback: crate::GeneratorFeedbackState {
            arrivals: 0,
            outstanding_bytes: 0,
            unacknowledged_bytes: 0,
        },
        kind: FlowGeneratorKind::Roce(crate::RoceGenerator {
            pacer: crate::RocePacer {
                first_pacing_time_ns: anchor,
                pacing_interval_ns: interval,
                mtu_bytes: 1000,
                total_bytes: 2000,
                credit_quanta: 0,
            },
            controller: crate::DcqcnController::fixed_rate(10_000_000_000),
            pacing_timer_payload: token,
            next_psn: 0,
            snd_una: 0,
            rto_deadline_ns: 0,
            rto_ns: 0,
            window_bytes: 0,
            pacer_armed: false,
            variable_window: false,
            window_parked: false,
            congestion_control: crate::RoceCongestionControl::None,
        }),
    }
}

#[test]
fn host_releases_only_the_indexed_pairs_and_wakes_before_their_timers() {
    let skipped = parked(4, 0, 1);
    let mut generators = [parked(1, 0, 4), skipped, parked(7, 3, 7), parked(8, 3, 5)];
    let mut positions = [0, 2, 3].into_iter();
    let mut children = vec![arrival()];
    let step = port().receive_host(
        arrival(),
        control(false),
        16,
        waiting(false).payloads,
        |id| {
            assert!(id.0 <= 19);
            Ok(if id.0 == 19 { 3 } else { 2 })
        },
        ProbedTable::new(&mut generators, &mut StageScanProbe::default()),
        &None,
        || positions.next(),
        |_| Ok(3),
        &mut children,
    );
    assert_eq!(step.result, Ok(()));
    assert!(step.drained && step.ready);
    assert!(step.record.after_controllers.is_empty());
    assert_eq!(step.terminal, arrival().payload);
    assert_eq!(step.cursor, 16);
    assert_eq!(generators[1], skipped);
    assert_eq!(generators[2].next_emission.status, GeneratorStatus::Stopped);
    assert_eq!(generators[2].next_emission.departure_time_ns, 17);
    assert_eq!(children[0], arrival());
    assert_eq!(
        children[1..]
            .iter()
            .map(|e| (e.key.origin_seq, e.key.time_ns, e.kind, e.payload.0))
            .collect::<Vec<_>>(),
        [
            (13, 12, EventKind::TxReady, 19),
            (14, 16, EventKind::PacingTimer, 101),
            (15, 13, EventKind::PacingTimer, 108),
        ]
    );
    assert_eq!(
        step.records
            .iter()
            .map(|row| {
                let crate::MechanismTransitionRecord::Roce(crate::RoceTransitionRecord::Sender(s)) =
                    row
                else {
                    panic!("unexpected row")
                };
                assert_eq!(s.kind, crate::RoceSenderKind::Resume);
                s.flow.0
            })
            .collect::<Vec<_>>(),
        [1, 7, 8]
    );
}

#[test]
fn host_restarts_only_on_last_release_even_when_busy_or_already_pending() {
    for (controllers, busy, ready, release) in [
        (vec![], false, false, false),
        (vec![4, 5], false, false, false),
        (vec![4], false, true, true),
        (vec![4], true, false, true),
    ] {
        let mut p = port();
        p.controllers = controllers.into_iter().map(NodeId).collect();
        p.paused[3] = !p.controllers.is_empty();
        p.in_service = busy.then_some(PayloadId(2));
        p.ready = ready;
        let mut children = vec![];
        let mut positions = [0].into_iter();
        let mut generators = [parked(1, 0, 4)];
        let step = p.receive_host(
            arrival(),
            control(false),
            16,
            (&[PayloadId(1)], &[]),
            |_| {
                assert!(release);
                Ok(3)
            },
            ProbedTable::new(&mut generators, &mut StageScanProbe::default()),
            &None,
            || {
                assert!(release);
                positions.next()
            },
            |_| Ok(3),
            &mut children,
        );
        assert_eq!(step.result, Ok(()));
        assert_eq!(step.drained, release);
        assert_eq!(step.ready, ready);
        assert_eq!(step.records.len(), usize::from(release));
        assert_eq!(children.len(), usize::from(release));
        if release {
            assert_eq!(children[0].kind, EventKind::PacingTimer);
        }
    }
}

#[test]
fn host_grid_errors_precede_origin_errors_and_successful_prefixes_stay_written() {
    for grid_error in [true, false] {
        let mut p = port();
        p.cursor = u64::MAX - 1;
        let second = parked(7, 1, if grid_error { u64::MAX } else { 3 });
        let mut generators = [parked(1, 0, 4), second];
        let mut positions = [0, 1].into_iter();
        let mut children = vec![];
        let step = p.receive_host(
            arrival(),
            control(false),
            16,
            (&[PayloadId(1)], &[]),
            |_| Ok(3),
            ProbedTable::new(&mut generators, &mut StageScanProbe::default()),
            &None,
            || positions.next(),
            |_| Ok(3),
            &mut children,
        );
        assert!(step.drained && step.ready);
        assert_eq!(generators[0].next_emission.departure_time_ns, 16);
        if grid_error {
            assert_eq!(
                step.result,
                Err(ExecutionError::GeneratorTimeOverflow(FlowId(7)))
            );
            assert_eq!(generators[1], second);
            assert!(step.records.is_empty() && children.is_empty());
            assert_eq!(step.cursor, u64::MAX - 1);
        } else {
            assert_eq!(
                step.result,
                Err(ExecutionError::OriginSequenceOverflow(NodeId(8)))
            );
            assert_eq!(step.records.len(), 2);
            assert_eq!(children.len(), 1);
            assert_eq!(children[0].kind, EventKind::TxReady);
            assert_eq!(step.cursor, u64::MAX);
        }
    }
}

#[test]
fn phase_zero_resume_records_only_the_rate_instants_before_it() {
    let mut generators = [parked(1, 0, 4), parked(2, 0, 4)];
    for (g, due) in generators.iter_mut().zip([11, 12]) {
        let FlowGeneratorKind::Roce(sender) = &mut g.kind else {
            unreachable!()
        };
        sender.congestion_control = crate::RoceCongestionControl::Dcqcn;
        sender.controller.config.increase_interval_ns = 1;
        sender.controller.armed = true;
        sender.controller.increase_armed = true;
        sender.controller.next_increase_ns = due;
    }
    let mut positions = [0, 1].into_iter();
    let step = port().receive_host(
        arrival(),
        control(false),
        16,
        (&[], &[]),
        |_| unreachable!(),
        ProbedTable::new(&mut generators, &mut StageScanProbe::default()),
        &None,
        || positions.next(),
        |_| Ok(3),
        &mut vec![],
    );
    use crate::{
        MechanismTransitionRecord::{Dcqcn, Roce},
        RoceTransitionRecord::Sender,
    };
    assert_eq!(step.result, Ok(()));
    let [Dcqcn(advance), Roce(Sender(a)), Roce(Sender(b))] = &step.records[..] else {
        panic!("unexpected records: {:?}", step.records);
    };
    assert_eq!(advance.flow, FlowId(1));
    assert_eq!(advance.advance.increase_fires, 1);
    assert_eq!(advance.bound_ns, 12);
    assert_eq!((a.flow, b.flow), (FlowId(1), FlowId(2)));
    assert_eq!((a.controller_due_ns, b.controller_due_ns), (12, 12));
}

#[test]
fn response_keeps_only_restartable_pause_parks_and_preserves_the_trace() {
    let header = crate::RoceAckHeader {
        acknowledgment: 1000,
        echoed_sent_time_ns: 4,
        acknowledged_bytes: 1000,
        ce_echo: true,
    };
    for (armed, stopped, finished, exhausted) in [
        (false, false, false, false),
        (true, false, false, false),
        (false, true, false, false),
        (false, false, true, false),
        (false, false, false, true),
    ] {
        for (action, kind, input) in [
            (
                Response::Ack(header),
                crate::RoceSenderKind::Ack,
                Some(1000),
            ),
            (
                Response::Nack(header),
                crate::RoceSenderKind::Nack,
                Some(1000),
            ),
            (Response::Timeout, crate::RoceSenderKind::Timeout, None),
        ] {
            let mut g = parked(4, 0, 3);
            let FlowGeneratorKind::Roce(mut sender) = g.kind else {
                unreachable!()
            };
            let before = crate::RoceSenderView::of(&g, &sender);
            g.bytes_emitted = 2000;
            sender.snd_una = if finished { 2000 } else { 1000 };
            sender.next_psn = if exhausted { 2000 } else { sender.snd_una };
            sender.pacer_armed = armed;
            if stopped {
                g.next_emission.status = GeneratorStatus::Stopped;
            }
            let (leave, row) = action.finish(arrival(), 3, Some(7), &mut g, &sender, Some(before));
            assert_eq!(
                leave,
                (armed || stopped || finished || exhausted).then_some(7)
            );
            assert_eq!(g.kind, FlowGeneratorKind::Roce(sender));
            assert_eq!(g.feedback.outstanding_bytes, 2000 - sender.snd_una);
            assert_eq!(
                g.feedback.unacknowledged_bytes,
                g.feedback.outstanding_bytes
            );
            let Some(crate::MechanismTransitionRecord::Roce(crate::RoceTransitionRecord::Sender(
                row,
            ))) = row
            else {
                panic!("missing response")
            };
            assert_eq!(row.kind, kind);
            assert_eq!(row.input_acknowledgment, input);
            assert_eq!(row.input_ce_echo, input.map(|_| true));
            assert_eq!(row.before, before);
            assert_eq!(row.after, crate::RoceSenderView::of(&g, &sender));
            assert_eq!(
                Response::Timeout.finish(arrival(), 3, None, &mut g, &sender, None),
                (None, None)
            );
        }
    }
}

#[test]
fn queue_scan_stays_inline() {
    // The host checks each nonempty waiting queue again at service time.
    assert!(include_str!("../pfc.rs").contains("#[inline(always)]\npub(super) fn scan("));
}
