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

#[test]
fn queue_scan_stays_inline() {
    // The host checks each nonempty waiting queue again at service time.
    assert!(include_str!("../pfc.rs").contains("#[inline(always)]\npub(super) fn scan("));
}
