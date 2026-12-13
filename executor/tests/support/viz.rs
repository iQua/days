use super::*;
use days_executor::partition::{PartitionPolicy, PartitionedConfig};
use days_executor::viz::{self, Record, VizObserver};

fn final_tick() -> SimulationImage {
    // Under P21's service-and-timer horizon rule, a 1 ns link send caps stop_time_ns at u64::MAX - 1.
    let mut refused = image(u64::MAX, u64::MAX - 1, 1);
    add_sink_owned_egress(&mut refused);
    assert!(
        validate(&refused, Backend::Scalar)
            .unwrap_err()
            .to_string()
            .contains("service and timer horizon")
    );
    let mut model = image(u64::MAX - 1, u64::MAX - 2, 1);
    add_sink_owned_egress(&mut model);
    validate(&model, Backend::Scalar).unwrap();
    validate(&model, Backend::Cpu { workers: 2 }).unwrap();
    model
}

fn last_tick_arrival() -> SimulationImage {
    // A packet whose only placement is its destination arrival has zero remaining service bound,
    // so stop_time_ns = u64::MAX remains admissible under P21 and still exercises h = 2^64.
    let mut model = in_flight_image(0);
    model.stop_time_ns = u64::MAX;
    model.host_states[0].in_service = None;
    model.host_states[0].departed_packets = 1;
    model
        .initial_events
        .retain(|event| event.kind == EventKind::RemoteArrival);
    model.initial_events[0].key.time_ns = u64::MAX;
    validate(&model, Backend::Scalar).unwrap();
    validate(&model, Backend::Cpu { workers: 2 }).unwrap();
    model
}

#[test]
fn observed_cpu_modes_include_the_last_tick_and_keep_totals() {
    let model = final_tick();
    let oracle = days_executor::run_scalar(&model, None).unwrap();
    let arrival = last_tick_arrival();
    let arrival_oracle = days_executor::run_scalar(&arrival, None).unwrap();
    for (granularity, straggler_threshold_events) in [
        (ChunkGranularity::Static, None),
        (ChunkGranularity::Static, Some(0)),
        (ChunkGranularity::Fixed(1), None),
    ] {
        let config = CpuConfig {
            workers: 2,
            granularity,
            straggler_threshold_events,
            ..Default::default()
        };
        let (tap, mut rx) = VizObserver::channel(vec![], 4);
        let mut tap = tap.with_host_headroom(1 << 20);
        let run = viz::run_cpu(&model, None, config, Some(&mut tap)).unwrap();
        assert_eq!(run.result, oracle);
        assert_eq!(run.totals.rounds, 2);
        tap.confirm(&run.result);
        assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
        let Some(Record::Round(first)) = rx.try_recv() else {
            panic!("missing first round")
        };
        assert_eq!(
            (first.f, first.h, first.events, first.messages),
            (u64::MAX - 2, u128::from(u64::MAX - 1), 2, 1)
        );
        assert_eq!((first.rows[0].busy, first.rows[0].wait), (1, 0));
        assert!(first.last_drain <= first.completed);
        let Some(Record::Round(last)) = rx.try_recv() else {
            panic!("missing final round")
        };
        assert_eq!(
            (last.f, last.h, last.events, last.messages),
            (u64::MAX - 1, u128::from(u64::MAX), 2, 0)
        );
        assert!(last.rows.iter().all(|row| *row == viz::Sample::default()));
        let expected = last.digest;
        assert!(
            matches!(rx.try_recv(),Some(Record::End{rounds:2,digest,..}) if *digest == expected)
        );
        assert!(rx.try_recv().is_none());

        let (tap, mut rx) = VizObserver::channel(vec![], 4);
        let mut tap = tap.with_host_headroom(1 << 20);
        let run = viz::run_cpu(&arrival, None, config, Some(&mut tap)).unwrap();
        assert_eq!(run.result, arrival_oracle);
        assert_eq!(run.totals.rounds, 1);
        tap.confirm(&run.result);
        assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
        let Some(Record::Round(last)) = rx.try_recv() else {
            panic!("missing u64::MAX arrival round")
        };
        assert_eq!(
            (last.f, last.h, last.events, last.messages),
            (u64::MAX, 1 << 64, 1, 0)
        );
        let expected = last.digest;
        assert!(
            matches!(rx.try_recv(), Some(Record::End { rounds: 1, digest, .. }) if *digest == expected)
        );
        assert!(rx.try_recv().is_none());
    }
}

#[test]
fn partition_roots_and_real_maximum_send_survive_the_boundary() {
    let model = final_tick();
    let config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, CpuConfig::default());
    for cut in [Some(u64::MAX - 1), None] {
        let (tap, mut rx) = VizObserver::channel(vec![vec![0, 1]], 4);
        let mut tap = tap.with_host_headroom(1 << 20);
        let run = viz::run_partitioned(&model, cut, &config, Some(&mut tap)).unwrap();
        tap.confirm_partitioned(&model, &run.result);
        assert!(run.rounds.is_empty());
        assert_eq!(
            run.result.into_run_result(&model).unwrap(),
            days_executor::run_scalar(&model, cut).unwrap()
        );
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        let Some(Record::Round(first)) = rx.try_recv() else {
            panic!("missing first round")
        };
        assert_eq!(first.rows.len(), 1);
        let source = first
            .partitions
            .iter()
            .position(|rank| rank.sent == Some(u64::MAX - 1))
            .unwrap();
        assert_eq!(first.partitions[source].local, Some(u64::MAX - 2));
        assert_eq!(first.partitions[1 - source].local, None);
        if cut.is_none() {
            let Some(Record::Round(last)) = rx.try_recv() else {
                panic!("missing last round")
            };
            assert_eq!(last.partitions[1 - source].local, Some(u64::MAX - 1));
            assert_eq!(last.h, u128::from(u64::MAX));
        }
        assert!(matches!(rx.try_recv(), Some(Record::End { .. })));
    }
    let arrival = last_tick_arrival();
    let (tap, mut rx) = VizObserver::channel(vec![vec![0, 1]], 4);
    let mut tap = tap.with_host_headroom(1 << 20);
    let run = viz::run_partitioned(&arrival, None, &config, Some(&mut tap)).unwrap();
    tap.confirm_partitioned(&arrival, &run.result);
    assert_eq!(
        run.result.into_run_result(&arrival).unwrap(),
        days_executor::run_scalar(&arrival, None).unwrap()
    );
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    let Some(Record::Round(last)) = rx.try_recv() else {
        panic!("missing u64::MAX partitioned arrival round")
    };
    assert_eq!((last.f, last.h), (u64::MAX, 1 << 64));
    assert!(matches!(rx.try_recv(), Some(Record::End { rounds: 1, .. })));
}

#[test]
fn discard_invalidates_a_visible_prefix_without_confirmation() {
    for kind in [CpuFaultKind::Failure, CpuFaultKind::Panic] {
        for windows in [false, true] {
            let (tap, mut rx) = VizObserver::channel(vec![], 4);
            let mut tap = tap.with_host_headroom(1 << 20);
            if windows {
                tap = tap.with_windows();
            }
            let config = CpuConfig {
                fault_injection: Some(CpuFaultInjection {
                    worker: 0,
                    round: 1,
                    after_events: 0,
                    kind,
                }),
                ..Default::default()
            };
            let model = final_tick();
            let control = viz::run_cpu(&model, None, config, None).unwrap_err();
            assert_eq!(
                viz::run_cpu(&model, None, config, Some(&mut tap)).unwrap_err(),
                control
            );
            assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
            assert!(matches!(
                (windows, rx.try_recv()),
                (false, Some(Record::Round(_))) | (true, Some(Record::Window(_)))
            ));
            assert!(matches!(
                rx.try_recv(),
                Some(Record::Invalidate { reason: 2, .. })
            ));
            assert!(rx.try_recv().is_none());
        }
    }
}

#[test]
fn discard_is_visible_before_the_reader_drains_the_backlog() {
    let mut model = direct_packets(1, 201);
    add_sink_owned_egress(&mut model);
    let config = CpuConfig {
        fault_injection: Some(CpuFaultInjection {
            worker: 0,
            round: 200,
            after_events: 0,
            kind: CpuFaultKind::Failure,
        }),
        ..Default::default()
    };
    let (tap, mut rx) = VizObserver::channel(vec![], 4);
    let mut tap = tap.with_host_headroom(1 << 20);
    assert_eq!(rx.discarded(), None);
    let control = viz::run_cpu(&model, None, config, None).unwrap_err();
    assert_eq!(
        viz::run_cpu(&model, None, config, Some(&mut tap)).unwrap_err(),
        control
    );
    drop(tap);
    // A writer can retract immediately without consuming any queued updates.
    assert_eq!(rx.discarded(), Some((0, 2)));
    assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
    for round in 0..200 {
        assert!(matches!(rx.try_recv(), Some(Record::Round(r)) if r.round == round));
    }
    assert!(matches!(
        rx.try_recv(),
        Some(Record::Invalidate {
            attempt: 0,
            reason: 2
        })
    ));
    assert!(rx.try_recv().is_none() && rx.is_closed());
    assert_eq!(rx.discarded(), Some((0, 2)));
}

#[test]
fn zero_round_cut_refusal_and_disconnect_do_not_change_the_result() {
    let model = final_tick();
    let config = CpuConfig::default();
    let (tap, mut rx) = VizObserver::with_slots(vec![], 1);
    let mut tap = tap.with_host_headroom(1 << 20);
    let empty = viz::run_cpu(&model, Some(0), config, Some(&mut tap)).unwrap();
    assert_eq!(
        empty.result,
        days_executor::run_scalar(&model, Some(0)).unwrap()
    );
    tap.confirm(&empty.result);
    assert_eq!(rx.discarded(), None);
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    assert!(matches!(rx.try_recv(), Some(Record::End { rounds: 0, .. })));

    let (tap, rx) = VizObserver::with_slots(vec![], 1);
    let mut tap = tap.with_host_headroom(1 << 20);
    drop(rx);
    let run = viz::run_cpu(&model, None, config, Some(&mut tap)).unwrap();
    assert_eq!(run.result, days_executor::run_scalar(&model, None).unwrap());

    let mut malformed = model;
    malformed.nodes[0].id = NodeId(u64::MAX);
    let (tap, mut rx) = VizObserver::with_slots(vec![], 1);
    let mut tap = tap.with_host_headroom(1 << 20);
    let expected = days_executor::run_cpu(&malformed, None, config).unwrap_err();
    assert_eq!(
        viz::run_cpu(&malformed, None, config, Some(&mut tap)).unwrap_err(),
        expected
    );
    assert!(rx.try_recv().is_none() && rx.is_closed());
}

#[test]
fn a_stalled_reader_gets_the_full_prefix_before_end() {
    let mut model = direct_packets(1, 100);
    add_sink_owned_egress(&mut model);
    let oracle = days_executor::run_scalar(&model, None).unwrap();
    let mut digests = Vec::new();
    for slots in [256, 1] {
        let (tap, mut rx) = VizObserver::with_slots(vec![], slots);
        let mut tap = tap.with_host_headroom(1 << 20);
        let run = viz::run_cpu(&model, None, CpuConfig::default(), Some(&mut tap)).unwrap();
        assert_eq!(run.result, oracle);
        tap.confirm(&run.result);
        let mut visible = 0;
        let mut lost = 0;
        while let Some(record) = rx.try_recv() {
            match record {
                Record::Start { .. } => (),
                Record::Round(row) => {
                    assert_eq!(row.round, visible);
                    visible += 1;
                }
                Record::Gap {
                    first, snapshot, ..
                } => {
                    assert_eq!(*first, visible);
                    lost = snapshot.resume - first;
                    assert_eq!(snapshot.digest, digests[0]);
                    assert_eq!(snapshot.rows[0].busy_total, 100);
                }
                Record::End { rounds, digest, .. } => {
                    assert_eq!(*rounds, visible + lost);
                    digests.push(*digest);
                }
                Record::Invalidate { .. } | Record::Window(_) => {
                    panic!("unexpected control or window")
                }
            }
        }
        assert_eq!(visible, run.totals.rounds.min(slots as u64));
        assert!(rx.is_closed());
    }
    assert_eq!(digests.len(), 2);
    assert_eq!(digests[0], digests[1]);
}

#[test]
fn an_idle_sender_carries_checkpoint_service_across_a_frontier_gap() {
    let mut model = in_flight_image(0);
    model.stop_time_ns = 10;
    model.initial_packets[0].size_bytes = 10;
    for event in &mut model.initial_events {
        event.key.time_ns = 10;
    }

    // Work on the reverse link opens [4,5) and [5,6). The first
    // transmitter is silent and the next frontier then jumps to 10.
    let mut reverse = model.flows[0].clone();
    reverse.id = FlowId(1);
    reverse.route = vec![LinkId(1)];
    reverse.source = SINK;
    reverse.target = SOURCE;
    model.flows.push(reverse);
    model.channels.push(RemoteChannel {
        source: SINK,
        target: SOURCE,
        link: LinkId(1),
        event_kind: EventKind::RemoteArrival,
        min_delay_ns: 1,
    });
    let payload = PayloadId::from_node_sequence(SINK, 2, 0).unwrap();
    model.initial_packets.push(PacketDescriptor {
        id: payload,
        flow: FlowId(1),
        size_bytes: 1,
        ecn_marked: false,
        kind: PacketKind::Data,
    });
    model.initial_events.insert(
        0,
        Event {
            key: EventKey {
                time_ns: 4,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: SINK,
                origin_seq: 0,
            },
            target: SINK,
            kind: EventKind::PacketArrival,
            payload,
        },
    );
    model.host_states[1].next_origin_seq = 1;
    let scalar = days_executor::run_scalar(&model, None).unwrap();
    let (tap, mut rx) = VizObserver::channel(vec![], 1);
    let mut tap = tap.with_host_headroom(1 << 20);
    let run = viz::run_cpu(&model, None, CpuConfig::default(), Some(&mut tap)).unwrap();
    assert_eq!(run.result, scalar);
    tap.confirm(&run.result);
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    for (f, busy) in [(4, [1, 1]), (5, [1, 0]), (10, [0, 0])] {
        let Some(Record::Round(r)) = rx.try_recv() else {
            panic!("missing round at {f}")
        };
        assert_eq!(r.f, f);
        assert_eq!([r.rows[0].busy, r.rows[1].busy], busy);
    }
    assert!(matches!(rx.try_recv(), Some(Record::End { rounds: 3, .. })));
}

// Refuse a late page allocation without affecting other tests or worker threads.
mod allocation_failure {
    use super::*;
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    #[derive(Clone, Copy, Default)]
    struct Watch {
        armed: bool,
        consecutive: usize,
        refused: bool,
        live_at_next_alloc: Option<usize>,
        pages: [usize; 31],
    }

    thread_local! { static WATCH: Cell<Watch> = Cell::default(); }
    #[global_allocator]
    static ALLOCATOR: RefusePage = RefusePage;
    struct RefusePage;

    unsafe impl GlobalAlloc for RefusePage {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let mut watch = WATCH.get();
            // Check release before even the first allocation of the fallback.
            if watch.refused && watch.live_at_next_alloc.is_none() {
                watch.live_at_next_alloc = Some(watch.pages.iter().filter(|p| **p != 0).count());
                WATCH.set(watch);
            }
            if !watch.armed || watch.refused {
                // SAFETY: Forward the unchanged global allocator request.
                return unsafe { System.alloc(layout) };
            }
            if layout.size() == 64 && watch.consecutive == watch.pages.len() {
                watch.refused = true;
                WATCH.set(watch);
                return std::ptr::null_mut();
            }
            // SAFETY: Forward the unchanged global allocator request.
            let ptr = unsafe { System.alloc(layout) };
            if layout.size() == 64 {
                watch.pages[watch.consecutive] = ptr as usize;
                watch.consecutive += 1;
            } else {
                watch.consecutive = 0;
            }
            WATCH.set(watch);
            ptr
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            let mut watch = WATCH.get();
            if watch.armed && layout.size() == 64 {
                for page in &mut watch.pages {
                    if *page == ptr as usize {
                        *page = 0;
                    }
                }
                WATCH.set(watch);
            }
            // SAFETY: All non-null allocations came directly from System.
            unsafe { System.dealloc(ptr, layout) }
        }
    }

    #[test]
    fn failed_setup_releases_private_pages_while_receiver_is_alive() {
        let mut model = direct_packets(1, 100);
        add_sink_owned_egress(&mut model);
        let reference = days_executor::run_scalar(&model, None).unwrap();
        let (tap, mut rx) = VizObserver::with_slots(vec![], 64);
        let mut tap = tap.with_host_headroom(1 << 20);
        WATCH.set(Watch {
            armed: true,
            ..Default::default()
        });
        let cpu = viz::run_cpu(
            &model,
            None,
            CpuConfig {
                workers: 1,
                ..Default::default()
            },
            Some(&mut tap),
        )
        .unwrap();
        let watch = WATCH.take();
        assert!(watch.refused);
        assert_eq!(watch.live_at_next_alloc, Some(0));
        assert_eq!(cpu.result, reference);
        assert_eq!(cpu.totals.rounds, 101);
        assert!(rx.try_recv().is_none() && rx.is_closed());
        assert_eq!(watch.pages.iter().filter(|p| **p != 0).count(), 0);
    }
}

#[test]
fn oversized_or_unfunded_feed_closes_and_preserves_the_ordinary_run() {
    let mut model = direct_packets(1, 100);
    add_sink_owned_egress(&mut model);
    let reference = days_executor::run_scalar(&model, None).unwrap();
    for (slots, headroom) in [(64, 0), (u32::MAX as usize, 1024 * 1024)] {
        let (tap, mut rx) = VizObserver::with_slots(vec![], slots);
        let mut tap = tap.with_host_headroom(headroom);
        let run = viz::run_cpu(&model, None, CpuConfig::default(), Some(&mut tap)).unwrap();
        assert_eq!(run.result, reference);
        assert!(rx.try_recv().is_none() && rx.is_closed());
        assert_eq!(rx.discarded(), None);
    }
}

#[test]
fn feed_requires_room_beyond_the_ordinary_cpu_peak() {
    // Measured one-worker peaks for the two review fixtures. Treat these as
    // caller reservations, never as an estimator inside the executor.
    for (packets, slots, total, ordinary) in [
        (100, 64, 65_536usize, 45_840),
        (512, 256, 245_760usize, 206_816),
    ] {
        let mut model = direct_packets(1, packets);
        add_sink_owned_egress(&mut model);
        let scalar = days_executor::run_scalar(&model, None).unwrap();
        let residual = total.checked_sub(ordinary).unwrap();
        // The full amount fits the feed if reserved for it alone. Once the
        // ordinary run shares that budget, or the remainder is unknown, refuse.
        for (budget, admitted) in [(Some(total), true), (Some(residual), false), (None, false)] {
            let (tap, mut rx) = VizObserver::with_slots(vec![], slots);
            let mut tap = match budget {
                Some(bytes) => tap.with_host_headroom(bytes),
                None => tap,
            };
            let run = viz::run_cpu(&model, None, CpuConfig::default(), Some(&mut tap)).unwrap();
            assert_eq!(run.result, scalar);
            tap.confirm(&run.result);
            if admitted {
                assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
            } else {
                assert!(
                    rx.try_recv().is_none() && rx.is_closed(),
                    "feed started with {packets} packets and residual {budget:?}"
                );
            }
        }
    }
}

#[test]
fn unknown_headroom_closes_a_partitioned_feed_before_start() {
    let model = final_tick();
    let scalar = days_executor::run_scalar(&model, None).unwrap();
    for ranks in [1, 2] {
        let config = PartitionedConfig::cpu(ranks, PartitionPolicy::Lpt, CpuConfig::default());
        let (mut tap, mut rx) = VizObserver::channel(vec![], 1);
        let run = viz::run_partitioned(&model, None, &config, Some(&mut tap)).unwrap();
        tap.confirm_partitioned(&model, &run.result);
        assert_eq!(run.result.into_run_result(&model).unwrap(), scalar);
        assert!(rx.try_recv().is_none() && rx.is_closed(), "ranks={ranks}");
    }
}

#[test]
fn windows_do_not_publish_one_page_per_round() {
    let mut model = direct_packets(1, 201);
    add_sink_owned_egress(&mut model);
    let oracle = days_executor::run_scalar(&model, None).unwrap();
    for (granularity, straggler_threshold_events) in [
        (ChunkGranularity::Static, None),
        (ChunkGranularity::Static, Some(0)),
        (ChunkGranularity::Fixed(1), None),
    ] {
        let config = CpuConfig {
            workers: 2,
            granularity,
            straggler_threshold_events,
            ..Default::default()
        };
        let (tap, mut rx) = VizObserver::with_slots(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20).with_windows();
        let run = viz::run_cpu(&model, None, config, Some(&mut tap)).unwrap();
        assert_eq!(run.result, oracle);
        tap.confirm(&run.result);
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        let Some(Record::Window(a)) = rx.try_recv() else {
            panic!("missing first sample")
        };
        assert_eq!((a.first, a.next), (0, 1));
        let bytes = a.rows[0].completed_bytes;
        let Some(Record::Window(b)) = rx.try_recv() else {
            panic!("missing Finish")
        };
        assert_eq!((b.first, b.next), (1, run.totals.rounds));
        assert_eq!(
            bytes + b.rows[0].completed_bytes,
            oracle.summary.departed_bytes
        );
        let expected = b.digest;
        assert!(
            matches!(rx.try_recv(),Some(Record::End{rounds,digest,..}) if *digest == expected && *rounds == run.totals.rounds)
        );
        assert!(rx.try_recv().is_none() && rx.is_closed());
    }
}
