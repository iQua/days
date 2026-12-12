use super::*;
use days_executor::partition::{PartitionPolicy, PartitionedConfig};
use days_executor::viz::{self, Record, VizObserver};

fn final_tick() -> SimulationImage {
    let mut model = image(u64::MAX, u64::MAX - 1, 1);
    add_sink_owned_egress(&mut model);
    validate(&model, Backend::Scalar).unwrap();
    validate(&model, Backend::Cpu { workers: 2 }).unwrap();
    model
}

#[test]
fn observed_cpu_modes_include_the_last_tick_and_keep_totals() {
    let model = final_tick();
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
        let (mut tap, mut rx) = VizObserver::channel(vec![], 4);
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
            (u64::MAX - 1, u128::from(u64::MAX), 2, 1)
        );
        assert_eq!((first.rows[0].busy, first.rows[0].wait), (1, 0));
        assert!(first.last_drain <= first.completed);
        let Some(Record::Round(last)) = rx.try_recv() else {
            panic!("missing final round")
        };
        assert_eq!(
            (last.f, last.h, last.events, last.messages),
            (u64::MAX, 1 << 64, 2, 0)
        );
        assert!(last.rows.iter().all(|row| *row == viz::Sample::default()));
        let expected = last.digest;
        assert!(
            matches!(rx.try_recv(),Some(Record::End{rounds:2,digest,..}) if *digest == expected)
        );
        assert!(rx.try_recv().is_none());
    }
}

#[test]
fn partition_roots_and_real_maximum_send_survive_the_boundary() {
    let model = final_tick();
    let config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, CpuConfig::default());
    for cut in [Some(u64::MAX), None] {
        let (mut tap, mut rx) = VizObserver::channel(vec![vec![0, 1]], 4);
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
            .position(|rank| rank.sent == Some(u64::MAX))
            .unwrap();
        assert_eq!(first.partitions[source].local, Some(u64::MAX - 1));
        assert_eq!(first.partitions[1 - source].local, None);
        if cut.is_none() {
            let Some(Record::Round(last)) = rx.try_recv() else {
                panic!("missing last round")
            };
            assert_eq!(last.partitions[1 - source].local, Some(u64::MAX));
            assert_eq!(last.h, 1 << 64);
        }
        assert!(matches!(rx.try_recv(), Some(Record::End { .. })));
    }
}

#[test]
fn discard_invalidates_a_visible_prefix_without_confirmation() {
    for kind in [CpuFaultKind::Failure, CpuFaultKind::Panic] {
        let (mut tap, mut rx) = VizObserver::channel(vec![], 4);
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
        assert!(matches!(rx.try_recv(), Some(Record::Round(_))));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Invalidate { reason: 2, .. })
        ));
        assert!(rx.try_recv().is_none());
    }
}

#[test]
fn zero_round_cut_refusal_and_disconnect_do_not_change_the_result() {
    let model = final_tick();
    let config = CpuConfig::default();
    let (mut tap, mut rx) = VizObserver::with_slots(vec![], 1);
    let empty = viz::run_cpu(&model, Some(0), config, Some(&mut tap)).unwrap();
    assert_eq!(
        empty.result,
        days_executor::run_scalar(&model, Some(0)).unwrap()
    );
    tap.confirm(&empty.result);
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    assert!(matches!(rx.try_recv(), Some(Record::End { rounds: 0, .. })));

    let (mut tap, rx) = VizObserver::with_slots(vec![], 1);
    drop(rx);
    let run = viz::run_cpu(&model, None, config, Some(&mut tap)).unwrap();
    assert_eq!(run.result, days_executor::run_scalar(&model, None).unwrap());

    let mut malformed = model;
    malformed.nodes[0].id = NodeId(u64::MAX);
    let (mut tap, mut rx) = VizObserver::with_slots(vec![], 1);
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
        let (mut tap, mut rx) = VizObserver::with_slots(vec![], slots);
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
                Record::Invalidate { .. } => panic!("unexpected discard"),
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
    let (mut tap, mut rx) = VizObserver::channel(vec![], 1);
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
