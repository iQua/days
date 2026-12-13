use super::*;
use days_executor::viz::{self, Record, VizObserver};

fn observed_mode(
    image: &SimulationImage,
    cut: Option<u64>,
    config: MetalConfig,
    groups: Vec<Vec<u32>>,
    slots: usize,
    windows: bool,
) -> Vec<Record> {
    let off = run_metal(image, cut, config).unwrap();
    let (tap, mut rx) = VizObserver::with_slots(groups, slots);
    let mut tap = tap.with_host_headroom(1 << 20);
    if windows {
        tap = tap.with_windows();
    }
    let on = viz::run_metal(image, cut, config, Some(&mut tap)).unwrap();
    assert_eq!(on.result, days_executor::run_scalar(image, cut).unwrap());
    assert_eq!(off.result, on.result);
    assert_eq!(off.memory_layout, on.memory_layout);
    assert_eq!(off.round_kernel, on.round_kernel);
    assert_eq!(off.capacity_retry_trace, on.capacity_retry_trace);
    assert_eq!(off.capacity_warm_start, on.capacity_warm_start);
    assert_eq!(off.wave_boundary_syncs, on.wave_boundary_syncs);
    assert_eq!(
        off.mid_round_wave_boundary_syncs,
        on.mid_round_wave_boundary_syncs
    );
    assert_eq!(off.encoded_attempts, on.encoded_attempts);
    assert_eq!(off.continuation_relaunches, on.continuation_relaunches);
    tap.confirm(&on.result);
    let records = std::iter::from_fn(|| rx.try_recv().cloned()).collect();
    assert!(rx.is_closed());
    records
}

fn observed(
    image: &SimulationImage,
    cut: Option<u64>,
    config: MetalConfig,
    groups: Vec<Vec<u32>>,
    slots: usize,
) -> Vec<Record> {
    observed_mode(image, cut, config, groups, slots, false)
}

#[test]
fn whole_round_survives_a_wave_boundary_on_both_exchange_paths() {
    let raw = uneven_multi_lp_backlog_image();
    admission::reject_ready(&raw);
    let image = admission::after_ready(raw, 1);
    for streams_enabled in [true, false] {
        let config = MetalConfig {
            streams_enabled,
            max_transitions_per_lp_per_round: 1,
            rounds_per_command_buffer: 1,
            ..Default::default()
        };
        let records = observed(&image, None, config, vec![vec![0, 1, 2, 3, 4, 5]], 1);
        let [
            Record::Start { attempt: 0 },
            Record::Round(r),
            Record::End {
                rounds: 1, digest, ..
            },
        ] = records.as_slice()
        else {
            panic!("{records:?}")
        };
        assert_eq!(
            (r.round, r.f, r.h, r.events, r.messages),
            (0, 1, 40, 96, 47)
        );
        assert_eq!(
            r.rows,
            [viz::Sample {
                busy: 39,
                ..Default::default()
            }]
        );
        assert_eq!(*digest, r.digest);
    }
}

#[test]
fn capacity_retry_restarts_the_prefix_and_confirms_only_the_winner() {
    let image = generator_image(GeneratorTermination::Bytes(4));
    let plain = observed(&image, None, MetalConfig::default(), vec![], 64);
    let retry = observed(
        &image,
        None,
        MetalConfig {
            max_channel_events_per_stream: Some(0),
            ..Default::default()
        },
        vec![],
        64,
    );
    let [
        Record::Start { attempt: 0 },
        Record::Invalidate {
            attempt: 0,
            reason: 1,
        },
        Record::Start { attempt: 1 },
        rest @ ..,
    ] = retry.as_slice()
    else {
        panic!("{retry:?}")
    };
    assert_eq!(rest.len(), plain.len() - 1);
    for (a, b) in rest.iter().zip(&plain[1..]) {
        match (a, b) {
            (Record::Round(a), Record::Round(b)) => {
                assert_eq!(a.attempt, 1);
                assert_eq!((a.round, a.digest, &a.rows), (b.round, b.digest, &b.rows));
            }
            (
                Record::End {
                    attempt: 1,
                    digest: a,
                    ..
                },
                Record::End { digest: b, .. },
            ) => assert_eq!(a, b),
            _ => panic!("unexpected record {a:?}"),
        }
    }
}

#[test]
fn a_held_reader_gets_a_terminal_snapshot_and_a_zero_cut_has_no_phantom_rows() {
    let image = admission::after_ready(rich_mid_state_image(), 6);
    let all = observed(&image, None, MetalConfig::default(), vec![], 128);
    let slow = observed(&image, None, MetalConfig::default(), vec![], 1);
    let [
        Record::Start { .. },
        Record::Round(first),
        Record::Gap {
            first: 1, snapshot, ..
        },
        Record::End { rounds, digest, .. },
    ] = slow.as_slice()
    else {
        panic!("{slow:?}")
    };
    assert_eq!(first.round, 0);
    assert_eq!((snapshot.resume, snapshot.digest), (*rounds, *digest));
    assert!(matches!(all.last(),Some(Record::End{digest:d,..}) if digest==d));
    let empty = observed(&image, Some(0), MetalConfig::default(), vec![], 1);
    assert!(matches!(
        empty.as_slice(),
        [Record::Start { .. }, Record::End { rounds: 0, .. }]
    ));
}

#[test]
fn refusal_and_fault_never_confirm() {
    let image = generator_image(GeneratorTermination::Bytes(4));
    let (mut tap, mut rx) = VizObserver::channel(vec![], 4);
    let result = viz::run_metal(&image, None, MetalConfig::default(), Some(&mut tap)).unwrap();
    tap.confirm(&result.result);
    assert!(rx.try_recv().is_none() && rx.is_closed());
    let config = MetalConfig {
        max_rounds: Some(1),
        ..Default::default()
    };
    let (tap, mut rx) = VizObserver::channel(vec![], 4);
    let mut tap = tap.with_host_headroom(1 << 20);
    let error = viz::run_metal(&image, None, config, Some(&mut tap)).unwrap_err();
    assert_eq!(error, run_metal(&image, None, config).unwrap_err());
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    assert!(matches!(rx.try_recv(), Some(Record::Round(_))));
    assert!(matches!(
        rx.try_recv(),
        Some(Record::Invalidate {
            attempt: 0,
            reason: 2
        })
    ));
    assert!(rx.try_recv().is_none() && rx.is_closed());
}

#[cfg(feature = "planner-test-hooks")]
#[test]
fn admission_respects_the_ordinary_plan_and_the_last_byte() {
    let image = generator_image(GeneratorTermination::Bytes(4));
    let plan = days_executor::size_metal_plan_for_testing(
        &image,
        None,
        MetalConfig::default(),
        ObservationMode::Summary,
    )
    .unwrap()
    .total_device_bytes;
    let accepts = |extra| {
        let records = observed(
            &image,
            None,
            MetalConfig {
                max_device_bytes: Some(plan + extra),
                ..Default::default()
            },
            vec![],
            64,
        );
        matches!(records.last(), Some(Record::End { .. }))
    };
    assert!(!accepts(0));
    let mut low = 0;
    let mut high = 16384;
    assert!(accepts(high));
    while high - low > 1 {
        let mid = (high + low) / 2;
        if accepts(mid) {
            high = mid;
        } else {
            low = mid;
        }
    }
    // 64 slots of two 32-byte samples and the round envelope must fit before Start.
    assert!(high >= 64 * (64 + 40));
    assert!(!accepts(high - 1));
    assert!(accepts(high));

    // The initial zero-cap stream fits exactly. Growing the stream leaves
    // enough space for the ordinary winner alone. Never start a second feed.
    let mut config = MetalConfig {
        max_channel_events_per_stream: Some(0),
        ..Default::default()
    };
    let first =
        days_executor::size_metal_plan_for_testing(&image, None, config, ObservationMode::Summary)
            .unwrap();
    config.max_device_bytes = Some(first.total_device_bytes + high);
    let records = observed(&image, None, config, vec![], 64);
    assert!(
        matches!(
            records.as_slice(),
            [
                Record::Start { attempt: 0 },
                Record::Invalidate {
                    attempt: 0,
                    reason: 1
                }
            ]
        ),
        "{records:?}"
    );
}

#[test]
fn windows_survive_continuation_retries_held_reader_zero_cut_and_fault() {
    let image = admission::after_ready(uneven_multi_lp_backlog_image(), 1);
    let expected = days_executor::run_scalar(&image, None).unwrap();
    for streams_enabled in [true, false] {
        let config = MetalConfig {
            streams_enabled,
            max_transitions_per_lp_per_round: 1,
            rounds_per_command_buffer: 1,
            ..Default::default()
        };
        let records = observed_mode(&image, None, config, vec![vec![0, 1, 2, 3, 4, 5]], 1, true);
        let [
            Record::Start { attempt: 0 },
            Record::Window(w),
            Record::End {
                rounds: 1,
                events_total: 96,
                messages_total: 47,
                digest,
                ..
            },
        ] = records.as_slice()
        else {
            panic!("{records:?}")
        };
        assert_eq!(
            (w.first, w.next, w.f, w.h, w.events, w.messages),
            (0, 1, 1, 40, 96, 47)
        );
        assert_eq!(w.rows[0].completed_bytes, expected.summary.departed_bytes);
        assert_eq!(*digest, w.digest);
    }

    // Capacity retry restarts attempt 1 cleanly and confirms only the winner.
    let gen = generator_image(GeneratorTermination::Bytes(4));
    let plain = observed_mode(&gen, None, MetalConfig::default(), vec![], 64, true);
    let retry = observed_mode(
        &gen,
        None,
        MetalConfig {
            max_channel_events_per_stream: Some(0),
            ..Default::default()
        },
        vec![],
        64,
        true,
    );
    let [
        Record::Start { attempt: 0 },
        Record::Invalidate {
            attempt: 0,
            reason: 1,
        },
        Record::Start { attempt: 1 },
        rest @ ..,
    ] = retry.as_slice()
    else {
        panic!("{retry:?}")
    };
    let sum = |slice: &[Record]| -> u128 {
        slice
            .iter()
            .filter_map(|r| match r {
                Record::Window(w) => Some(w.rows.iter().map(|s| s.completed_bytes).sum::<u128>()),
                _ => None,
            })
            .sum()
    };
    assert_eq!(sum(rest), sum(&plain));
    assert!(matches!(rest.last(), Some(Record::End { attempt: 1, .. })));

    // Held reader with 1 slot still delivers reserved Finish and exact bytes;
    // zero cut emits no phantom window.
    let rich = admission::after_ready(rich_mid_state_image(), 6);
    let rich_scalar = days_executor::run_scalar(&rich, None).unwrap();
    let slow = observed_mode(&rich, None, MetalConfig::default(), vec![], 1, true);
    assert_eq!(sum(&slow), rich_scalar.summary.departed_bytes);
    assert!(matches!(slow.last(), Some(Record::End { .. })));
    let empty = observed_mode(&rich, Some(0), MetalConfig::default(), vec![], 1, true);
    assert!(matches!(
        empty.as_slice(),
        [Record::Start { .. }, Record::End { rounds: 0, .. }]
    ));

    // Zero grant refuses cleanly; max_rounds fault invalidates with reason 2 without END.
    let (tap, mut rx) = VizObserver::channel(vec![], 4);
    let mut tap = tap.with_windows();
    let res = viz::run_metal(&gen, None, MetalConfig::default(), Some(&mut tap)).unwrap();
    tap.confirm(&res.result);
    assert!(rx.try_recv().is_none() && rx.is_closed());

    let fault_cfg = MetalConfig {
        max_rounds: Some(1),
        ..Default::default()
    };
    let (tap, mut rx) = VizObserver::channel(vec![], 4);
    let mut tap = tap.with_host_headroom(1 << 20).with_windows();
    assert!(viz::run_metal(&gen, None, fault_cfg, Some(&mut tap)).is_err());
    assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
    assert!(matches!(rx.try_recv(), Some(Record::Window(_))));
    assert!(matches!(
        rx.try_recv(),
        Some(Record::Invalidate {
            attempt: 0,
            reason: 2
        })
    ));
    assert!(rx.try_recv().is_none() && rx.is_closed());
}
