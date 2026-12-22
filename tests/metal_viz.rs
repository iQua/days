#![cfg(all(feature = "viz", feature = "metal", target_vendor = "apple"))]

use days_executor::viz::{self, Record, Sample, VizObserver};
use days_executor::{
    CpuConfig, MetalConfig, MetalError, MetalExecutor, MetalRun, SimulationImage, run_metal,
    run_scalar,
};

#[test]
fn pulse_matches_the_scalar_full_witnesses_on_both_exchange_paths() {
    let image = days::scenario::compile_config("viz/recorder/pulse.toml").unwrap();
    let cut = Some(2500);
    let expected = run_scalar(&image, cut).unwrap();
    for streams_enabled in [true, false] {
        let config = MetalConfig {
            streams_enabled,
            max_transitions_per_lp_per_round: 1,
            ..Default::default()
        };
        let off = run_metal(&image, cut, config).unwrap();
        let (tap, mut rx) = VizObserver::channel(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20);
        let on = viz::run_metal(&image, cut, config, Some(&mut tap)).unwrap();
        assert_eq!(on.result, expected);
        assert_eq!(on.result, off.result);
        assert_eq!(on.encoded_attempts, off.encoded_attempts);
        assert_eq!(on.wave_boundary_syncs, off.wave_boundary_syncs);
        tap.confirm(&on.result);
        assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
        // Link 3 marks both packets and controls link 0. Link 4's mark
        // counts again even though its packet has already reached CE.
        for (f, events, messages, a, b, c) in [
            (0, 3, 1, 114, 0, 0),
            (1000, 4, 4, 114, 64, 0),
            (1164, 2, 0, 114, 114, 0),
            (2000, 6, 6, 0, 114, 14),
            (2164, 4, 0, 0, 114, 114),
        ] {
            let Some(Record::Round(row)) = rx.try_recv() else {
                panic!("missing pulse round at {f}");
            };
            assert_eq!((row.f, row.h), (f, u128::from(f) + 114));
            assert_eq!((row.events, row.messages), (events, messages));
            let mark = u32::from(f == 1000 || f == 2000);
            let second = u32::from(f == 2000);
            let mut rows = [Sample::default(); 6];
            rows[0].busy = a;
            rows[0].wait = if f == 0 { 1000 } else { 0 };
            rows[0].xoff = mark;
            rows[0].xon = mark;
            rows[3].busy = b;
            rows[3].marks = mark;
            rows[3].xoff = second;
            rows[3].xon = second;
            rows[4].busy = c;
            rows[4].marks = second;
            assert_eq!(row.rows, rows);
        }
        assert!(matches!(
            rx.try_recv(),
            Some(Record::End {
                rounds: 5,
                digest: 0x623272bdb5dd355f,
                ..
            })
        ));
        assert!(rx.try_recv().is_none() && rx.is_closed());
    }
}

#[test]
fn pulse_windows_match_exact_bytes_and_scalar_summary_on_both_exchange_paths() {
    let image = days::scenario::compile_config("viz/recorder/pulse.toml").unwrap();
    let cut = Some(2500);
    let expected = run_scalar(&image, cut).unwrap();
    for streams_enabled in [true, false] {
        let config = MetalConfig {
            streams_enabled,
            max_transitions_per_lp_per_round: 1,
            rounds_per_command_buffer: 1,
            ..Default::default()
        };
        let off = run_metal(&image, cut, config).unwrap();
        let (tap, mut rx) = VizObserver::channel(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20).with_windows();
        let on = viz::run_metal(&image, cut, config, Some(&mut tap)).unwrap();
        assert_eq!(on.result, expected);
        assert_eq!(on.result, off.result);
        assert_eq!(on.encoded_attempts, off.encoded_attempts);
        assert_eq!(on.wave_boundary_syncs, off.wave_boundary_syncs);
        tap.confirm(&on.result);
        assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
        let mut completed = [0u128; 6];
        let mut next = 0u64;
        let mut events = 0u128;
        let mut messages = 0u128;
        let mut last_digest = 0u64;
        loop {
            match rx.try_recv().expect("missing terminal record") {
                Record::Window(w) => {
                    assert_eq!(w.first, next);
                    assert!(w.first < w.next);
                    next = w.next;
                    events += w.events;
                    messages += w.messages;
                    last_digest = w.digest;
                    for (sum, row) in completed.iter_mut().zip(&w.rows) {
                        *sum += row.completed_bytes;
                    }
                }
                Record::End {
                    rounds,
                    events_total,
                    messages_total,
                    digest,
                    ..
                } => {
                    assert_eq!((*rounds, *events_total, *messages_total), (5, 19, 11));
                    assert_eq!((next, events, messages, *digest), (5, 19, 11, last_digest));
                    assert_eq!(completed, [2000, 0, 0, 1000, 0, 0]);
                    break;
                }
                other => panic!("unexpected record {other:?}"),
            }
        }
        assert!(rx.try_recv().is_none() && rx.is_closed());
    }
}

fn check_fixture_windows(fixture: &str) {
    let image = days::scenario::compile_config(fixture).unwrap();
    let expected = run_scalar(&image, None).unwrap();
    let config = MetalConfig {
        capacity_caps: days::STOCK_CAPACITY_CAPS,
        ..Default::default()
    };
    let (tap, mut rx) = VizObserver::channel(vec![], 4);
    let mut tap = tap.with_host_headroom(16 << 20).with_windows();
    let on = viz::run_metal(&image, None, config, Some(&mut tap)).unwrap();
    assert_eq!(on.result, expected);
    tap.confirm(&on.result);
    let mut completed = 0u128;
    let mut windows = 0usize;
    let mut events = 0u128;
    let mut messages = 0u128;
    let mut next = 0u64;
    let mut attempt = 0u32;
    let mut ended = None;
    while let Some(record) = rx.try_recv() {
        match record {
            Record::Start { attempt: a } => {
                attempt = *a;
                completed = 0;
                windows = 0;
                events = 0;
                messages = 0;
                next = 0;
            }
            Record::Invalidate {
                attempt: a,
                reason: 1,
            } => assert_eq!(*a, attempt),
            Record::Window(w) => {
                assert_eq!((w.attempt, w.first), (attempt, next));
                assert!(w.first < w.next);
                next = w.next;
                windows += 1;
                events += w.events;
                messages += w.messages;
                completed += w.rows.iter().map(|r| r.completed_bytes).sum::<u128>();
            }
            Record::End {
                attempt: a,
                rounds,
                events_total,
                messages_total,
                ..
            } => {
                assert_eq!(*a, attempt);
                assert_eq!(
                    (*rounds, *events_total, *messages_total),
                    (next, events, messages)
                );
                ended = Some((*rounds, *events_total, *messages_total));
            }
            other => panic!("unexpected record {other:?}"),
        }
    }
    assert!(rx.is_closed());
    let (rounds, ev, msg) = ended.expect("missing END");
    assert!(windows >= 1 && rounds == on.rounds);
    assert_eq!(completed, expected.summary.departed_bytes);
    // Also verify against an exact Metal run on the same fixture: exact
    // rounds, events, messages and confirmed Summary match identically.
    let (exact_tap, mut exact_rx) = VizObserver::channel(vec![], 4);
    let mut exact_tap = exact_tap.with_host_headroom(16 << 20);
    let exact_run = viz::run_metal(&image, None, config, Some(&mut exact_tap)).unwrap();
    assert_eq!(exact_run.result, expected);
    exact_tap.confirm(&exact_run.result);
    let mut exact_end = None;
    while let Some(record) = exact_rx.try_recv() {
        if let Record::End {
            rounds,
            events_total,
            messages_total,
            result_bytes,
            result_fnv,
            ..
        } = record
        {
            exact_end = Some((
                *rounds,
                *events_total,
                *messages_total,
                *result_bytes,
                *result_fnv,
            ));
        }
    }
    let (er, ee, em, _, _) = exact_end.expect("missing exact END");
    assert_eq!((rounds, ev, msg), (er, ee, em));
    eprintln!(
        "metal_windows {fixture}: attempt={attempt} rounds={rounds} windows={windows} events={ev} messages={msg} completed_bytes={completed} scalar_departed={}",
        expected.summary.departed_bytes
    );
}

#[test]
fn rail_and_abilene_windows_match_exact_bytes_and_scalar_summary() {
    check_fixture_windows("viz/recorder/rail.toml");
    check_fixture_windows("configs/viz/abilene.toml");
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "run the large Summary check in release mode"
)]
fn sustained_metal_windows_match_exact_bytes_and_scalar_summary() {
    check_fixture_windows("configs/workloads/inkling-inference-ep32.toml");
}

/// Two-to-one selective RoCE through a queue of eight packets, so the run drops and repairs data.
fn selective_image(name: &str, link: &str) -> SimulationImage {
    let flow = |source: u32| {
        format!(
            r#"
[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[{source}, 0]]
[flow.traffic]
initial_delay = 0.0
size = 16500
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 16
retry_limit = 8
retransmit_timeout_ns = 200000
"#
        )
    };
    let toml = format!(
        r#"seed = 23
edges = [[0, 1], [1, 2]]
hosts = [0, 1, 2]
duration = 0.02
[switch]
port_rate = 1000000000
capacity = 8
discipline = "FIFO"
drop = "TailDrop"
{link}{}{}"#,
        flow(1),
        flow(2)
    );
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("metal_viz_{name}_{}.toml", std::process::id()));
    std::fs::write(&path, toml).unwrap();
    let image = days::scenario::compile_config(&path).unwrap();
    std::fs::remove_file(&path).unwrap();
    image
}

const CREDIT: &str = "[link]\nmode = \"Credit\"\npropagation_ns = 50\n\
    [link.credit]\ninitial_credits = 4\nunit_bytes = 1000\ncoalesce_units = 2\n";

/// Every Metal path and the observed CPU runs end in the Scalar result.
fn check_every_path(name: &str, image: SimulationImage) {
    let cut = None;
    let expected = run_scalar(&image, cut).unwrap();
    for (workers, windows) in [(1, false), (4, false), (4, true)] {
        let (tap, _rx) = VizObserver::channel(vec![], workers);
        let mut tap = tap.with_host_headroom(16 << 20);
        if windows {
            tap = tap.with_windows();
        }
        let cpu = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let run = viz::run_cpu(&image, cut, cpu, Some(&mut tap)).unwrap();
        assert_eq!(
            run.result, expected,
            "{name}: observed CPU-{workers}, windows={windows}"
        );
    }
    let config = MetalConfig::default();
    let verdict = |result: &Result<MetalRun, MetalError>| match result {
        Ok(run) if run.result == expected => "matches Scalar".to_string(),
        Ok(_) => "differs from Scalar".to_string(),
        Err(error) => format!("{error:?}"),
    };
    // `days --engine metal` supplies the ordinary executor and lets the run pick its library.
    let executor = MetalExecutor::new().unwrap().run(&image, cut, config);
    let mut verdicts = vec![
        ("executor", verdict(&executor), true),
        ("run_metal", verdict(&run_metal(&image, cut, config)), true),
    ];
    for path in ["exact", "windows"] {
        let (tap, mut rx) = VizObserver::channel(vec![], 4);
        let mut tap = tap.with_host_headroom(16 << 20);
        if path == "windows" {
            tap = tap.with_windows();
        }
        let run = viz::run_metal(&image, cut, config, Some(&mut tap));
        if let Ok(run) = &run {
            tap.confirm(&run.result);
        }
        drop(tap);
        let mut confirmed = false;
        while let Some(record) = rx.try_recv() {
            confirmed |= matches!(record, Record::End { .. });
        }
        verdicts.push((path, verdict(&run), confirmed));
    }
    assert!(
        verdicts
            .iter()
            .all(|(_, verdict, confirmed)| verdict == "matches Scalar" && *confirmed),
        "{name} (path, verdict, confirmed): {verdicts:#?}"
    );
}

#[test]
fn selective_runs_match_scalar_on_every_metal_path() {
    check_every_path("selective", selective_image("selective", ""));
}

#[test]
fn selective_credit_runs_match_scalar_on_every_metal_path() {
    check_every_path(
        "selective_credit",
        selective_image("selective_credit", CREDIT),
    );
}

#[test]
fn swift_and_hpcc_runs_match_scalar_on_every_path() {
    for config in ["swift_example", "hpcc_int"] {
        let path = format!("configs/roce/{config}.toml");
        check_every_path(config, days::scenario::compile_config(&path).unwrap());
    }
}
