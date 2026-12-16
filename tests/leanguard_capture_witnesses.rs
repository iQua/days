//! Shared producer witnesses are a sidecar of an unchanged Full run.
use std::collections::{BTreeMap, BTreeSet};

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, ObservationMode, ProducerWitnesses, RunResult, SimulationImage,
    run_cpu_with_observations, run_scalar_with_observations, run_scalar_with_witnesses,
};

fn capture(image: &SimulationImage, cut: Option<u64>) -> (RunResult, ProducerWitnesses) {
    let (result, w) = run_scalar_with_witnesses(image, cut).unwrap();
    let full = ObservationMode::Full;
    assert_eq!(
        result,
        run_scalar_with_observations(image, cut, full).unwrap()
    );
    for workers in [1, 2] {
        let cfg = CpuConfig {
            workers,
            ..Default::default()
        };
        assert_eq!(
            result,
            run_cpu_with_observations(image, cut, cfg, full)
                .unwrap()
                .result
        );
    }
    for (name, csv) in w.tables() {
        let mut rows = csv::Reader::from_reader(csv.as_bytes());
        let header = rows.headers().unwrap();
        assert_eq!(
            header.len(),
            header.iter().collect::<BTreeSet<_>>().len(),
            "{name}"
        );
        for row in rows.records() {
            row.unwrap_or_else(|e| panic!("{name}: {e}"));
        }
    }
    (result, w)
}

type Row = BTreeMap<String, String>;
fn rows(csv: &str) -> Vec<Row> {
    csv::Reader::from_reader(csv.as_bytes())
        .deserialize()
        .map(Result::unwrap)
        .collect()
}

#[test]
fn every_host_injection_and_service_has_a_real_dispatch() {
    for (config, expect_roce_ack) in [
        ("leanguard/sched_fifo", false),
        ("roce/roce_feedback_priority", true),
        ("host_pfc/host_pfc_multi_qp_tcp", true),
    ] {
        let image = compile_config(format!("configs/{config}.toml")).unwrap();
        let (result, w) = capture(&image, None);
        let mut injected = BTreeSet::new();
        let mut starts = 0;
        for event in rows(&w.events) {
            if event["action"] == "dispatch" {
                for id in event["enqueued"].split(';').filter(|s| !s.is_empty()) {
                    assert!(injected.insert(id.parse::<u64>().unwrap()));
                }
            }
            if event["action"] == "child" && event["kind"] == "tx_complete" {
                starts += 1;
                assert!(!event["hop"].is_empty());
                assert!(injected.contains(&event["payload"].parse().unwrap()));
            }
        }
        assert_eq!(injected.len() as u128, result.summary.sourced_packets);
        assert_eq!(starts, result.departures.len());
        if expect_roce_ack {
            assert!(w.packets.contains(",roce_ack,"));
        }
    }
}

#[test]
fn each_cnp_links_one_marked_arrival_to_one_sender_delivery() {
    let image = compile_config("configs/dcqcn/dcqcn_single_flow.toml").unwrap();
    let (_, w) = capture(&image, None);
    let events = rows(&w.events);
    let mut cnps = BTreeSet::new();
    let mut triggers = BTreeSet::new();
    for cnp in rows(&w.packets)
        .into_iter()
        .filter(|p| p["kind"] == "dcqcn_cnp")
    {
        assert!(cnps.insert(cnp["payload"].clone()));
        assert!(triggers.insert(cnp["trigger_payload"].clone()));
        let cause = events
            .iter()
            .find(|e| e["action"] == "dispatch" && e["at"] == cnp["at"])
            .unwrap();
        assert_eq!(cause["payload"], cnp["trigger_payload"]);
        assert_eq!(cause["ce"], "1");
        assert_eq!(cause["enqueued"], cnp["payload"]);
    }
    let delivered: Vec<_> = events
        .iter()
        .filter(|e| e["disposition"] == "feedback")
        .map(|e| e["payload"].clone())
        .collect();
    assert_eq!(delivered.len(), 2);
    assert_eq!(cnps, delivered.into_iter().collect());
}

fn boundary(csv: &str, label: &str) -> Vec<String> {
    csv.lines()
        .filter_map(|line| line.strip_prefix(label).and_then(|s| s.strip_prefix(',')))
        .map(str::to_owned)
        .collect()
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn captured_prefix_and_suffix_match_metal_with_both_stream_settings() {
    use days_executor::{Backend, MetalConfig, ValidatedImage, run_metal_with_observations};

    for (file, cut) in [
        ("configs/leanguard/ecmp_fattree_short.toml", 601),
        ("configs/leanguard/fifo_pfc.toml", 20_000),
        ("configs/dcqcn/dcqcn_single_flow.toml", 600),
        ("tests/fixtures/leanguard_mixed_transport.toml", 13_000),
    ] {
        let mut image = compile_config(file).unwrap();
        for end in [Some(cut), None] {
            let (mut scalar, _) = capture(&image, end);
            scalar.diagnostics = None;
            for streams_enabled in [false, true] {
                let cfg = MetalConfig {
                    streams_enabled,
                    ..Default::default()
                };
                let full = ObservationMode::Full;
                let metal = if streams_enabled {
                    let cached = ValidatedImage::new(image.clone(), Backend::Metal).unwrap();
                    run_metal_with_observations(cached, end, cfg, full)
                } else {
                    run_metal_with_observations(&image, end, cfg, full)
                }
                .unwrap();
                assert_eq!(metal.result, scalar, "{file} {end:?} {streams_enabled}");
            }
            image.host_states = scalar.host_states;
            image.switch_states = scalar.switch_states;
            image.initial_packets = scalar.resident_packets;
            image.initial_events = scalar.pending_events;
        }
    }
}

#[test]
fn producer_checkpoints_preserve_route_positions_queues_timers_and_credits() {
    for (name, cut) in [
        ("tcp_reno", 50_000),
        ("fifo_pfc", 20_000),
        ("ecmp_fattree_short", 601),
        ("ecmp_fattree_dcqcn", 1_001),
        ("sched_fifo", 0),
    ] {
        let mut image = compile_config(format!("configs/leanguard/{name}.toml")).unwrap();
        let (prefix, before) = capture(&image, Some(cut));
        let whole = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        image.host_states = prefix.host_states;
        image.switch_states = prefix.switch_states;
        image.initial_packets = prefix.resident_packets;
        image.initial_events = prefix.pending_events;
        let (suffix, after) = capture(&image, None);
        assert_eq!(suffix.host_states, whole.host_states);
        assert_eq!(suffix.switch_states, whole.switch_states);
        assert_eq!(suffix.pending_events, whole.pending_events);
        for ((table, left), (_, right)) in before.tables().into_iter().zip(after.tables()) {
            assert_eq!(
                boundary(left, "final"),
                boundary(right, "initial"),
                "{name} {table}"
            );
        }
        let pending = boundary(&after.events, "initial");
        assert_eq!(pending.len(), image.initial_events.len());
        if name == "ecmp_fattree_short" {
            assert!(pending.iter().any(|line| line.contains(",remote_arrival,")));
            assert!(pending.iter().any(|line| line.contains(",tx_complete,")));
        }
    }
}

#[test]
fn mixed_join_progress_binds_each_trigger_to_its_own_transport() {
    let image = compile_config("tests/fixtures/leanguard_mixed_transport.toml").unwrap();
    let (_, w) = capture(&image, None);
    let sources: BTreeMap<_, _> = rows(&w.transport.sources)
        .into_iter()
        .map(|r| (r["flow_id"].clone(), r["kind"].clone()))
        .collect();
    let mut inputs = BTreeMap::<String, BTreeSet<String>>::new();
    for row in rows(&w.progress) {
        let cause = &sources[&row["cause_flow_id"]];
        assert_eq!(cause, &row["cause_kind"]);
        if row["cause"] == "inbound_arrival" && sources[&row["flow_id"]] == "compute" {
            inputs
                .entry(row["flow_id"].clone())
                .or_default()
                .insert(cause.clone());
        }
    }
    assert_eq!(inputs.len(), 4);
    for kinds in inputs.values() {
        assert_eq!(
            *kinds,
            BTreeSet::from(["tcp".to_owned(), "roce".to_owned()])
        );
    }
}

#[test]
#[ignore = "requires lake build days_witness_schema"]
fn lean_reads_fresh_prefix_and_resumed_witnesses_and_rejects_a_missing_dispatch() {
    let dir = tempfile::tempdir().unwrap();
    let read = || {
        std::process::Command::new("lean/.lake/build/bin/days_witness_schema")
            .arg(dir.path())
            .output()
            .unwrap()
    };
    for path in [
        "configs/leanguard/ecmp_fattree_short.toml",
        "configs/dcqcn/dcqcn_single_flow.toml",
        "configs/leanguard/fifo_pfc.toml",
        "tests/fixtures/leanguard_mixed_transport.toml",
    ] {
        let mut image = compile_config(path).unwrap();
        for end in [Some(0), Some(2020), None] {
            let (result, w) = run_scalar_with_witnesses(&image, end).unwrap();
            for (name, body) in w.tables() {
                std::fs::write(dir.path().join(format!("{name}.csv")), body).unwrap();
            }
            let output = read();
            assert!(
                output.status.success(),
                "{path} {end:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            if let Some(row) = w.events.lines().find(|r| r.starts_with("1,dispatch,")) {
                let damaged = w.events.replacen(row, "", 1);
                std::fs::write(dir.path().join("events.csv"), damaged).unwrap();
                let rejected = read();
                assert!(!rejected.status.success());
                assert!(String::from_utf8_lossy(&rejected.stderr).contains("dispatch"));
            }
            image.host_states = result.host_states;
            image.switch_states = result.switch_states;
            image.initial_packets = result.resident_packets;
            image.initial_events = result.pending_events;
        }
    }
}
