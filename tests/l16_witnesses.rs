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
    for config in [
        "leanguard/sched_fifo",
        "p15/roce_feedback_priority",
        "p15/hostpfc_multi_qp_tcp",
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
        if config.contains("p15") {
            assert!(w.packets.contains(",roce_ack,"));
        }
    }
}

fn boundary(csv: &str, label: &str) -> Vec<String> {
    csv.lines()
        .filter_map(|line| line.strip_prefix(label).and_then(|s| s.strip_prefix(',')))
        .map(str::to_owned)
        .collect()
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
    let image = compile_config("tests/l16_mixed.toml").unwrap();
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
        "configs/p14/dcqcn_t26.toml",
        "configs/leanguard/fifo_pfc.toml",
        "tests/l16_mixed.toml",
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
