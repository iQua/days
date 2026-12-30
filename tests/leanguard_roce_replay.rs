//! Transport joins that require more than the individual RoCE state machines.
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use days_executor::{
    MechanismTransitionRecord, ObservationMode, RoceSelectiveReceiverAction,
    RoceSelectiveReceiverRecord, RoceSelectiveSenderKind, RoceSelectiveSenderRecord,
    RoceSelectiveTransitionRecord, dcqcn_transitions_csv, roce_selective_receiver_transitions_csv,
    roce_selective_sender_transitions_csv, run_scalar_with_observations,
};

fn trace(stem: &str, edits: &[(&str, &str, &str)], accepted: bool) {
    let dir = tempfile::tempdir().unwrap();
    let mut checker = Command::new("lean/.lake/build/bin/days_roce_check");
    checker.arg("trace");
    for log in ["sender", "receiver", "dcqcn", "collective"] {
        let original = Path::new("lean/fixtures/days/protocols").join(format!("{stem}.{log}.csv"));
        if log == "collective" && !original.exists() {
            continue;
        }
        if log == "collective" {
            checker.arg("--collective");
        }
        let mut data = fs::read_to_string(original).unwrap();
        for &(name, old, new) in edits {
            if log == name {
                assert!(data.contains(old));
                data = data.replace(old, new);
            }
        }
        let path = dir.path().join(log);
        fs::write(&path, data).unwrap();
        checker.arg(path);
    }
    let output = checker.output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(i32::from(!accepted)),
        "{output:?}"
    );
}

/// The run of `tests/roce_witness.toml`: one pair, two packets, one timeout.
const WITNESS: &str = "roce_trace_witness_executor_accept";

#[test]
#[ignore = "requires lake build days_roce_check"]
fn receiver_event_bounds_pending_timers_even_without_an_explicit_stop() {
    trace(WITNESS, &[], true);
    // Only the first tick and the first frame remain. When the receiver gets this frame at 32000,
    // the timeout at 30000 was due.
    let sender = include_str!(
        "../lean/fixtures/days/protocols/roce_trace_witness_executor_accept.sender.csv"
    );
    let receiver = include_str!(
        "../lean/fixtures/days/protocols/roce_trace_witness_executor_accept.receiver.csv"
    );
    let dcqcn = include_str!(
        "../lean/fixtures/days/protocols/roce_trace_witness_executor_accept.dcqcn.csv"
    );
    trace(
        WITNESS,
        &[
            (
                "sender",
                &sender[sender.find("30000,1,0,2,").unwrap()..],
                "",
            ),
            (
                "receiver",
                &receiver[receiver.find("62000,").unwrap()..],
                "",
            ),
            ("dcqcn", dcqcn.split_once('\n').unwrap().1, ""),
        ],
        false,
    );
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn data_requires_positive_transit_time_and_a_representable_echo_size() {
    trace(WITNESS, &[("receiver", "32000,0,", "0,0,")], false);
    trace(
        WITNESS,
        &[("sender", ",3,1000,1500,", ",3,4294967296,1500,")],
        false,
    );
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn inbound_stage_credit_must_have_the_receivers_dispatch_key() {
    let mixed = "roce_trace_roce_tcp_mixed_executor_accept";
    trace(mixed, &[], true);
    trace(
        mixed,
        &[("collective", "32000,0,12,2,", "32000,0,12,77,")],
        false,
    );
}

mod leanguard_transport;

fn check_stage_companion(config: &str) {
    let file = tempfile::Builder::new().suffix(".toml").tempfile().unwrap();
    fs::write(file.path(), config).unwrap();
    let image = days::scenario::compile_config(file.path()).unwrap();
    let (dir, records) = leanguard_transport::capture_with_records(&image, None);
    leanguard_transport::accept(dir.path());
    let csv = days_executor::collective_transitions_csv(&records, &image).unwrap();
    assert!(csv.lines().count() > 1);
    fs::write(dir.path().join("collective.csv"), csv).unwrap();
    let output = Command::new("lean/.lake/build/bin/days_roce_check")
        .arg("trace")
        .arg(dir.path().join("roce_sender.csv"))
        .arg(dir.path().join("roce_receiver.csv"))
        .arg(dir.path().join("dcqcn.csv"))
        .arg("--collective")
        .arg(dir.path().join("collective.csv"))
        .arg(image.stop_time_ns.to_string())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn stage_companion_uses_the_roce_predecessors_packet_size() {
    let mixed = include_str!("fixtures/leanguard_mixed_transport.toml")
        .replacen(r#"after = "fwd""#, r#"after = ["fwd", "a2a"]"#, 1)
        .replacen("low = 500, high = 500", "low = 1000, high = 1000", 1)
        .replace(r#"after = ["ring", "a2a"]"#, r#"after = "ring""#);
    check_stage_companion(&mixed);
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn stage_companion_allows_unreleased_stages_at_the_stop() {
    let short = include_str!("../configs/roce/roce_compute_dag.toml")
        .replace("duration = 0.05", "duration = 0.00015");
    check_stage_companion(&short);
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn fresh_roce_joins_feedback_payload_timers_and_both_boundaries() {
    let image = days::scenario::compile_config("configs/roce/roce_feedback_priority.toml").unwrap();
    let empty = leanguard_transport::capture(&image, Some(0));
    leanguard_transport::accept(empty.path());
    let dir = leanguard_transport::capture(&image, Some(300_000));
    leanguard_transport::accept(dir.path());
    // The old sender log has no input payload column. Bind each echo to its actual ACK.
    for (file, pattern, column) in [
        ("packets", ",roce_ack,", 11),
        ("roce", "final,", 7),
        ("roce_receivers", "final,", 4),
        ("senders", "final,", 11),
    ] {
        let path = dir.path().join(format!("{file}.csv"));
        let csv = fs::read_to_string(&path).unwrap();
        let row = csv.lines().find(|s| s.contains(pattern)).unwrap();
        let mut cells = row.split(',').collect::<Vec<_>>();
        let increment = (cells[column].parse::<u64>().unwrap() + 1).to_string();
        cells[column] = &increment;
        fs::write(&path, csv.replacen(row, &cells.join(","), 1)).unwrap();
        leanguard_transport::reject(dir.path());
        fs::write(path, csv).unwrap();
    }
    // Remove one timeout and its cancellation or final pending row together so the
    // structural event inventory still balances.
    let path = dir.path().join("events.csv");
    let csv = fs::read_to_string(&path).unwrap();
    let timer = csv.lines().find(|s| s.contains(",timeout,")).unwrap();
    let key = timer.splitn(3, ',').nth(2).unwrap();
    assert_eq!(csv.matches(key).count(), 2);
    let data = csv
        .lines()
        .filter(|s| !s.ends_with(key))
        .collect::<Vec<_>>();
    fs::write(path, data.join("\n")).unwrap();
    leanguard_transport::reject(dir.path());
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn fresh_roce_loss_feedback_modes_and_windows() {
    for (config, cut) in [
        ("roce/roce_timeout", Some(2_000_000)),
        ("roce/roce_nack_only", Some(800_000)),
        ("dcqcn_controller/dcqcn_mlx_window", Some(300_000)),
        ("roce_fixed_rate/roce_fixed_rate_marked", Some(300_000)),
        ("roce/roce_compute_dag", Some(150_000)),
    ] {
        let image = days::scenario::compile_config(format!("configs/{config}.toml")).unwrap();
        let dir = leanguard_transport::capture(&image, cut);
        leanguard_transport::accept(dir.path());
    }
}

/// The checker of selective recovery takes the logs of a run: each step of a sender and of a
/// receiver is the step of the specification.
fn selective_trace(logs: &[String; 3]) -> std::process::Output {
    let dir = tempfile::tempdir().unwrap();
    let mut checker = Command::new("lean/.lake/build/bin/days_roce_check");
    checker.arg("selective-trace");
    for (name, log) in ["sender", "receiver", "dcqcn"].iter().zip(logs) {
        let path = dir.path().join(name);
        fs::write(&path, log).unwrap();
        checker.arg(path);
    }
    checker.output().unwrap()
}

/// The steps of the senders and of the receivers in a run that the checker accepts, and its logs.
fn selective_run(
    config: &str,
    end: Option<u64>,
) -> (
    Vec<RoceSelectiveSenderRecord>,
    Vec<RoceSelectiveReceiverRecord>,
    [String; 3],
) {
    let image = days::scenario::compile_config(config).unwrap();
    let run = run_scalar_with_observations(&image, end, ObservationMode::Full).unwrap();
    let rows = run.diagnostics.unwrap().mechanism_transitions;
    let logs = [
        roce_selective_sender_transitions_csv(&rows).unwrap(),
        roce_selective_receiver_transitions_csv(&rows).unwrap(),
        dcqcn_transitions_csv(&rows).unwrap(),
    ];
    let output = selective_trace(&logs);
    assert!(output.status.success(), "{config}: {output:?}");
    let (mut senders, mut receivers) = (Vec::new(), Vec::new());
    for row in rows {
        if let MechanismTransitionRecord::RoceSelective(row) = row {
            match *row {
                RoceSelectiveTransitionRecord::Sender(row) => senders.push(row),
                RoceSelectiveTransitionRecord::Receiver(row) => receivers.push(row),
            }
        }
    }
    (senders, receivers, logs)
}

/// `tests/selective_acked_repair.toml` with other settings: two senders of 2,000 bytes whose packets
/// meet in a queue of one packet.
fn selective_pair(
    edits: &[(&str, &str)],
) -> (
    Vec<RoceSelectiveSenderRecord>,
    Vec<RoceSelectiveReceiverRecord>,
    [String; 3],
) {
    let mut text = fs::read_to_string("tests/selective_acked_repair.toml").unwrap();
    for (old, new) in edits {
        assert!(text.contains(old), "{old}");
        text = text.replace(old, new);
    }
    let file = tempfile::Builder::new().suffix(".toml").tempfile().unwrap();
    fs::write(&file, text).unwrap();
    selective_run(file.path().to_str().unwrap(), None)
}

/// In the first run an acknowledgment leaves nothing to send to a sender that waits for the card.
#[test]
#[ignore = "requires lake build days_roce_check"]
fn runs_with_selective_recovery_are_accepted() {
    for config in [
        "selective_acked_repair",
        "sprayed_pair",
        "accept/Selective",
        "accept/Spray",
        "accept/SprayFeedback",
        "accept/StagesSelective",
    ] {
        for end in [None, Some(500_000), Some(60_000)] {
            selective_run(&format!("tests/{config}.toml"), end);
        }
    }
}

/// Packets arrive out of order, also beyond the first 64 packets, which fill one word of the bitmaps.
/// The last acknowledgment of a flow is lost, so its receiver sees the last packet twice.
#[test]
#[ignore = "requires lake build days_roce_check"]
fn a_selective_receiver_with_reordered_and_repeated_packets_is_accepted() {
    // The data of the second sender and the acknowledgments of the first share a queue.
    let (senders, receivers, _) = selective_pair(&[
        ("graph = [[2, 0]]", "graph = [[2, 1]]"),
        ("size = 2000", "size = 141000"),
        ("capacity = 1", "capacity = 2"),
    ]);
    assert!(receivers.iter().any(|row| {
        row.action == RoceSelectiveReceiverAction::OutOfOrderAck && row.before.expected_ord > 64
    }));
    assert!(receivers.iter().any(|row| {
        row.action == RoceSelectiveReceiverAction::DuplicateAck
            && row.before.expected_psn == row.total_bytes
    }));
    let finished = senders
        .iter()
        .filter(|row| row.after.snd_una == row.total_bytes);
    assert_eq!(
        finished.map(|row| row.flow).collect::<BTreeSet<_>>().len(),
        2
    );
}

/// A DCQCN sender with marked packets gives up at a timeout. Alpha changes every nanosecond, so one
/// of its ticks is at this very time, and it counts. The checker refuses a log with one tick less, and
/// a log of the sender or the receiver whose last number is another one.
#[test]
#[ignore = "requires lake build days_roce_check"]
fn a_selective_sender_that_gives_up_is_accepted() {
    let (senders, _, logs) = selective_pair(&[
        ("size = 2000", "size = 5000"),
        ("retry_limit = 16", "retry_limit = 1"),
        // Exhaust at 72 us, after the 24 us and 48 us intervals.
        (
            "retransmit_timeout_ns = 36000",
            "retransmit_timeout_ns = 24000",
        ),
        (
            "drop = \"TailDrop\"",
            "drop = \"TailDrop\"\necn_capacity_bytes = 1000\necn = { kmin_bytes = 500, kmax_bytes = 500, pmax = 1 }",
        ),
        ("congestion_control = \"none\"\n", ""),
        (
            "[flow.traffic.roce]",
            "[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.1
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.05
hai_rate_gbps = 0.1
alpha_resume_interval_ns = 1
rate_decrease_interval_ns = 4000
rp_timer_ns = 900000
fast_recovery_times = 1
clamp_target_rate = false

[flow.traffic.roce]",
        ),
    ]);
    let last = senders.iter().find(|row| row.after.exhausted).unwrap();
    assert_eq!(last.kind, RoceSelectiveSenderKind::Timeout);
    assert_eq!(last.key.time_ns, 72_000);

    let refused = |log: usize, changed: String| {
        assert_ne!(logs[log], changed);
        let mut logs = logs.clone();
        logs[log] = changed;
        let output = selective_trace(&logs);
        assert_eq!(output.status.code(), Some(1), "log {log}: {output:?}");
    };
    // The controller changed at 66,048 ns for the last time before.
    assert_eq!(logs[2].matches(",advance,72001,1,5952,").count(), 1);
    refused(
        2,
        logs[2].replace(",advance,72001,1,5952,", ",advance,72001,1,5951,"),
    );
    for (log, text) in logs[..2].iter().enumerate() {
        let (rest, number) = text.trim_end().rsplit_once(',').unwrap();
        let number: u64 = number.parse().unwrap();
        refused(log, format!("{rest},{}\n", number + 1));
    }
}

#[test]
#[ignore = "requires days_roce_check"]
fn selective_rendezvous_replays_grants_chunks_and_a_cut() {
    let mut text = include_str!("fixtures/tree-selective-8.toml").to_owned();
    text.push_str("\n[collective.rendezvous]\nchunk_bytes = 1000\nconsume_ns = 50\n");
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), text).unwrap();
    for end in [Some(10_000), None] {
        let (senders, receivers, _) = selective_run(file.path().to_str().unwrap(), end);
        assert!(!senders.is_empty() && !receivers.is_empty());
    }
}
