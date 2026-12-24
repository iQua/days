//! Transport joins that require more than the individual RoCE state machines.
use std::fs;
use std::path::Path;
use std::process::Command;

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

#[test]
#[ignore = "requires lake build days_roce_check"]
fn a_selective_sender_that_leaves_the_card_is_accepted() {
    let image = days::scenario::compile_config("tests/selective_acked_repair.toml").unwrap();
    let run = days_executor::run_scalar_with_observations(
        &image,
        None,
        days_executor::ObservationMode::Full,
    )
    .unwrap();
    let rows = &run.diagnostics.unwrap().mechanism_transitions;
    let dir = tempfile::tempdir().unwrap();
    let mut checker = Command::new("lean/.lake/build/bin/days_roce_check");
    checker.arg("selective-trace");
    for (log, csv) in [
        (
            "sender",
            days_executor::roce_selective_sender_transitions_csv(rows),
        ),
        (
            "receiver",
            days_executor::roce_selective_receiver_transitions_csv(rows),
        ),
        ("dcqcn", days_executor::dcqcn_transitions_csv(rows)),
    ] {
        let path = dir.path().join(log);
        fs::write(&path, csv.unwrap()).unwrap();
        checker.arg(path);
    }
    let output = checker.output().unwrap();
    assert!(output.status.success(), "{output:?}");
}
