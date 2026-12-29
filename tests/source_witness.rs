//! Bind the Lean constant source proofs to real steps. One FIFO flow has a byte limit
//! between whole packets. The other has an exclusive duration bound on a departure.
//! `CheckSource.lean` compares the captured states to the steps whose preconditions and
//! results the Lean instance checks.

use std::collections::HashMap;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::run_scalar_with_witnesses;
use serde_json::json;

fn rows(csv: &str) -> Vec<HashMap<String, String>> {
    csv::Reader::from_reader(csv.as_bytes())
        .deserialize()
        .map(Result::unwrap)
        .collect()
}

fn lower(text: &str) -> days_executor::SimulationImage {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scenario.toml");
    std::fs::write(&path, text).unwrap();
    compile_config(path).unwrap()
}

fn number(row: &HashMap<String, String>, field: &str) -> u128 {
    row[field].parse().unwrap()
}

fn status(row: &HashMap<String, String>) -> u128 {
    match row["status"].as_str() {
        "scheduled" => 0,
        "blocked" => 1,
        "finished" => 2,
        "stopped" => 3,
        other => panic!("unknown status {other}"),
    }
}

/// The distinct sender states of one flow, in capture order: each change is one source step.
fn steps(senders: &[HashMap<String, String>], flow: &str) -> Vec<Vec<u128>> {
    let mut states: Vec<Vec<u128>> = Vec::new();
    for row in senders.iter().filter(|row| row["flow_id"] == flow) {
        let state = vec![
            number(row, "packets_emitted"),
            number(row, "bytes_emitted"),
            status(row),
            number(row, "next_time_ns"),
        ];
        if states.last() != Some(&state) {
            states.push(state);
        }
    }
    states
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn source_steps() {
    let constant = lower(
        &include_str!("../configs/leanguard/sched_fifo.toml")
            .replace("size = 6000", "size = 2501")
            .replace("size = 3000", "duration = 0.0000006"),
    );
    let (_, trace) = run_scalar_with_witnesses(&constant, None).unwrap();
    let senders = rows(&trace.transport.senders);
    let constants = rows(&trace.transport.sources)
        .into_iter()
        .filter(|row| row["kind"] == "constant")
        .map(|row| {
            let mode = u128::from(row["termination"] == "duration_ns");
            json!({
                "params": [
                    number(&row, "first_ns"),
                    number(&row, "interval_ns"),
                    number(&row, "packet_size_bytes"),
                    mode,
                    number(&row, "limit"),
                ],
                "steps": steps(&senders, &row["flow_id"]),
            })
        })
        .collect::<Vec<_>>();
    assert_eq!(constants.len(), 2);

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "stop": constant.stop_time_ns,
            "constants": constants,
        }),
    )
    .unwrap();
    if std::env::var_os("SOURCE_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckSource.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    print!("{stdout}");
}
