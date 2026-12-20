//! Bind the Lean source proofs to real constant and rate source steps.
//!
//! The constant run is the FIFO fixture with a byte bound that is not a packet multiple and a
//! duration whose exclusive end falls on a departure. The rate run is the standalone rational
//! rate source of `leanguard_capture_transport.rs`, an image-API source with denominator 3. The
//! transport capture records every generator state; `CheckSource.lean` requires the exact
//! captured steps and the Lean instance proves that each is the specification's step from a
//! state meeting the theorems' premises.

use std::collections::HashMap;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{FlowGeneratorKind, GeneratorStatus, RateGenerator, run_scalar_with_witnesses};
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
fn steps(senders: &[HashMap<String, String>], flow: &str, credit: bool) -> Vec<Vec<u128>> {
    let mut states: Vec<Vec<u128>> = Vec::new();
    for row in senders.iter().filter(|row| row["flow_id"] == flow) {
        let mut state = vec![
            number(row, "packets_emitted"),
            number(row, "bytes_emitted"),
            status(row),
            number(row, "next_time_ns"),
        ];
        if credit {
            state.push(number(row, "credit_quanta"));
        }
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
                "steps": steps(&senders, &row["flow_id"], false),
            })
        })
        .collect::<Vec<_>>();
    assert_eq!(constants.len(), 2);

    let mut image = lower(
        &include_str!("../configs/dcqcn/dcqcn_single_flow.toml")
            .replace("size = 20_000", "size = 1250"),
    );
    let generator = &mut image.host_states[0].generators[0];
    let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind else {
        unreachable!("the fixture's one flow is DCQCN")
    };
    generator.kind = FlowGeneratorKind::Rate(RateGenerator {
        rate_denominator: 3,
        ..dcqcn.rate
    });
    generator.next_emission.status = GeneratorStatus::Blocked;
    image.host_states[1].dcqcn_receivers.clear();
    let route = image.flows[0].route.clone();
    image
        .channels
        .retain(|channel| route.contains(&channel.link));
    image.stop_time_ns = 3000;
    let (_, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let senders = rows(&trace.transport.senders);
    let source = &rows(&trace.transport.sources)[0];
    assert_eq!(source["kind"], "rate");
    let rate = json!({
        "params": [
            number(source, "first_ns"),
            number(source, "interval_ns"),
            number(source, "packet_size_bytes"),
            number(source, "limit"),
            number(source, "rate_numerator_bps"),
            number(source, "rate_denominator"),
        ],
        "steps": steps(&senders, &source["flow_id"], true),
    });

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "stop": constant.stop_time_ns,
            "rateStop": image.stop_time_ns,
            "constants": constants,
            "rate": rate,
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
