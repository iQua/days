//! RoCE send windows gate pacing on outstanding bytes (SimAI `HAS_WIN` and `VAR_WIN`).
//!
//! In `[flow.traffic.roce]`, `window_bytes` defaults to zero (disabled) and `variable_window`
//! defaults to false. A fixed window uses `window_bytes`. A variable window uses
//! `max(1, floor(window_bytes * R_C / R_max))` at the controller rate for the transition.
//!
//! A sender whose `next_psn - snd_una` meets or exceeds its window rests: it has no tick and does not
//! wait at the card. Only its own reply or timeout starts it again.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, FlowGeneratorKind, FlowId, GeneratorStatus, MechanismTransitionRecord,
    ObservationMode, RocePacerState, RoceSenderKind, RoceSenderRecord, RoceTransitionRecord,
    RunResult, SimulationImage, run_cpu_with_observations, run_scalar_with_observations,
};
use tempfile::TempDir;

#[path = "support/aicb.rs"]
mod aicb;

const WINDOW: &str = "configs/dcqcn_controller/dcqcn_mlx_window.toml";

fn repo_path(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

fn lower(relative: &str) -> SimulationImage {
    compile_config(repo_path(relative))
        .unwrap_or_else(|error| panic!("{relative} must lower: {error}"))
}

fn queue_pairs(image: &SimulationImage) -> Vec<(FlowId, days_executor::RoceGenerator)> {
    image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter_map(|generator| match generator.kind {
            FlowGeneratorKind::Roce(roce) => Some((generator.flow, roce)),
            _ => None,
        })
        .collect()
}

/// Compute the window at `rate_bps` using a `u128` intermediate for the scaled byte count.
fn window(record: &RoceSenderRecord, rate_bps: u64) -> u64 {
    if !record.variable_window {
        return record.window_bytes;
    }
    let scaled = u128::from(record.window_bytes) * u128::from(rate_bps)
        / u128::from(record.maximum_rate_bps);
    u64::try_from(scaled).unwrap().max(1)
}

fn lowered_windows(image: &SimulationImage) -> Vec<(u64, bool)> {
    queue_pairs(image)
        .into_iter()
        .map(|(_, roce)| (roce.window_bytes, roce.variable_window))
        .collect()
}

#[test]
fn window_keys_lower_with_their_defaults() {
    assert_eq!(
        lowered_windows(&lower(WINDOW)),
        [
            (200_000, false),
            (4_000, false),
            (20_000, true),
            (8_000, true)
        ]
    );
    let defaults = "configs/roce/roce_gbn_lossy.toml";
    assert_eq!(lowered_windows(&lower(defaults)), [(0, false); 2]);
    let text = fs::read_to_string(repo_path(defaults)).unwrap();
    let config = text.parse::<toml::Table>().unwrap();
    let flows = config["flow"].as_array().unwrap();
    assert_eq!(flows.len(), 2);
    for flow in flows {
        let roce = flow["traffic"]["roce"].as_table().unwrap();
        assert!(!roce.contains_key("window_bytes"));
        assert!(!roce.contains_key("variable_window"));
    }
}

#[test]
fn a_variable_window_needs_a_window() {
    let directory = TempDir::new().unwrap();
    let base = fs::read_to_string(repo_path(WINDOW)).unwrap();
    let path = directory.path().join("refused.toml");
    fs::write(
        &path,
        base.replacen(
            "window_bytes = 20000\nvariable_window = true\n",
            "variable_window = true\n",
            1,
        ),
    )
    .unwrap();
    let error = compile_config(&path).unwrap_err().to_string();
    assert!(
        error.contains("variable_window") && error.contains("window_bytes"),
        "{error}"
    );
    let path = directory.path().join("explicit_off.toml");
    fs::write(
        &path,
        base.replace("window_bytes = 200000\n", "window_bytes = 0\n")
            .replace("window_bytes = 20000\n", "window_bytes = 0\n")
            .replace("window_bytes = 8000\n", "window_bytes = 0\n")
            .replace("window_bytes = 4000\n", "window_bytes = 0\n")
            .replace("variable_window = true\n", "variable_window = false\n"),
    )
    .unwrap();
    let image = compile_config(&path).expect("an explicit zero window lowers");
    assert_eq!(lowered_windows(&image), [(0, false); 4]);
}

fn run_full(image: &SimulationImage) -> RunResult {
    run_scalar_with_observations(image, None, ObservationMode::Full).expect("the fixture runs")
}

fn sender_rows(result: &RunResult) -> Vec<RoceSenderRecord> {
    result
        .diagnostics
        .as_ref()
        .expect("full")
        .mechanism_transitions
        .iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(row)) => Some(*row),
            _ => None,
        })
        .collect()
}

/// A frame leaves only while the window is open. A sender whose window is closed rests until a reply
/// or a timeout: neither a tick nor the end of a pause makes it send.
#[test]
fn a_sender_with_a_closed_window_rests_until_its_reply() {
    let image = lower(WINDOW);
    let result = run_full(&image);
    let rows = sender_rows(&result);
    let mut rested = BTreeMap::<FlowId, usize>::new();
    // The rate after the last row of each flow.
    let mut rates = BTreeMap::<FlowId, u64>::new();
    for (index, row) in rows.iter().enumerate() {
        let stored = rates.insert(row.flow, row.rate_bps);
        let closed = |view: &days_executor::RoceSenderView, rate| {
            row.window_bytes != 0 && view.next_psn - view.snd_una >= window(row, rate)
        };
        if row.kind == RoceSenderKind::Frame {
            // The frame leaves with the stored rate. The controller advances after it.
            let stored = stored.expect("a tick comes first");
            assert!(!closed(&row.before, stored), "{row:?} at {stored}");
        }
        if row.after.next_psn < row.total_bytes
            && closed(&row.after, row.rate_bps)
            && row.after.pacer != RocePacerState::Armed
        {
            *rested.entry(row.flow).or_default() += 1;
            assert_eq!(row.after.pacer, RocePacerState::Parked);
            assert_eq!(row.after.status, GeneratorStatus::Blocked);
            let next = rows[index + 1..]
                .iter()
                .find(|later| later.flow == row.flow)
                .expect("a reply comes");
            assert!(
                matches!(
                    next.kind,
                    RoceSenderKind::Ack | RoceSenderKind::Nack | RoceSenderKind::Timeout
                ),
                "{:?} after a closed window",
                next
            );
        }
    }
    // The 4,000 B pair and both variable windows bind; the 200,000 B pair drives host 1's pauses.
    for row in rows.iter().filter(|row| row.window_bytes <= 20_000) {
        assert!(rested.contains_key(&row.flow), "{rested:?}");
    }
    let finished = result
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter(|generator| generator.next_emission.status == GeneratorStatus::Finished)
        .count();
    assert_eq!(finished, 4, "every queue pair completes");
}

/// The number of events of the GPT-13B trace through 1 ms past its first compute segment.
#[test]
fn gpt13b_slice_keeps_events_per_data_packet() {
    let image = lower("tests/fixtures/aicb/gpt13b-simai.toml");
    let horizon = aicb::first_segment_end(&image) + 1_000_000;
    let run = days_executor::run_scalar_rounds(&image, Some(horizon)).expect("the slice runs");
    let events = run
        .rounds
        .iter()
        .map(|round| round.events_processed)
        .sum::<u64>();
    let data_packets = run
        .result
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter(|generator| matches!(generator.kind, FlowGeneratorKind::Roce(_)))
        .map(|generator| generator.packets_emitted)
        .sum::<u64>();
    assert_eq!((events, data_packets), (2_114_304, 176_640));
}

#[test]
fn the_window_fixture_matches_cpu_at_one_to_four_workers() {
    let image = lower(WINDOW);
    let scalar = run_full(&image);
    for workers in 1..=4 {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("CPU with {workers} workers: {error}"));
        assert!(cpu.result == scalar, "CPU with {workers} workers differs");
    }
}
