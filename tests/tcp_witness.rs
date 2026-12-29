//! Bind the Lean TCP controller proofs to transitions from real runs.
//!
//! Three Scalar runs cover the phase changes: the Reno loss fixture (timeouts and the end of slow
//! start), the k = 16 Reno benchmark (fast retransmit, recovery inflation, partial and full ACKs,
//! congestion avoidance) and a CUBIC variant of the loss fixture with 100 kB flows (every CUBIC
//! branch). Small incasts also exercise losses that share a phase change but differ in the
//! window used for the cut. `CheckTcp.lean` checks that every state lies in the admitted
//! domain and the extracted Rust controller reproduces each recorded transition.

#[path = "tcp_witness/host.rs"]
mod host;
#[path = "tcp_witness/loss.rs"]
mod loss;

use std::collections::BTreeSet;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    CUBIC_WINDOW_SCALE, ObservationMode, TcpCongestionControl, TcpPhase, TcpTransitionInput,
    TcpTransitionRecord, run_scalar_with_observations,
};
use serde_json::json;

const RENO_LOSS: &str = "configs/benchmarks/evaluation/tcp_loss_k4.toml";
const RENO_RECOVERY: &str = "configs/benchmarks/tcp/fattree_k16_tcp_reno_f1024.toml";

fn transitions(path: &str) -> Vec<TcpTransitionRecord> {
    let image = compile_config(path).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let mut records = run.diagnostics.unwrap().tcp_transitions;
    records.sort_by_key(|record| record.key);
    records
}

const fn phase(phase: TcpPhase) -> u64 {
    match phase {
        TcpPhase::SlowStart => 0,
        TcpPhase::CongestionAvoidance => 1,
        TcpPhase::FastRecovery => 2,
    }
}

/// Every controller field, Reno padded with zeros to CUBIC's twelve words.
fn state(control: TcpCongestionControl) -> Vec<u64> {
    match control {
        TcpCongestionControl::Dctcp(..) => panic!("DCTCP has a separate witness"),
        TcpCongestionControl::Reno(s) => vec![
            s.mss_bytes,
            s.cwnd_bytes,
            s.ssthresh_bytes,
            phase(s.phase),
            s.duplicate_acks,
            s.recovery_high_sequence,
            s.ca_credit,
            0,
            0,
            0,
            0,
            0,
        ],
        TcpCongestionControl::Cubic(s) => vec![
            s.mss_bytes,
            s.cwnd_scaled,
            s.ssthresh_scaled,
            phase(s.phase),
            s.duplicate_acks,
            s.recovery_high_sequence,
            s.w_max_scaled,
            s.w_last_max_scaled,
            s.w_est_scaled,
            s.epoch_start_ns,
            s.srtt_ns,
            s.k_ns,
        ],
    }
}

/// Algorithm, event, time, acknowledged bytes, RTT, flight, acknowledgment, recovery point,
/// then the twelve state words before and after.
fn row(record: &TcpTransitionRecord) -> Vec<u64> {
    let algorithm = u64::from(matches!(record.before, TcpCongestionControl::Cubic(_)));
    let inputs = match record.input {
        TcpTransitionInput::NewAck {
            acknowledged_bytes,
            rtt_sample_ns,
            flight_size_bytes,
            acknowledgment,
        } => [
            0,
            acknowledged_bytes,
            rtt_sample_ns,
            flight_size_bytes,
            acknowledgment,
            0,
        ],
        TcpTransitionInput::DctcpAck { .. } => panic!("unexpected DCTCP ACK in TCP v1"),
        TcpTransitionInput::DuplicateAck {
            flight_size_bytes,
            recovery_high_sequence,
        } => [1, 0, 0, flight_size_bytes, 0, recovery_high_sequence],
        TcpTransitionInput::Timeout {
            flight_size_bytes,
            recovery_high_sequence,
        } => [2, 0, 0, flight_size_bytes, 0, recovery_high_sequence],
    };
    let mut row = vec![algorithm, inputs[0], record.key.time_ns];
    row.extend_from_slice(&inputs[1..]);
    row.extend(state(record.before));
    row.extend(state(record.after));
    row
}

/// Distinguish losses that a classification by phase alone would miss.
fn loss_case(r: &TcpTransitionRecord) -> Option<&'static str> {
    let before = r.before;
    let window = before.cwnd_bytes(r.mss_bytes);
    match r.input {
        TcpTransitionInput::DuplicateAck {
            flight_size_bytes, ..
        } if before.phase() != TcpPhase::FastRecovery
            && r.after.phase() == TcpPhase::FastRecovery
            && flight_size_bytes > window =>
        {
            Some("fast retransmit above window")
        }
        TcpTransitionInput::Timeout {
            flight_size_bytes,
            recovery_high_sequence,
        } => {
            if before.phase() == TcpPhase::FastRecovery {
                return Some("timeout in recovery");
            }
            if recovery_high_sequence - flight_size_bytes < before.recovery_high_sequence() {
                let one = match before {
                    TcpCongestionControl::Cubic(c) => c.cwnd_scaled == CUBIC_WINDOW_SCALE,
                    _ => window == r.mss_bytes,
                };
                return Some(if one && before.phase() == TcpPhase::SlowStart {
                    "repeated timeout"
                } else {
                    "timeout below recovery point"
                });
            }
            (flight_size_bytes > window).then_some("ordinary timeout above window")
        }
        _ => None,
    }
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn tcp_controller_transitions() {
    let cubic = tempfile::tempdir().unwrap();
    let cubic_path = cubic.path().join("cubic_loss.toml");
    let source = std::fs::read_to_string(RENO_LOSS).unwrap();
    let variant = source
        .replace("size = 3500", "size = 100000")
        .replace("cc_algorithm = \"TCPReno\"", "cc_algorithm = \"TCPCubic\"");
    assert_ne!(variant, source);
    std::fs::write(&cubic_path, variant).unwrap();

    let mut seen = BTreeSet::new();
    let mut rows = Vec::new();
    for path in [RENO_LOSS, RENO_RECOVERY, cubic_path.to_str().unwrap()] {
        for record in transitions(path) {
            let row = row(&record);
            // Algorithm, event, phase before, phase after.
            if seen.insert((row[0], row[1], row[11], row[23])) {
                rows.push(row);
            }
        }
    }
    assert_eq!(seen.len(), 20, "unexpected phase transitions: {seen:?}");
    let mut losses = BTreeSet::new();
    for (_, records) in loss::histories() {
        for record in records {
            if let Some(case) = loss_case(&record) {
                let row = row(&record);
                if losses.insert((row[0], case)) {
                    rows.push(row);
                }
            }
        }
    }
    assert_eq!(losses.len(), 10, "missing loss cases: {losses:?}");

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &json!({ "rows": rows })).unwrap();
    if std::env::var_os("TCP_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckTcp.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(
        stdout.contains(&format!("PASS {} TCP transitions", rows.len())),
        "{stdout}"
    );
    print!("{stdout}");
    host::check(RENO_LOSS, cubic_path.to_str().unwrap());
}
