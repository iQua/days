//! Bind every advancing ACK in two real DCTCP transfers to the Lean controller proof.

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    ObservationMode, TcpCongestionControl, TcpTransitionInput, run_scalar_with_observations,
};
use serde_json::json;

const FIXTURE: &str = "configs/dctcp.toml";

/// The seven raw Reno fields, followed by all four observation-window fields.
fn state(control: TcpCongestionControl) -> [u64; 11] {
    let TcpCongestionControl::Dctcp(s, w) = control else {
        panic!("expected DCTCP");
    };
    [
        s.mss_bytes,
        s.cwnd_bytes,
        s.ssthresh_bytes,
        s.phase as u64,
        s.duplicate_acks,
        s.recovery_high_sequence,
        s.ca_credit,
        w.alpha,
        w.window_end,
        w.bytes_acked,
        w.bytes_marked,
    ]
}

fn capture(path: &str, mark_full_segments: bool) -> Vec<Vec<u64>> {
    let image = compile_config(path).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    assert_eq!(run.summary.received_bytes, 8500);
    let mut records = run.diagnostics.unwrap().tcp_transitions;
    records.sort_by_key(|record| record.key);
    assert_eq!(records.len(), 9);
    let mut previous = TcpCongestionControl::dctcp(1000);
    let mut frontier = 0;
    let mut rows = Vec::new();
    for record in records {
        let TcpTransitionInput::DctcpAck {
            acknowledged_bytes,
            rtt_sample_ns,
            flight_size_bytes,
            acknowledgment,
            ece,
        } = record.input
        else {
            panic!("unexpected DCTCP event: {record:?}");
        };
        assert_eq!(record.before, previous);
        assert!(acknowledged_bytes > 0);
        assert_eq!(frontier + acknowledged_bytes, acknowledgment);
        assert_eq!(ece, mark_full_segments && acknowledged_bytes == 1000);
        let mut row = vec![
            record.key.time_ns,
            acknowledged_bytes,
            rtt_sample_ns,
            flight_size_bytes,
            acknowledgment,
            u64::from(ece),
        ];
        row.extend(state(record.before));
        row.extend(state(record.after));
        rows.push(row);
        previous = record.after;
        frontier = acknowledgment;
    }
    assert_eq!(frontier, 8500);
    rows
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn dctcp_controller_transitions() {
    let dir = tempfile::tempdir().unwrap();
    let clear_path = dir.path().join("unmarked.toml");
    let source = std::fs::read_to_string(FIXTURE).unwrap();
    let clear = source.replace(
        "kmin_bytes = 1000, kmax_bytes = 1000",
        "kmin_bytes = 128000, kmax_bytes = 128000",
    );
    assert_ne!(source, clear);
    std::fs::write(&clear_path, clear).unwrap();

    let marked = capture(FIXTURE, true);
    let unmarked = capture(clear_path.to_str().unwrap(), false);
    let input = tempfile::NamedTempFile::new().unwrap();
    let captures = json!({ "marked": marked, "unmarked": unmarked });
    serde_json::to_writer(input.as_file(), &captures).unwrap();
    if std::env::var_os("DCTCP_WITNESS_PRINT").is_some() {
        println!("{captures}");
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckDctcp.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success() && stdout.contains("PASS 18 DCTCP transitions"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    print!("{stdout}");
}
