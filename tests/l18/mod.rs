//! Exercise the actual producer, including the header-only companions.
use std::{fs, path::Path, process::Command};

use days_executor::{
    MechanismTransitionRecord, SimulationImage, dcqcn_transitions_csv, pfc_transitions_csv,
    roce_receiver_transitions_csv, roce_sender_transitions_csv, run_scalar_with_witnesses,
    tcp_transitions_csv,
};

pub fn capture(image: &SimulationImage, cut: Option<u64>) -> tempfile::TempDir {
    capture_with_records(image, cut).0
}

pub fn capture_with_records(
    image: &SimulationImage,
    cut: Option<u64>,
) -> (tempfile::TempDir, Vec<MechanismTransitionRecord>) {
    let (result, witnesses) = run_scalar_with_witnesses(image, cut).unwrap();
    let diagnostics = result.diagnostics.unwrap();
    let records = &diagnostics.mechanism_transitions;
    let dir = tempfile::tempdir().unwrap();
    for (name, csv) in witnesses.tables() {
        fs::write(dir.path().join(format!("{name}.csv")), csv).unwrap();
    }
    for (name, csv) in [
        (
            "tcp_events",
            tcp_transitions_csv(&diagnostics.tcp_transitions).unwrap(),
        ),
        ("dcqcn", dcqcn_transitions_csv(records).unwrap()),
        ("roce_sender", roce_sender_transitions_csv(records).unwrap()),
        (
            "roce_receiver",
            roce_receiver_transitions_csv(records).unwrap(),
        ),
        ("pfc", pfc_transitions_csv(records).unwrap()),
    ] {
        fs::write(dir.path().join(format!("{name}.csv")), csv).unwrap();
    }
    (dir, diagnostics.mechanism_transitions)
}

fn check(dir: &Path, expected: i32) {
    let output = Command::new("lean/.lake/build/bin/days_roce_check")
        .arg("witnesses")
        .arg(dir)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

pub fn accept(dir: &Path) {
    check(dir, 0)
}

pub fn reject(dir: &Path) {
    check(dir, 1)
}
