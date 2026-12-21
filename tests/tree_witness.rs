//! Capture the actual image, including every entry, child, relay and exit wait.

#[path = "support/collective_capture.rs"]
mod collective_capture;

use collective_capture::{capture, check};

const FIXTURE: &str = "tests/fixtures/tree_witness.toml";

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn tree_schedule() {
    let mut capture = capture(FIXTURE, 50, false);
    let good = check("CheckTrees.lean", &capture, Some("TREE_WITNESS_JSON"));
    let stdout = String::from_utf8_lossy(&good.stdout);
    assert!(
        good.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&good.stderr)
    );
    assert!(
        stdout.contains("PASS 40 tree transfers, 10 compute stages"),
        "{stdout}"
    );

    // Corrupt a child receipt, preserving both the shape and the wait count.
    let row = capture["rows"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["role"][6] == 4 && row["inbound"].as_array().unwrap().len() == 2)
        .unwrap();
    row["inbound"][1] = row["inbound"][0].clone();
    let bad = check("CheckTrees.lean", &capture, None);
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("tree schedule mismatch"));
    print!("{stdout}");
}
