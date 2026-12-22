//! Check the complete single-domain schedule against a live Scalar run.

#[path = "support/collective_capture.rs"]
mod collective_capture;

use collective_capture::{capture, check};
use serde_json::json;

const SCRIPT: &str = "CheckNvls.lean";

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn nvls_schedule() {
    let data = capture("tests/fixtures/nvls_witness.toml", 36, true);
    let good = check(SCRIPT, &data, Some("NVLS_WITNESS_JSON"));
    let stdout = String::from_utf8_lossy(&good.stdout);
    assert!(
        good.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&good.stderr)
    );
    for expected in [
        "PASS 24 NVLS transfers (24 local, 0 routed), 12 compute stages",
        "PASS 64 NVLS progress records",
        "PASS 36 NVLS join words",
        "PASS 32 NVLS release times",
    ] {
        assert!(stdout.lines().any(|s| s == expected), "{stdout}");
    }
    let reject = |value: &serde_json::Value, diagnostic: &str| {
        let bad = check(SCRIPT, value, None);
        assert!(!bad.status.success());
        let error = String::from_utf8_lossy(&bad.stderr);
        assert!(error.contains(diagnostic), "{error}");
    };

    // Rank 2 contributes locally, but still needs every other rank's input.
    let mut missing = data.clone();
    assert_eq!(missing["rows"][2]["inbound"], json!([0, 1, 3]));
    missing["rows"][2]["inbound"] = json!([0, 1]);
    reject(&missing, "NVLS schedule mismatch");

    // The first return must wait for its own reduction, not the next head.
    let mut other_head = data.clone();
    assert_eq!(other_head["rows"][16]["acks"], json!([2]));
    other_head["rows"][16]["acks"] = json!([4]);
    reject(&other_head, "NVLS schedule mismatch");

    // Keep the decoded lists intact while changing one raw reduction input.
    let mut wrong_words = data.clone();
    assert_eq!(wrong_words["stage_joins"][2], 3);
    wrong_words["stage_joins"][2] = 2.into();
    reject(&wrong_words, "NVLS join mismatch");

    // Shift the last 3617-byte return range by one byte only in progress.
    let mut shifted = data.clone();
    let csv = data["progress_csv"].as_str().unwrap();
    let changed = csv.replace(",broadcast,1,147456,3617,", ",broadcast,1,147455,3617,");
    assert_ne!(csv, changed);
    shifted["progress_csv"] = changed.into();
    reject(&shifted, "NVLS progress mismatch");
    // Keep the release labels intact while moving a fan-out by one ns.
    let mut early = data.clone();
    let changed = csv.replace("\n2748,1,0,", "\n2747,1,0,");
    assert_ne!(csv, changed);
    early["progress_csv"] = changed.into();
    reject(&early, "NVLS release time mismatch");
    print!("{stdout}");
}
