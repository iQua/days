//! Compare both channel walks and the terminal join with a live Scalar run.

#[path = "support/collective_capture.rs"]
mod collective_capture;

use collective_capture::{capture, check};
use serde_json::json;

const SCRIPT: &str = "CheckBroadcast.lean";

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn broadcast_schedule() {
    let data = capture("tests/fixtures/broadcast_witness.toml", 10, true);
    let good = check(SCRIPT, &data, Some("BROADCAST_WITNESS_JSON"));
    let stdout = String::from_utf8_lossy(&good.stdout);
    assert!(
        good.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&good.stderr)
    );
    for expected in [
        "PASS 8 broadcast transfers (2 local, 6 routed), 2 compute stages",
        "PASS 40 broadcast progress records",
        "PASS 2 terminal broadcast join words",
    ] {
        assert!(stdout.lines().any(|s| s == expected), "{stdout}");
    }
    let reject = |value: &serde_json::Value, diagnostic: &str| {
        let bad = check(SCRIPT, value, None);
        assert!(!bad.status.success());
        let error = String::from_utf8_lossy(&bad.stderr);
        assert!(error.contains(diagnostic), "{error}");
    };

    // The relay on host 5 must wait for the root send in its own channel.
    let mut wrong_wait = data.clone();
    assert_eq!(wrong_wait["rows"][2]["inbound"], json!([1]));
    wrong_wait["rows"][2]["inbound"] = json!([5]);
    reject(&wrong_wait, "broadcast schedule mismatch");

    // The decoded terminal waits still agree, but the second raw word has changed.
    let mut wrong_words = data.clone();
    assert_eq!(wrong_words["stage_joins"], json!([0, 6]));
    wrong_words["stage_joins"][1] = 7.into();
    reject(&wrong_words, "broadcast join mismatch");

    // Leave the declaration and image intact and move the first stripe by one byte.
    let mut shifted = data.clone();
    let csv = data["progress_csv"].as_str().unwrap();
    let changed = csv.replace(",broadcast,2,0,2501,", ",broadcast,2,1,2501,");
    assert_ne!(csv, changed);
    shifted["progress_csv"] = changed.into();
    reject(&shifted, "broadcast progress mismatch");
    print!("{stdout}");
}
