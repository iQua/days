//! Check the ordered scatter and gather exchanges against the Lean schedule.

#[path = "support/collective_capture.rs"]
mod collective_capture;

use collective_capture::{capture, check};

const SCRIPT: &str = "CheckRecursive.lean";

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn recursive_schedule() {
    let image = capture("tests/fixtures/recursive_witness.toml", 120, true);
    let good = check(SCRIPT, &image, Some("RECURSIVE_WITNESS_JSON"));
    let stdout = String::from_utf8_lossy(&good.stdout);
    assert!(
        good.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&good.stderr)
    );
    assert!(
        stdout.contains("PASS 96 recursive transfers (48, 24, 24), 24 compute stages"),
        "{stdout}"
    );

    assert!(
        stdout.contains("PASS 552 recursive progress records"),
        "{stdout}"
    );

    let reject = |value: &serde_json::Value, diagnostic: &str| {
        let bad = check(SCRIPT, value, None);
        assert!(!bad.status.success());
        let error = String::from_utf8_lossy(&bad.stderr);
        assert!(error.contains(diagnostic), "{error}");
    };
    // The raw join pool must agree independently of the decoded wait lists.
    let mut wrong_join = image.clone();
    assert_eq!(wrong_join["stage_joins"][0], 41);
    wrong_join["stage_joins"][0] = 38.into();
    reject(&wrong_join, "recursive join mismatch");
    assert!(stdout.contains("PASS 32 recursive join words"), "{stdout}");

    // Keep rank, phase and byte demand but substitute a different inbound
    // predecessor at the transition from scatter to gather.
    let mut wrong_peer = image.clone();
    assert_eq!(wrong_peer["rows"][24]["inbound"][0], 14);
    wrong_peer["rows"][24]["inbound"][0] = 11.into();
    reject(&wrong_peer, "recursive schedule mismatch");

    // Preserve the image and alter the independently serialized release trace.
    let mut wrong_offset = image.clone();
    let csv = &mut wrong_offset["progress_csv"];
    let before = csv.as_str().unwrap();
    let after = before.replace(",allgather,1,0,1000,", ",allgather,1,1000,1000,");
    assert_ne!(before, after);
    *csv = after.into();
    reject(&wrong_offset, "recursive progress mismatch");

    // A message with intact rank and interval but the wrong physical peer.
    let mut wrong_delivery = image.clone();
    let csv = &mut wrong_delivery["messages_csv"];
    let before = csv.as_str().unwrap();
    let after = before.replacen(
        "allgather,0,1,5,1,tcp,0,501",
        "allgather,0,1,5,2,tcp,0,501",
        1,
    );
    assert_ne!(before, after);
    *csv = after.into();
    reject(&wrong_delivery, "messages.csv disagrees with derived stage");

    // Drop the unnamed gather's dependency on shard in the actual CSV row.
    let mut missing_group = image;
    let line = &mut missing_group["groups"][2];
    let before = line.as_str().unwrap();
    let after = before.replacen("0x6f7574;0x7368617264", "0x6f7574", 1);
    assert_ne!(before, after);
    *line = after.into();
    reject(&missing_group, "recursive schedule mismatch");
    print!("{stdout}");
}
