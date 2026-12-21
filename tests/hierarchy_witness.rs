//! Compare the live hierarchy image, lane delays and release trace with the
//! independently specified 2×4 and 3×1 schedules.

#[path = "support/collective_capture.rs"]
mod collective_capture;

use collective_capture::{capture, check};
use serde_json::json;

const SCRIPT: &str = "CheckHierarchy.lean";

// Delay the root timer and the entire singleton schedule by one nanosecond.
// The progress rows remain mutually consistent, but the declared timer did not change.
fn delay_start(csv: &str) -> String {
    let mut rows = csv.lines();
    let header = rows.next().unwrap();
    let names = header.split(',').collect::<Vec<_>>();
    let cause = names.iter().position(|&n| n == "cause_kind").unwrap();
    let mut shifted = format!("{header}\n");
    for row in rows {
        let compute = row.split(',').nth(cause) == Some("compute");
        let fields = row
            .split(',')
            .zip(&names)
            .map(|(s, &name)| {
                if s != "0"
                    && (matches!(name, "time_ns" | "after_next_time_ns" | "cause_origin_ns")
                        || (compute && name == "cause_delay_ns"))
                {
                    (s.parse::<u64>().unwrap() + 1).to_string()
                } else {
                    s.to_owned()
                }
            })
            .collect::<Vec<_>>();
        shifted.push_str(&fields.join(","));
        shifted.push('\n');
    }
    shifted
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn hierarchy_schedule() {
    let data = json!({
        "wide": capture("tests/fixtures/hierarchy_witness.toml", 80, true),
        "single": capture("tests/fixtures/hierarchy_witness_singleton.toml", 15, true),
    });
    let good = check(SCRIPT, &data, Some("HIERARCHY_WITNESS_JSON"));
    let stdout = String::from_utf8_lossy(&good.stdout);
    assert!(
        good.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&good.stderr)
    );
    for expected in [
        "PASS 64 hierarchical transfers (16 local, 48 routed), 16 compute stages",
        "PASS 184 hierarchical progress records",
        "PASS 12 singleton transfers (12 local, 0 routed), 3 compute stages",
        "PASS 21 singleton progress records",
    ] {
        assert!(stdout.lines().any(|s| s == expected), "{stdout}");
    }
    let reject = |value: &serde_json::Value, diagnostic: &str| {
        let bad = check(SCRIPT, value, None);
        assert!(!bad.status.success());
        let error = String::from_utf8_lossy(&bad.stderr);
        assert!(error.contains(diagnostic), "{error}");
    };
    let mut late = data.clone();
    late["single"]["progress_csv"] =
        delay_start(data["single"]["progress_csv"].as_str().unwrap()).into();
    reject(&late, "compute cause delay differs from its declaration");

    // The first routed exchange waits for the preceding *local* delivery.
    let mut wrong_wait = data.clone();
    assert_eq!(wrong_wait["wide"]["rows"][1]["inbound"][0], 4);
    wrong_wait["wide"]["rows"][1]["inbound"][0] = 24.into();
    reject(&wrong_wait, "hierarchy schedule mismatch");

    // Every wait is inline. The raw join table must therefore be empty.
    let mut wrong_pool = data.clone();
    wrong_pool["single"]["stage_joins"] = json!([4]);
    reject(&wrong_pool, "hierarchy join mismatch");

    // Keep the image intact while independently corrupting each sidecar.
    for (case, field, needle, replacement, reason) in [
        (
            "wide",
            "messages_csv",
            "0,2,tcp,3000,1000",
            "0,3,tcp,3000,1000",
            "messages.csv disagrees with derived stage",
        ),
        (
            "single",
            "channels_csv",
            "remote_arrival,58",
            "remote_arrival,57",
            "missing notify channel",
        ),
        (
            "wide",
            "progress_csv",
            ",allgather,4,0,4000,",
            ",allgather,4,4000,4000,",
            "hierarchy progress mismatch",
        ),
        (
            "single",
            "progress_csv",
            "scheduled,2001,notify,59,",
            "scheduled,2002,notify,59,",
            "hierarchy progress mismatch",
        ),
    ] {
        let mut edited = data.clone();
        let csv = data[case][field].as_str().unwrap();
        let changed = csv.replacen(needle, replacement, 1);
        assert_ne!(csv, changed);
        edited[case][field] = changed.into();
        reject(&edited, reason);
    }
    print!("{stdout}");
}
