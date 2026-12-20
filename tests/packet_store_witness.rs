//! Bind the Lean packet-store and residency proofs to one step of a real ramp run.
//!
//! The run is cut just before and just after the ramp's first drop at a switch. Scalar's
//! resident packets before the cut are the store the step starts from; the dropped packet has
//! no transmission in progress, so the drop releases it and the store after the cut holds the
//! others.

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{AqmTransitionAction, ObservationMode, run_scalar_with_observations};
use serde_json::json;

const FIXTURE: &str = "configs/leanguard/aqm_roce_acks_ramp.toml";

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn residency_step() {
    let image = compile_config(FIXTURE).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let mut aqm = run.diagnostics.unwrap().aqm_transitions;
    aqm.sort_by_key(|r| r.key);
    let resident = |stop: u64| {
        run_scalar_with_observations(&image, Some(stop), ObservationMode::Summary)
            .unwrap()
            .resident_packets
            .iter()
            .map(|p| p.id.0)
            .collect::<Vec<_>>()
    };
    // The first drop whose instant changes the store only by releasing the dropped packet.
    let (drop, before, after) = aqm
        .iter()
        .filter(|r| r.action == AqmTransitionAction::Drop)
        .find_map(|r| {
            let (before, after) = (resident(r.key.time_ns), resident(r.key.time_ns + 1));
            let rest = before
                .iter()
                .copied()
                .filter(|&id| id != r.payload.0)
                .collect::<Vec<_>>();
            (before.contains(&r.payload.0) && rest == after).then_some((r, before, after))
        })
        .unwrap();
    assert!(before.len() > 16, "the store is a slab");
    let capture = json!({
        "before": before,
        "after": after,
        "dropped": drop.payload.0,
    });
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &capture).unwrap();
    if std::env::var_os("RESIDENCY_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckPacketStore.lean"])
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
        stdout.contains("PASS 1 residency drop at 50 resident packets"),
        "{stdout}"
    );
    print!("{stdout}");
}
