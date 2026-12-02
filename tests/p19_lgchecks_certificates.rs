//! P19 lgchecks: LeanGuard TailDrop and ECMP certificate tests.
//!
//! Covers:
//! - Opt-in Scalar certificate capture (from-zero runs only; resumed/checkpoint runs refused).
//! - TailDrop admission/drain replay (packet limit, u64 byte-sum overflow, PFC ingress byte cap,
//!   ECN byte cap, unlimited capacity, PFC and FIFO cross-checks, and red mutation rejection).
//! - ECMP path selection (`FatTreeEcmp` and `SimAiEcmp`): INPUT-only manifests, hand-authored
//!   provenance checks for `e5_legacy_k4_loss` and `rail_mini_roce`, multi-path spread,
//!   shortest-path distance and exact hash-selected hop checks, and red mutation rejection.

use std::path::Path;
use std::process::Command;

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn taildrop_campaign_script_exists_and_checks_fixtures_and_mutations() {
    let script = repo_root().join("lean/scripts/run-p10c-taildrop-campaign.sh");
    assert!(
        script.exists(),
        "missing TailDrop campaign script: {}",
        script.display()
    );
    let output = Command::new("bash")
        .arg(&script)
        .current_dir(repo_root())
        .output()
        .expect("run TailDrop campaign script");
    assert!(
        output.status.success(),
        "TailDrop campaign failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn ecmp_campaign_script_exists_and_checks_fixtures_and_mutations() {
    let script = repo_root().join("lean/scripts/run-p10c-ecmp-campaign.sh");
    assert!(
        script.exists(),
        "missing ECMP campaign script: {}",
        script.display()
    );
    let output = Command::new("bash")
        .arg(&script)
        .current_dir(repo_root())
        .output()
        .expect("run ECMP campaign script");
    assert!(
        output.status.success(),
        "ECMP campaign failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn hand_authored_ecmp_manifests_exist_for_both_policies() {
    for relative in [
        "lean/fixtures/p10c/ecmp_fattree_e5_k4_hand_authored.manifest.csv",
        "lean/fixtures/p10c/ecmp_rail_mini_roce_hand_authored.manifest.csv",
    ] {
        let path = repo_root().join(relative);
        assert!(
            path.exists(),
            "missing hand-authored ECMP manifest: {}",
            path.display()
        );
    }
}
