//! End-to-end check of the standard-library example against a known incast.

use std::process::Command;

use assert_cmd::cargo::cargo_bin_cmd;

#[test]
fn incast_queue_statistics() {
    if let Err(error) = Command::new("python3").arg("--version").output() {
        if error.kind() == std::io::ErrorKind::NotFound {
            eprintln!("Skipping port_stats.py because python3 is unavailable");
            return;
        }
        panic!("Failed to launch python3: {error}");
    }

    let dir = tempfile::tempdir().unwrap();
    cargo_bin_cmd!("days")
        .args([
            "tests/fixtures/days_cli/incast.toml",
            "--engine",
            "scalar",
            "--observe",
            "full",
            "--output",
        ])
        .arg(dir.path())
        .assert()
        .success();

    // A prior --force run might have left an unrelated CSV on disk.
    std::fs::write(dir.path().join("pfc.csv"), "stale\nrow\n").unwrap();
    let stats = Command::new("python3")
        .arg("examples/port_stats.py")
        .arg(dir.path())
        .output()
        .unwrap();
    assert!(
        stats.status.success(),
        "{}",
        String::from_utf8_lossy(&stats.stderr)
    );
    let csv = String::from_utf8(stats.stdout).unwrap();
    let mut rows = csv.lines();
    assert_eq!(
        rows.next(),
        Some(
            "node_id,queue_id,egress_link,enqueued_packets,enqueued_bytes,departed_packets,\
         departed_bytes,dropped_packets,dropped_bytes,ecn_marks,pfc_pauses,paused_ns,\
         max_waiting_bytes,mean_waiting_bytes,time_weighted_waiting_bytes"
        )
    );
    let rows: Vec<_> = rows.collect();
    assert_eq!(rows.len(), 10, "one row per switch port, even if idle");
    // The sink port accepts two simultaneous packets, ECN-marks the second and
    // drops the third. Waiting bytes go 1000, 2000, 1000, 0. Only the second
    // packet waits a nonzero time (1,000 ns of a 10,000 ns run).
    assert!(
        rows.contains(&"10,0,10,2,2000,2,2000,1,1000,1,0,0,2000,1000.0,100.0"),
        "{csv}"
    );
    assert!(
        rows.contains(&"5,0,5,1,1000,1,1000,0,0,0,0,0,1000,500.0,0.0"),
        "{csv}"
    );
    assert!(rows.contains(&"4,0,4,0,0,0,0,0,0,0,0,0,0,0.0,0.0"), "{csv}");
}
