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
            "serial",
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

/// With adaptive routing one node has all queues of a switch, and the route tells which one drops.
#[test]
fn a_switch_with_several_queues() {
    if Command::new("python3").arg("--version").output().is_err() {
        eprintln!("Skipping port_stats.py because python3 is unavailable");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let example = "configs/adaptive_fattree.toml";
    cargo_bin_cmd!("days")
        .args([
            example,
            "--engine",
            "serial",
            "--observe",
            "full",
            "--output",
        ])
        .arg(dir.path())
        .assert()
        .success();
    let stats = Command::new("python3")
        .arg("examples/port_stats.py")
        .arg(dir.path())
        .output()
        .unwrap();
    assert!(stats.status.success(), "{stats:?}");
    let image = days::scenario::compile_config(example).unwrap();
    let run = days_executor::run_scalar(&image, None).unwrap();
    let mut rows = csv::Reader::from_reader(&*stats.stdout);
    let mut seen = 0;
    let mut drops = vec![0; run.switch_states.len()];
    for row in rows.records() {
        let row = row.unwrap();
        let number = |i: usize| row[i].parse::<u64>().unwrap();
        let state = image.nodes[number(0) as usize].state_slot as usize;
        let queue = &run.switch_states[state].queues[number(1) as usize];
        assert_eq!(number(2), queue.egress_link.unwrap().0);
        assert_eq!(number(3), number(5), "a packet stays in {row:?}");
        drops[state] += number(7);
        seen += 1;
    }
    assert_eq!(seen, 80);
    let expected: Vec<_> = run
        .switch_states
        .iter()
        .map(|s| s.dropped_packets)
        .collect();
    assert_eq!(drops, expected);
}

/// A trimmed packet arrives with its data and leaves as a header, in the second queue of the port.
#[test]
fn a_run_with_trimmed_packets() {
    if Command::new("python3").arg("--version").output().is_err() {
        eprintln!("Skipping port_stats.py because python3 is unavailable");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let example = "configs/roce/trim.toml";
    cargo_bin_cmd!("days")
        .args([
            example,
            "--engine",
            "serial",
            "--observe",
            "full",
            "--output",
        ])
        .arg(dir.path())
        .assert()
        .success();
    let stats = Command::new("python3")
        .arg("examples/port_stats.py")
        .arg(dir.path())
        .output()
        .unwrap();
    assert!(stats.status.success(), "{stats:?}");
    let image = days::scenario::compile_config(example).unwrap();
    let run = days_executor::run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());
    let mut rows = csv::Reader::from_reader(&*stats.stdout);
    let (mut packets, mut bytes, mut peak) = (0_u128, 0_u128, 0);
    for row in rows.records() {
        let row = row.unwrap();
        let number = |i: usize| row[i].parse::<u64>().unwrap();
        assert_eq!(number(7), 0, "nothing is dropped: {row:?}");
        assert_eq!(number(3), number(5), "every packet leaves: {row:?}");
        assert_eq!(number(4), number(6), "with the bytes it holds: {row:?}");
        packets += u128::from(number(3));
        bytes += u128::from(number(4));
        peak = peak.max(number(12));
    }
    // The run counts a trimmed packet as admitted with the size of its header.
    assert_eq!(packets, run.summary.admitted_packets);
    assert_eq!(bytes, run.summary.admitted_bytes);
    assert!(peak > 0);
}
