mod leanguard_transport;

use std::fs;

use days::scenario::compile_config;

#[test]
#[ignore = "requires lake build days_tcp_check"]
fn tcp_ack_needs_an_arrival_phase_positive_transit_and_a_stable_owner() {
    for algorithm in ["reno", "cubic"] {
        let config = format!("configs/leanguard/tcp_{algorithm}.toml");
        let image = compile_config(&config).unwrap();
        let trace = leanguard_transport::capture(&image, Some(100_000));
        let path = trace.path().join("tcp_events.csv");
        let csv = fs::read_to_string(&path).unwrap();
        let check = |input: &str, expected| {
            fs::write(&path, input).unwrap();
            let output = std::process::Command::new("lean/.lake/build/bin/days_tcp_check")
                .arg(&path)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(expected), "{output:?}");
        };
        check(&csv, 0);
        for (before, after) in [
            ("33280,0,", "33280,2,"),
            ("33280,0,", "0,0,"),
            ("new_ack,0,0,", "new_ack,1,0,"),
        ] {
            let changed = csv.replacen(before, after, 1);
            assert_ne!(changed, csv);
            check(&changed, 1);
        }
    }
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn mixed_join_binds_each_input_to_its_actual_arrival() {
    let image = compile_config("tests/fixtures/leanguard_mixed_transport.toml").unwrap();
    let trace = leanguard_transport::capture(&image, None);
    leanguard_transport::accept(trace.path());
    let path = trace.path().join("progress.csv");
    let csv = fs::read_to_string(&path).unwrap();
    let changed = csv.replacen(",roce,", ",tcp,", 1);
    assert_ne!(changed, csv);
    fs::write(path, changed).unwrap();
    leanguard_transport::reject(trace.path());
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn tcp_replay_needs_the_segment_ack_ledger_and_live_timer() {
    let image = compile_config("configs/leanguard/tcp_reno.toml").unwrap();
    for cut in [0, 1, 33_280, 33_281] {
        leanguard_transport::accept(leanguard_transport::capture(&image, Some(cut)).path());
    }
    let dir = leanguard_transport::capture(&image, Some(100_000));
    leanguard_transport::accept(dir.path());
    for (stem, before, after) in [
        ("flows", "0,0,4,", "0,1,4,"),
        ("events", ",feedback,0,", ",feedback,1,"),
        ("packets", ",tcp_data,1000,", ",tcp_data,999,"),
        ("packets", ",1000,1000,0,,,,,", ",1000,1000,1,,,,,"),
        ("tcp_receivers", ",40,1000,", ",40,999,"),
        ("tcp", ",33280,16640,", ",33280,16641,"),
        ("ledger", "final,0,", "final,1,"),
        ("tcp_events", ",1000,33280,2000,", ",1000,33279,2000,"),
        ("tcp_events", ",1000,33280,2000,", ",1000,33280,1999,"),
    ] {
        let path = dir.path().join(format!("{stem}.csv"));
        let csv = fs::read_to_string(&path).unwrap();
        let changed = csv.replacen(before, after, 1);
        assert_ne!(csv, changed, "{stem}");
        fs::write(&path, changed).unwrap();
        leanguard_transport::reject(dir.path());
        fs::write(path, csv).unwrap();
    }
    // Removing both observations preserves the common event inventory.
    let path = dir.path().join("events.csv");
    let csv = fs::read_to_string(&path).unwrap();
    let changed: Vec<_> = csv
        .lines()
        .filter(|r| !r.contains(",1000000000,1,0,1,timeout,"))
        .collect();
    assert_eq!(changed.len() + 2, csv.lines().count());
    fs::write(path, changed.join("\n")).unwrap();
    leanguard_transport::reject(dir.path());
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn tcp_replay_follows_every_hole_after_a_timeout() {
    let toml = fs::read_to_string("tests/fixtures/leanguard_tcp_timeout.toml").unwrap();
    for algorithm in ["TCPReno", "TCPCubic"] {
        let config = tempfile::NamedTempFile::with_suffix(".toml").unwrap();
        fs::write(&config, toml.replace("TCPReno", algorithm)).unwrap();
        let dir = leanguard_transport::capture(&compile_config(config.path()).unwrap(), None);
        leanguard_transport::accept(dir.path());
        // One flow sends two different segments again within 100 us of its timeout.
        let ledger = |stem: &str| fs::read_to_string(dir.path().join(format!("{stem}.csv")));
        let events = ledger("tcp_events").unwrap();
        let packets = ledger("packets").unwrap();
        let resent = |flow: &str, from: u64| {
            packets
                .lines()
                .map(|line| line.split(',').collect::<Vec<_>>())
                .filter(|p| p[3] == "tcp_data" && p[2] == flow && p[8] == "1")
                .filter(|p| (from..from + 100_000).contains(&p[7].parse().unwrap()))
                .map(|p| p[6].to_owned())
                .collect::<std::collections::BTreeSet<_>>()
        };
        assert!(
            events
                .lines()
                .map(|line| line.split(',').collect::<Vec<_>>())
                .filter(|e| e[4] == "timeout")
                .any(|e| resent(e[6], e[0].parse().unwrap()).len() >= 2),
            "{algorithm}"
        );
    }
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn a_cut_preserves_resident_attempts_and_stages_preserve_timing() {
    let image = compile_config("configs/leanguard/tcp_reno.toml").unwrap();
    let trace = leanguard_transport::capture(&image, Some(33_281));
    let path = trace.path().join("packets.csv");
    let csv = fs::read_to_string(&path).unwrap();
    let packet = csv
        .lines()
        .find(|s| s.starts_with("final,") && s.contains(",tcp_data,"))
        .unwrap();
    for changed in [
        packet.replace(",tcp_data,1000,", ",tcp_data,999,"),
        String::new(),
    ] {
        assert_ne!(changed, packet);
        fs::write(&path, csv.replacen(packet, &changed, 1)).unwrap();
        leanguard_transport::reject(trace.path());
    }
    let image = compile_config("tests/fixtures/leanguard_mixed_transport.toml").unwrap();
    let trace = leanguard_transport::capture(&image, None);
    for (stem, before, after) in [
        ("progress", ",3500,2256,", ",3500,2255,"),
        ("progress", ",0,2000,0,1,", ",0,3000,0,1,"),
        ("stages", ",allgather,0,1,0,2000,", ",allgather,0,1,0,2001,"),
    ] {
        let path = trace.path().join(format!("{stem}.csv"));
        let csv = fs::read_to_string(&path).unwrap();
        let changed = csv.replace(before, after);
        assert_ne!(changed, csv);
        fs::write(&path, changed).unwrap();
        leanguard_transport::reject(trace.path());
        fs::write(path, csv).unwrap();
    }
}
