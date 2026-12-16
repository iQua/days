//! Replay the unreliable sender and notification point against live Scalar captures.

mod leanguard_transport;

use std::fs;

use days::scenario::compile_config;

#[test]
#[ignore = "requires lake build days_roce_check"]
fn dcqcn_ticks_cnp_and_freeze_share_one_history() {
    let image = compile_config("configs/dcqcn/dcqcn_single_flow.toml").unwrap();
    let dir = leanguard_transport::capture(&image, None);
    leanguard_transport::accept(dir.path());

    for (stem, original, changed) in [
        ("events", ",delivered,1,", ",delivered,0,"),
        (
            "packets",
            ",dcqcn_cnp,64,0,,,,,,,,0,",
            ",dcqcn_cnp,64,0,,,,,,,,6,",
        ),
        (
            "senders",
            ",2000000000000,10000000000",
            ",2000000000001,10000000000",
        ),
        ("sources", ",0,1000,1000,bytes,", ",0,999,1000,bytes,"),
        ("dcqcn_receivers", ",64,10000,", ",64,10001,"),
        (
            "controllers",
            "final,0,0,10000000000",
            "final,0,0,9000000000",
        ),
        ("dcqcn", ",tick,19001,1,", ",tick,19001,0,"),
    ] {
        let path = dir.path().join(format!("{stem}.csv"));
        let csv = fs::read_to_string(&path).unwrap();
        let altered = csv.replace(original, changed);
        assert_ne!(csv, altered, "missing {stem} mutation");
        fs::write(&path, altered).unwrap();
        leanguard_transport::reject(dir.path());
        fs::write(path, csv).unwrap();
    }
}

#[test]
#[ignore = "requires lake build days_roce_check"]
fn dcqcn_honors_silent_ticks_short_tails_and_pending_ticks() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("tail.toml");
    fs::write(
        &path,
        include_str!("../configs/dcqcn/dcqcn_single_flow.toml")
            .replace("rate_gbps = 10.0", "rate_gbps = 1.0")
            .replace("size = 20_000", "size = 1100"),
    )
    .unwrap();
    let mut image = compile_config(&path).unwrap();
    for cut in [Some(0), Some(2000), Some(8000), None] {
        leanguard_transport::accept(leanguard_transport::capture(&image, cut).path());
    }
    image.stop_time_ns = 2000;
    leanguard_transport::accept(leanguard_transport::capture(&image, None).path());

    // A one-packet flow is frozen before its marked packet can generate a CNP.
    fs::write(
        &path,
        include_str!("../configs/dcqcn/dcqcn_single_flow.toml")
            .replace("size = 20_000", "size = 1000"),
    )
    .unwrap();
    let image = compile_config(path).unwrap();
    leanguard_transport::accept(leanguard_transport::capture(&image, None).path());
}
