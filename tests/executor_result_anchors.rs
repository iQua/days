//! Independent anchors for checks that otherwise establish only repeatability.
#[path = "support/aicb.rs"]
mod aicb;

use assert_cmd::cargo::cargo_bin_cmd;
use days::scenario::compile_config;
use days_executor::run_scalar;

const SMOKE: &str = "configs/ci/executor_smoke.toml";

#[test]
fn cli_fingerprint_matches_the_complete_encoded_smoke_result() {
    let image = compile_config(SMOKE).unwrap();
    let result = run_scalar(&image, None).unwrap();
    // Hash the materialized bytes independently of the CLI's streaming writer.
    let encoded = format!("{result:#?}");
    let hash = encoded
        .bytes()
        .fold(14_695_981_039_346_656_037_u64, |acc, byte| {
            (acc ^ u64::from(byte)).wrapping_mul(1_099_511_628_211)
        });
    assert_eq!((encoded.len(), hash), (8_622, 0xca9c_b485_c3d0_ae09));

    let output = cargo_bin_cmd!("days")
        .args([SMOKE, "--engine", "scalar"])
        .assert()
        .success();
    let stdout = std::str::from_utf8(&output.get_output().stdout).unwrap();
    let mut results = stdout
        .lines()
        .filter(|line| line.starts_with("record=days_result "));
    let line = results.next().expect("one result record");
    assert!(results.next().is_none());
    for expected in [
        format!("result_bytes={}", encoded.len()),
        format!("result_fnv1a64={hash:016x}"),
    ] {
        assert!(
            line.split_whitespace().any(|field| field == expected),
            "{line}"
        );
    }
}

#[test]
#[ignore = "full MoE smoke finish, run explicitly in release"]
fn smoke_finishes_at_the_reviewed_nanosecond() {
    const FINISH_NS: u64 = 581_038_119;
    let image = aicb::lower("smoke-simai.toml");
    for (cut, left) in [(FINISH_NS, 1), (FINISH_NS + 1, 0)] {
        let result = run_scalar(&image, Some(cut)).unwrap();
        assert_eq!(aicb::unfinished(&result), left, "exclusive horizon {cut}");
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn channel_retries_grow_only_the_faulting_rings_to_the_expected_capacities() {
    use days_executor::{
        CapacityWarmStart, DeviceCapacityCaps, MetalConfig, MetalExecutor, ObservationMode,
    };

    // Route a train from host 1 via switch 0 to host 2. Each link serializes
    // a 512-byte packet in 512 us. Distinct propagation delays make three
    // rings overflow while the short hop keeps the round quantum small.
    let fixture = std::fs::read_to_string(SMOKE).unwrap();
    let (first, _) = fixture.rsplit_once("[[flow]]").unwrap();
    let train = first
        .replace("duration = 0.01", "duration = 0.1")
        .replace("graph = [[0, 1]]", "graph = [[1, 2]]")
        .replace("size = 4096", "size = 13824");
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), train).unwrap();
    let mut image = compile_config(file.path()).unwrap();
    assert_eq!(image.channels.len(), 4);
    for (channel, delay) in image.channels.iter_mut().zip([11, 0, 32, 11]) {
        let link = &mut image.links[channel.link.0 as usize];
        link.propagation_ns = delay * 512_000;
        channel.min_delay_ns = link.delay_ns(512).unwrap();
    }

    let config = MetalConfig {
        capacity_caps: DeviceCapacityCaps {
            channel_events_per_stream: Some(8),
            ..Default::default()
        },
        ..Default::default()
    };
    let warm = CapacityWarmStart {
        channel_events_by_stream: vec![(1, 8), (2, 12), (3, 9)],
        ..Default::default()
    };
    let run = MetalExecutor::new()
        .unwrap()
        .run_with_observations_warm_started(&image, None, config, ObservationMode::Summary, &warm)
        .unwrap();
    let mut scalar = run_scalar(&image, None).unwrap();
    scalar.diagnostics = None;
    assert_eq!(run.result, scalar);
    assert_eq!(run.result.summary.received_packets, 27);
    assert!(!run.capacity_retry_trace.is_empty());
    // Double demands 9, 13 then 27, and 10 respectively. Ring 1 stays at 8.
    assert_eq!(
        run.capacity_warm_start.channel_events_by_stream,
        [(0, 18), (1, 8), (2, 54), (3, 20)],
        "{:?}",
        run.capacity_retry_trace
    );
    let planned: Vec<_> = run
        .channel_stream_capacity_distribution
        .iter()
        .map(|level| (level.capacity, level.stream_count))
        .collect();
    assert_eq!(planned, [(8, 1), (18, 1), (20, 1), (54, 1)]);
}
