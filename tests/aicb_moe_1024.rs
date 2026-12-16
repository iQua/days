//! Lower the full AICB MoE trace on SimAI's 1,024-H100 Spectrum-X topology
//! (TP2, EP32, global batch size 1,024). The 14.7 million stages require tens of GB
//! of host memory, so run one test at a time in release mode.
//!
//! Set `DAYS_AICB_FLAGSHIP` to the external trace
//! `days-gpu/evidence/P16/collops-design/traces/flagship-tp2-ep32-w1024.txt`.
//! The scenario pins its SHA-256 (`2dfd84f5…`). Run
//! `cargo test --release --test aicb_moe_1024 -- --ignored --test-threads=1`.
//! Add `--features metal` or `--features cuda` before `--test` for a device run.
//!
//! The CPU test checks 11,564,032 network messages, 2,749,440 NVLink notifications
//! and 387 fused compute segments per rank. The 29,824 directed host pairs carry at
//! most 895 messages each. Within a ring collective, each network pair must use a
//! single channel, even when the ring uses several.
//!
//! The cutoff is 10 us after the first fused compute segment. Four-worker CPU runs
//! must match Scalar in full and summary modes. Device runs compare summaries using
//! `days::STOCK_CAPACITY_CAPS`. The default streams path writes remote events directly
//! to channel rings and reserves no remote staging slots.

#[path = "support/aicb.rs"]
mod aicb;

use aicb::{
    ecmp_pairs, first_segment_end, lower_flagship, max_ring_channels, ring_pairs_across_channels,
    stage_kinds,
};
use days_executor::{
    CollectiveAlgorithm, CpuConfig, ObservationMode, run_cpu_with_observations,
    run_scalar_with_observations,
};

#[test]
#[ignore = "acceptance: the flagship lowers 14.7 M stages; set DAYS_AICB_FLAGSHIP, run in release"]
fn the_flagship_lowers_in_full_and_runs_to_its_cutoff_on_cpu() {
    let image = lower_flagship();

    let (network, notify, computes) = stage_kinds(&image);
    let total: usize = network.iter().map(|(_, count)| count).sum();
    assert_eq!(total, 11_564_032, "{network:?}");
    assert!(
        network
            .iter()
            .any(|(algorithm, _)| *algorithm == CollectiveAlgorithm::AllToAll)
    );
    assert_eq!(notify, 2_749_440);
    assert_eq!(computes, 387 * 1_024);

    let pairs = ecmp_pairs(&image);
    assert_eq!(pairs.len(), 29_824);
    assert_eq!(pairs.values().max(), Some(&895));
    assert!(max_ring_channels(&image) > 1, "multi-channel rings");
    assert_eq!(ring_pairs_across_channels(&image), []);

    let horizon = first_segment_end(&image) + 10_000;
    for mode in [ObservationMode::Full, ObservationMode::Summary] {
        let expected = run_scalar_with_observations(&image, Some(horizon), mode)
            .expect("the Scalar oracle runs");
        assert!(
            !expected.departures.is_empty() || mode == ObservationMode::Summary,
            "the cutoff passes the start of the first cross-host collectives"
        );
        let actual = run_cpu_with_observations(
            &image,
            Some(horizon),
            CpuConfig {
                workers: 4,
                ..CpuConfig::default()
            },
            mode,
        )
        .expect("CPU runs the flagship")
        .result;
        assert_eq!(actual, expected, "flagship@{horizon} {mode:?}");
    }
}

/// Return the Scalar summary without diagnostics and the common cutoff in nanoseconds.
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn summary_at_cutoff(image: &days_executor::SimulationImage) -> (days_executor::RunResult, u64) {
    let horizon = first_segment_end(image) + 10_000;
    let mut expected = run_scalar_with_observations(image, Some(horizon), ObservationMode::Summary)
        .expect("the Scalar oracle runs");
    expected.diagnostics = None;
    (expected, horizon)
}

#[cfg(feature = "cuda")]
#[test]
#[ignore = "acceptance: the flagship on CUDA; set DAYS_AICB_FLAGSHIP, run in release"]
fn cuda_runs_the_flagship_to_its_cutoff_as_scalar() {
    let image = lower_flagship();
    let (expected, horizon) = summary_at_cutoff(&image);
    let actual = days_executor::run_cuda_with_observations(
        &image,
        Some(horizon),
        days_executor::CudaConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..days_executor::CudaConfig::default()
        },
        ObservationMode::Summary,
    )
    .expect("CUDA runs the flagship")
    .result;
    assert_eq!(actual, expected, "CUDA flagship@{horizon}");
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
#[ignore = "acceptance: the flagship on Metal; set DAYS_AICB_FLAGSHIP, run in release"]
fn metal_runs_the_flagship_to_its_cutoff_as_scalar() {
    let image = lower_flagship();
    let (expected, horizon) = summary_at_cutoff(&image);
    let actual = days_executor::run_metal_with_observations(
        &image,
        Some(horizon),
        days_executor::MetalConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..days_executor::MetalConfig::default()
        },
        ObservationMode::Summary,
    )
    .expect("Metal runs the flagship")
    .result;
    assert_eq!(actual, expected, "Metal flagship@{horizon}");
}
