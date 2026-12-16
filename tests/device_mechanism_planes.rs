//! Production plans allocate mechanism state according to the image.
//!
//! The TCP and constant-rate benchmarks need no PFC or RoCE region and no DCQCN or RoCE
//! receiver rows. The shared link-control offset still occupies one parameter word.
//! Fixtures with each mechanism exercise the same counters on nonempty plans.
#![cfg(all(
    feature = "test",
    any(
        feature = "cuda",
        feature = "cuda-planner-test",
        all(feature = "metal", target_vendor = "apple")
    )
))]

use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{MechanismPlaneWords, SimulationImage};

const EVALUATION: [&str; 8] = [
    "e5_wide_k32_q200.toml",
    "e5_wide_k32_q200_cubic.toml",
    "e5_wide_k32_q256.toml",
    "e5_legacy_k4_loss.toml",
    "e6_cbr_k32_load_01.toml",
    "e6_cbr_k32_load_10.toml",
    "e6_cbr_k32_load_30.toml",
    "e6_cbr_k32_load_60.toml",
];

fn lower(relative: &str) -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(relative);
    compile_config(&path).unwrap_or_else(|error| panic!("{} must lower: {error}", path.display()))
}

// One entry per backend built into this test binary; each push is feature-gated.
#[allow(clippy::vec_init_then_push)]
fn measure(image: &SimulationImage) -> Vec<(&'static str, MechanismPlaneWords)> {
    #[allow(unused_mut)]
    let mut measured = Vec::new();
    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    measured.push((
        "CUDA",
        days_executor::mechanism_plane_words_cuda_for_testing(
            image,
            days_executor::CudaConfig::default(),
        )
        .expect("CUDA plan must size"),
    ));
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    measured.push((
        "Metal",
        days_executor::mechanism_plane_words_metal_for_testing(
            image,
            days_executor::MetalConfig::default(),
        )
        .expect("Metal plan must size"),
    ));
    measured
}

#[test]
fn evaluation_fixtures_plan_no_dcqcn_or_pfc_words() {
    for name in EVALUATION {
        let image = lower(&format!("configs/benchmarks/evaluation/{name}"));
        for (backend, words) in measure(&image) {
            assert_eq!(
                words,
                MechanismPlaneWords {
                    pfc_region_words: 0,
                    dcqcn_receiver_rows: 0,
                    pfc_params_words: 1,
                    roce_region_words: 0,
                    roce_receiver_rows: 0,
                    pfc_class_words: Vec::new(),
                },
                "{backend} {name}"
            );
        }
    }
}

#[test]
fn p14_fixtures_plan_their_mechanism_state() {
    for (name, pfc, dcqcn) in [
        ("dcqcn/dcqcn_single_flow.toml", false, 1),
        ("dcqcn/dcqcn_single_flow_pfc.toml", true, 1),
        ("pfc/leanguard_pfc_executable.toml", true, 0),
        ("dcqcn/dcqcn_multi_zero_xoff.toml", true, 2),
    ] {
        let image = lower(&format!("configs/{name}"));
        for (backend, words) in measure(&image) {
            assert_eq!(
                words.pfc_region_words != 0,
                pfc,
                "{backend} {name}: {words:?}"
            );
            assert_eq!(words.dcqcn_receiver_rows, dcqcn, "{backend} {name}");
        }
    }
}

/// Each queue pair needs a marked RoCE receiver row and ten words in the RoCE region.
/// In `host_pfc_multi_qp_tcp`, data class 3 and feedback class 0 encode as `3 | (3 << 8)`.
/// TCP uses class 3 for both and keeps `3`. Bits 16 and above hold the queue pair's slot
/// in the host's parked bitset. One host uses slots 0, 1 and 2, and two others use slot 0.
#[test]
fn p15_fixtures_plan_their_queue_pair_and_host_pfc_state() {
    for (name, pairs) in [
        ("roce/roce_gbn_lossy.toml", 2),
        ("roce/roce_lossless_pfc.toml", 2),
        ("host_pfc/host_pfc_multi_qp_tcp.toml", 5),
    ] {
        let image = lower(&format!("configs/{name}"));
        for (backend, words) in measure(&image) {
            assert_eq!(words.roce_receiver_rows, pairs, "{backend} {name}");
            assert_eq!(words.roce_region_words, 10 * pairs, "{backend} {name}");
            assert_eq!(words.dcqcn_receiver_rows, 0, "{backend} {name}");
        }
    }
    let image = lower("configs/host_pfc/host_pfc_multi_qp_tcp.toml");
    let slots = image
        .host_states
        .iter()
        .filter(|host| host.pfc.is_some())
        .flat_map(|host| {
            host.generators
                .iter()
                .filter(|generator| {
                    matches!(generator.kind, days_executor::FlowGeneratorKind::Roce(_))
                })
                .enumerate()
                .map(|(slot, generator)| (generator.flow, slot as u64))
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    assert_eq!(
        slots.values().copied().collect::<Vec<_>>(),
        [0, 1, 2, 0, 0],
        "five queue pairs at three host-PFC hosts"
    );
    let expected = image
        .flows
        .iter()
        .map(|flow| {
            let classes = match (flow.priority, flow.feedback_priority) {
                (3, 0) => 3 | (3 << 8),
                (3, 3) => 3,
                other => panic!("unexpected classes {other:?}"),
            };
            classes | slots.get(&flow.id).map_or(0, |slot| slot << 16)
        })
        .collect::<Vec<u64>>();
    assert!(expected.contains(&(3 | (3 << 8) | (2 << 16))) && expected.contains(&3));
    for (backend, words) in measure(&image) {
        assert_eq!(words.pfc_class_words, expected, "{backend}");
    }
}

/// On this plain image each PFC scan visits every switch. CUDA kernel selection and
/// planning must share one scan across region sizing, frame bounds and control lanes.
#[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
#[test]
fn plain_cuda_selection_and_planning_scan_for_pfc_once() {
    let image = lower("configs/benchmarks/evaluation/e6_cbr_k32_load_01.toml");
    let scans = days_executor::pfc_state_scans_cuda_plan_for_testing(
        &image,
        days_executor::CudaConfig::default(),
    )
    .expect("CUDA plan must size");
    assert_eq!(scans, 1, "PFC scans across kernel selection and planning");
}
