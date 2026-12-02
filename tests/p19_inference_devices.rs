//! Run the device selected for this build against the same Inkling inference Scalar steps.
//! Metal runs on the lane Mac; CUDA runs on the orchestrator's GPU host (T4).
#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use days::scenario::compile_config_validated;
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, ObservationMode, RunResult, SimulationImage, run_scalar_with_observations,
};

fn check(config_name: &str, backend: Backend, run: impl FnOnce(&SimulationImage) -> RunResult) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("configs/p19")
        .join(config_name);
    let (validated, _) = compile_config_validated(path, RouteWorkers::serial(), backend).unwrap();
    let image = validated.into_image();
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert!(scalar.pending_events.is_empty(), "{config_name}");
    assert_eq!(scalar.summary.dropped_packets, 0, "{config_name}");
    assert_eq!(run(&image), scalar, "{config_name}");
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
#[ignore = "release gate: simulate Inkling EP2 inference on Metal"]
fn inkling_inference_ep2_metal_finishes_in_the_scalar_state() {
    check("inkling-inference-ep2.toml", Backend::Metal, |image| {
        let config = days_executor::MetalConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..Default::default()
        };
        days_executor::run_metal_with_observations(image, None, config, ObservationMode::Summary)
            .unwrap()
            .result
    });
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
#[ignore = "release gate: simulate Inkling EP32 inference on Metal"]
fn inkling_inference_ep32_metal_finishes_in_the_scalar_state() {
    check("inkling-inference-ep32.toml", Backend::Metal, |image| {
        let config = days_executor::MetalConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..Default::default()
        };
        days_executor::run_metal_with_observations(image, None, config, ObservationMode::Summary)
            .unwrap()
            .result
    });
}

#[cfg(feature = "cuda")]
#[test]
#[ignore = "release gate: simulate Inkling EP2 inference on CUDA"]
fn inkling_inference_ep2_cuda_finishes_in_the_scalar_state() {
    check("inkling-inference-ep2.toml", Backend::Cuda, |image| {
        let config = days_executor::CudaConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..Default::default()
        };
        days_executor::run_cuda_with_observations(image, None, config, ObservationMode::Summary)
            .unwrap()
            .result
    });
}

#[cfg(feature = "cuda")]
#[test]
#[ignore = "release gate: simulate Inkling EP32 inference on CUDA"]
fn inkling_inference_ep32_cuda_finishes_in_the_scalar_state() {
    check("inkling-inference-ep32.toml", Backend::Cuda, |image| {
        let config = days_executor::CudaConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..Default::default()
        };
        days_executor::run_cuda_with_observations(image, None, config, ObservationMode::Summary)
            .unwrap()
            .result
    });
}
