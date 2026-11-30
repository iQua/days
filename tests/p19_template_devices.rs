//! Run the device selected for this build against the same four-rank scalar step.
//! CUDA runs on the orchestrator's GPU host; Metal runs on the lane Mac.
#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
use days::scenario::compile_config_validated;
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, ObservationMode, RunResult, SimulationImage, run_scalar_with_observations,
};

fn check(backend: Backend, run: impl FnOnce(&SimulationImage) -> RunResult) {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/p19/inkling-mini.toml");
    let (validated, _) = compile_config_validated(path, RouteWorkers::serial(), backend).unwrap();
    let image = validated.into_image();
    let mut scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert!(scalar.pending_events.is_empty());
    // Scalar supplies optional host diagnostics that device results do not export.
    scalar.diagnostics = None;
    assert_eq!(run(&image), scalar);
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
#[ignore = "release gate: simulate the four-rank Inkling decoder on Metal"]
fn inkling_metal_finishes_in_the_scalar_state() {
    check(Backend::Metal, |image| {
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
#[ignore = "release gate: simulate the four-rank Inkling decoder on CUDA"]
fn inkling_cuda_finishes_in_the_scalar_state() {
    check(Backend::Cuda, |image| {
        let config = days_executor::CudaConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..Default::default()
        };
        days_executor::run_cuda_with_observations(image, None, config, ObservationMode::Summary)
            .unwrap()
            .result
    });
}
