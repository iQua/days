//! The device round budget must cover a chain of stage timers and arrivals.
#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use days::scenario::compile_config;
use days_executor::{ObservationMode, RunResult, SimulationImage, run_scalar_with_observations};

fn check(run_device: impl FnOnce(&SimulationImage) -> RunResult) {
    let image = compile_config(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/p19/notify_round_bound.toml"
    ))
    .unwrap();
    assert_eq!(image.initial_events.len(), 1);
    assert_eq!(image.flows.len(), 3);

    let expected = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert!(expected.pending_events.is_empty());
    assert_eq!(run_device(&image), expected);
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_drains_a_local_request_and_reply() {
    check(|image| {
        days_executor::run_metal_with_observations(
            image,
            None,
            Default::default(),
            ObservationMode::Summary,
        )
        .unwrap()
        .result
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_drains_a_local_request_and_reply() {
    check(|image| {
        days_executor::run_cuda_with_observations(
            image,
            None,
            Default::default(),
            ObservationMode::Summary,
        )
        .unwrap()
        .result
    });
}
