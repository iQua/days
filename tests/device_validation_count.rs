//! Count validation passes from scenario lowering through device entry.
//!
//! The CLI and `compile_config_validated` both call `compile_config_with_source` to check
//! Scalar invariants and device restrictions together. Passing the resulting validated
//! image to the selected device must skip a second check.
//! A borrowed image needs both the Scalar check during lowering and validation at device entry.
//! Count `validation_pipeline` hook calls on the thread running each test.
//!
//! Run `cargo test --release -p days-sh --features test,metal --test device_validation_count`
//! on macOS or use `--features test,cuda` on a CUDA host.
#![cfg(all(
    feature = "test",
    any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))
))]

use std::cell::Cell;
use std::path::PathBuf;

use days::scenario::{compile_config, compile_config_validated};
use days::topos::route::RouteWorkers;
use days_executor::{Backend, ObservationMode, RunImage};

thread_local! {
    static VALIDATIONS: Cell<usize> = const { Cell::new(0) };
}

fn count(phase: &'static str, _: usize) {
    if phase == "validation_pipeline" {
        VALIDATIONS.set(VALIDATIONS.get() + 1);
    }
}

fn gpt13b() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/aicb/gpt13b-simai.toml")
}

/// Return the validation counts for the CLI and borrowed paths on the same 128-GPU workload.
fn validations(backend: Backend, run: impl Fn(RunImage<'_>)) -> (usize, usize) {
    days_executor::phase_marks::set_phase_hook_for_testing(Some(count));
    VALIDATIONS.set(0);
    let (image, _) = compile_config_validated(gpt13b(), RouteWorkers::available(), backend)
        .expect("GPT-13B scenario lowers");
    run(image.into());
    let validated = VALIDATIONS.take();
    let image = compile_config(gpt13b()).expect("GPT-13B scenario lowers");
    run((&image).into());
    let borrowed = VALIDATIONS.take();
    days_executor::phase_marks::set_phase_hook_for_testing(None);
    (validated, borrowed)
}

fn check(backend: &str, (validated, borrowed): (usize, usize)) {
    println!(
        "record=validate_once backend={backend} fixture=b4 cli_path_validations={validated} \
         borrowed_path_validations={borrowed}"
    );
    assert_eq!(validated, 1, "{backend}: the CLI path validates once");
    assert_eq!(
        borrowed, 2,
        "{backend}: a borrowed image is validated at lowering and entry"
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn a_metal_run_of_a_validated_image_validates_once() {
    use days_executor::{MetalConfig, MetalExecutor};
    let executor = MetalExecutor::new().expect("Metal executor");
    check(
        "metal",
        validations(Backend::Metal, |image| {
            executor
                .run_with_observations(
                    image,
                    Some(19_000_000),
                    MetalConfig::default(),
                    ObservationMode::Summary,
                )
                .expect("Metal runs GPT-13B");
        }),
    );
}

#[cfg(feature = "cuda")]
#[test]
fn a_cuda_run_of_a_validated_image_validates_once() {
    use days_executor::{CudaConfig, CudaExecutor};
    let executor = CudaExecutor::new().expect("CUDA executor");
    check(
        "cuda",
        validations(Backend::Cuda, |image| {
            executor
                .run_with_observations(
                    image,
                    Some(19_000_000),
                    CudaConfig::default(),
                    ObservationMode::Summary,
                )
                .expect("CUDA runs GPT-13B");
        }),
    );
}
