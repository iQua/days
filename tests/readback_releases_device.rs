//! Readback releases each device plane as soon as the host has the words needed to decode
//! the result. This keeps the device plan and the host decoder's temporary storage from
//! contributing to the same memory peak.
//!
//! The executor's phase marks (`planner-test-hooks`) let us compare two byte totals. Count
//! `device_alloc` between `validated` and `uploaded`, then `device_free` from the buffers'
//! `Drop` between `executed` and `read_back`. Releases during readback must cover the entire
//! plan. A release after `read_back` is too late to count.
//!
//! Run `cargo test --release -p days-sh --features test,metal --test readback_releases_device`
//! on macOS or use `--features test,cuda` on a CUDA host.
#![cfg(all(
    feature = "test",
    any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))
))]

use std::cell::Cell;
use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{ObservationMode, SimulationImage};

thread_local! {
    static STAGE: Cell<u8> = const { Cell::new(0) };
    static PLAN_BYTES: Cell<usize> = const { Cell::new(0) };
    static RELEASED_IN_READBACK: Cell<usize> = const { Cell::new(0) };
}

/// Stages: 0 before validation, 1 planning and upload, 2 the run, 3 readback, 4 after.
fn phase(name: &'static str, bytes: usize) {
    match (name, STAGE.get()) {
        ("validated", _) => STAGE.set(1),
        ("device_alloc", 1) => PLAN_BYTES.set(PLAN_BYTES.get() + bytes),
        ("uploaded", _) => STAGE.set(2),
        ("executed", _) => STAGE.set(3),
        ("device_free", 3) => RELEASED_IN_READBACK.set(RELEASED_IN_READBACK.get() + bytes),
        ("read_back", _) => STAGE.set(4),
        _ => {}
    }
}

fn gpt13b() -> SimulationImage {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/aicb/gpt13b-simai.toml");
    compile_config(&path).expect("GPT-13B scenario lowers")
}

fn check(backend: &str, run: impl FnOnce()) {
    days_executor::phase_marks::set_phase_hook_for_testing(Some(phase));
    run();
    days_executor::phase_marks::set_phase_hook_for_testing(None);
    let (plan, released) = (PLAN_BYTES.get(), RELEASED_IN_READBACK.get());
    println!(
        "record=readback_releases_device backend={backend} fixture=b4 plan_device_bytes={plan} \
         released_during_readback={released}"
    );
    assert!(plan > 0, "{backend}: the run uploaded a plan");
    assert!(
        released >= plan,
        "{backend}: readback released {released} B of a {plan} B device plan before returning: \
         it decodes beside the plan"
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_readback_releases_the_device_plan() {
    use days_executor::{MetalConfig, MetalExecutor};
    let image = gpt13b();
    let executor = MetalExecutor::new().expect("Metal executor");
    check("metal", || {
        executor
            .run_with_observations(
                &image,
                Some(29_000_000),
                MetalConfig {
                    capacity_caps: days::STOCK_CAPACITY_CAPS,
                    ..MetalConfig::default()
                },
                ObservationMode::Summary,
            )
            .expect("Metal runs GPT-13B");
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_readback_releases_the_device_plan() {
    use days_executor::{CudaConfig, CudaExecutor};
    let image = gpt13b();
    let executor = CudaExecutor::new().expect("CUDA executor");
    check("cuda", || {
        executor
            .run_with_observations(
                &image,
                Some(29_000_000),
                CudaConfig {
                    capacity_caps: days::STOCK_CAPACITY_CAPS,
                    ..CudaConfig::default()
                },
                ObservationMode::Summary,
            )
            .expect("CUDA runs GPT-13B");
    });
}
