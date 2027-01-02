//! Store each distinct nonempty route once in the device `routes` plane.
//!
//! Each forward or reverse route is addressed by offset and length. The 128-GPU rail fixture
//! has 2,048 flows with 7,680 route words in total. Sharing identical routes leaves 512 words.
//! Each device planner and the host projection must report exactly eight bytes per distinct
//! route word. The planner hooks require no device execution.
//!
//! Run `cargo test -p days-sh --features test,metal --test route_plane` on macOS or use
//! `--features test,cuda` on a CUDA host.
#![cfg(all(
    feature = "test",
    any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))
))]

use std::collections::BTreeSet;
use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{DeviceSizingReport, ObservationMode, SimulationImage};

fn gpt13b() -> SimulationImage {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/aicb/gpt13b-simai.toml");
    compile_config(&path).expect("GPT-13B scenario lowers")
}

/// Words of the distinct non-empty routes, forward and reverse.
fn distinct_route_words(image: &SimulationImage) -> usize {
    image
        .flows
        .iter()
        .flat_map(|flow| [flow.route.as_slice(), flow.reverse_route.as_slice()])
        .filter(|route| !route.is_empty())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(<[_]>::len)
        .sum()
}

fn routes_bytes(report: &DeviceSizingReport) -> usize {
    report
        .planes
        .iter()
        .find(|plane| plane.name == "routes")
        .expect("the plan carries a routes plane")
        .bytes
}

fn check(backend: &str, image: &SimulationImage, report: &DeviceSizingReport) {
    let every = image
        .flows
        .iter()
        .map(|flow| flow.route.len() + flow.reverse_route.len())
        .sum::<usize>();
    let distinct = distinct_route_words(image);
    let bytes = routes_bytes(report);
    println!(
        "record=route_plane backend={backend} fixture=b4 every_route_words={every} \
         distinct_route_words={distinct} routes_plane_bytes={bytes}"
    );
    assert!(distinct < every, "GPT-13B flows reuse routes");
    assert_eq!(
        bytes,
        8 * distinct,
        "{backend}: the routes plane holds each distinct route once"
    );
    let projected =
        days_executor::size_default_device_plan(image).expect("project the GPT-13B device plan");
    assert_eq!(
        routes_bytes(&projected),
        bytes,
        "the host-only projection sizes the routes plane as the planner does"
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn the_metal_routes_plane_stores_each_route_once() {
    use days_executor::{MetalConfig, size_metal_plan_for_testing};
    let image = gpt13b();
    let report = size_metal_plan_for_testing(
        &image,
        None,
        MetalConfig::default(),
        ObservationMode::Summary,
    )
    .expect("GPT-13B plans on Metal");
    check("metal", &image, &report);
}

#[cfg(feature = "cuda")]
#[test]
fn the_cuda_routes_plane_stores_each_route_once() {
    use days_executor::{CudaConfig, size_cuda_plan_for_testing};
    let image = gpt13b();
    let report = size_cuda_plan_for_testing(
        &image,
        None,
        CudaConfig::default(),
        ObservationMode::Summary,
    )
    .expect("GPT-13B plans on CUDA");
    check("cuda", &image, &report);
}
