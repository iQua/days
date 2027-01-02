//! The channel cap limits the initial capacity of data rings. An append to a full ring
//! fails before the exchange commits. The retry grows the ring, so the planner can
//! reduce memory use while preserving the complete state.
//!
//! The stock cap of 512 slots allows twice the observed peak occupancy of 251 events,
//! rounded up to the next power of two.
//!
//! The planner hooks expose the MoE smoke plan without running a device. Lowering the cap
//! to 64 must shrink all 19,072 data rings while leaving the two-slot PFC control lanes and
//! the 98- and 287-slot stage-notify lanes intact. Each notify lane needs enough slots for
//! all the unfired notifications that lowering assigns to its host pair.
//!
//! Run `cargo test --release -p days-sh --features test,metal --test ring_caps` on macOS or
//! use `--features test,cuda` on a CUDA host.
#![cfg(all(
    feature = "test",
    any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))
))]

use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    ChannelStreamCapacityLevel, DeviceCapacityCaps, DeviceSizingReport, DropMarkPolicy,
    ObservationMode, SimulationImage,
};

fn smoke() -> SimulationImage {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/aicb/smoke-simai.toml");
    compile_config(&path).expect("the smoke lowers")
}

fn levels(report: &DeviceSizingReport) -> Vec<(usize, usize)> {
    report
        .channel_stream_capacity_distribution
        .iter()
        .map(
            |&ChannelStreamCapacityLevel {
                 capacity,
                 stream_count,
             }| (capacity, stream_count),
        )
        .collect()
}

/// A switch of the flagship scenarios admits packets while its buffer has room in bytes, whatever
/// their number. The stock cap holds a full buffer of packets of the largest size; only a buffer
/// of mostly shorter packets can still ask for a larger queue.
#[test]
fn the_stock_queue_cap_holds_a_full_switch_buffer_of_full_packets() {
    const PACKET_BYTES: u64 = 9_000;
    let cap = days::STOCK_CAPACITY_CAPS.queue_packets_per_lp.unwrap() as u64;
    let full = smoke()
        .switch_states
        .iter()
        .flat_map(|state| &state.queues)
        .map(|queue| match &queue.drop_mark {
            DropMarkPolicy::EcnRamp(policy) | DropMarkPolicy::EcnRampAtDeparture(policy) => {
                policy.capacity_bytes / PACKET_BYTES
            }
            DropMarkPolicy::TailDrop => queue.queue_capacity_packets,
        })
        .max();
    assert_eq!(full, Some(3_728));
    assert!(full <= Some(cap), "the stock cap is {cap} packets");
}

/// Compare the smoke plan's capacity distributions under the stock and tighter caps.
fn check(backend: &str, plan: impl Fn(DeviceCapacityCaps) -> DeviceSizingReport) {
    // Keep room for twice the largest observed data-ring occupancy.
    assert_eq!(
        days::STOCK_CAPACITY_CAPS.channel_events_per_stream,
        Some((2 * 251_usize).next_power_of_two())
    );
    let stock = levels(&plan(days::STOCK_CAPACITY_CAPS));
    println!("record=ring_caps backend={backend} caps=stock levels={stock:?}");
    assert_eq!(
        stock,
        [(2, 18_944), (98, 256), (287, 128), (512, 19_072)],
        "{backend}: the stock cap bounds the data rings at 512 and leaves the lanes"
    );
    let tight = levels(&plan(DeviceCapacityCaps {
        channel_events_per_stream: Some(64),
        ..days::STOCK_CAPACITY_CAPS
    }));
    println!("record=ring_caps backend={backend} caps=64 levels={tight:?}");
    assert_eq!(
        tight,
        [(2, 18_944), (64, 19_072), (98, 256), (287, 128)],
        "{backend}: a cap below a notify lane's count leaves the lane at its count"
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_caps_the_data_rings_and_keeps_the_notify_lanes() {
    use days_executor::{MetalConfig, size_metal_plan_for_testing};
    let image = smoke();
    check("metal", |capacity_caps| {
        size_metal_plan_for_testing(
            &image,
            None,
            MetalConfig {
                capacity_caps,
                ..MetalConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("the smoke plans on Metal")
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_caps_the_data_rings_and_keeps_the_notify_lanes() {
    use days_executor::{CudaConfig, size_cuda_plan_for_testing};
    let image = smoke();
    check("cuda", |capacity_caps| {
        size_cuda_plan_for_testing(
            &image,
            None,
            CudaConfig {
                capacity_caps,
                ..CudaConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("the smoke plans on CUDA")
    });
}
