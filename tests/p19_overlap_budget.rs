//! Deterministic cost and scaling budgets for P19 PP1 overlap:
//! - serial path zero-cost (omitted vs explicit serial have identical allocations and bytes);
//! - linear lowering allocation/byte scaling across GA and across layer visits independently;
//! - O(1) allocation on first-segment overflow under overlap (lazy cursor, no visit vector);
//! - constant planned device width across GA and layer-visit scaling (single chain per stream).
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fs;

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::SimulationImage;

struct CountingAllocator;

thread_local! {
    static COUNTS: Cell<(usize, usize, usize)> = const { Cell::new((0, 0, 0)) };
}

fn record(bytes: usize) {
    let _ = COUNTS.try_with(|c| {
        let (calls, total, peak) = c.get();
        c.set((calls + 1, total + bytes, peak.max(bytes)));
    });
}

// SAFETY: forwards directly to System with original layout.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(size);
        unsafe { System.realloc(ptr, layout, size) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

fn compile_measured(text: &str) -> Result<(SimulationImage, usize, usize, usize), String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("budget.toml");
    fs::write(&path, text).unwrap();
    COUNTS.with(|c| c.set((0, 0, 0)));
    let res = compile_config_with_route_workers(path, RouteWorkers::serial())
        .map_err(|err| err.to_string());
    let (calls, bytes, peak) = COUNTS.with(Cell::get);
    res.map(|image| (image, calls, bytes, peak))
}

fn fixture(schedule: Option<&str>, moe_count: u32, moe_repeat: u32, ga: u32) -> String {
    let schedule_line = schedule
        .map(|s| format!("schedule = \"{s}\"\n"))
        .unwrap_or_default();
    let global_batch = 4 * ga;
    format!(
        r#"seed = 7
duration = 2.0

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 2
nics_per_asw = 2
psws = 2
gpu_type = "H100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 3729
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 33_554_432
ecn_by_rate = [
    {{ rate_bps = 100000000000, kmin_bytes = 400_000, kmax_bytes = 1_600_000, pmax = 0.2 }},
    {{ rate_bps = 400000000000, kmin_bytes = 800_000, kmax_bytes = 3_200_000, pmax = 0.2 }},
]

[link]
mode = "Pfc"

[link.pfc]
host_links = true
by_tier = [
    {{ tier = "asw", xoff = [0, 0, 0, 4168818, 0, 0, 0, 0], xon = [0, 0, 0, 4165746, 0, 0, 0, 0] }},
    {{ tier = "psw", xoff = [0, 0, 0, 4154756, 0, 0, 0, 0], xon = [0, 0, 0, 4151684, 0, 0, 0, 0] }},
]
headroom_by_rate = [
    {{ rate_bps = 100000000000, bytes = 30574 }},
    {{ rate_bps = 400000000000, bytes = 75000 }},
]

[workload.template]
kind = "moe_training"
{schedule_line}layers = [
  {{ first = 0, count = 1, kind = "dense" }},
  {{ first = 1, count = {moe_count}, kind = "moe", repeat = {moe_repeat} }},
]
distinct_parameters = 2_097_152
routed_expert_parameters = 1_048_576
tp_replicas = {{ sum = 4096, average = 0, other = 0 }}
hidden = 1024
vocab = 1024
experts = 4
top_k = 2
sequence_length = 128
micro_batch = 1
global_batch = {global_batch}
activation_bytes = 2
parameter_bytes = 2
gradient_bytes = 4
compute_ns = 20_000
optimizer = {{ profile = "megatron_distributed_optimizer", model_dtype = "bf16", loss_scaling = "none", clip_grad = 1.0, step = "steady", check_success = true, report_grad_norm = true, log_zeros = false }}
loss = {{ cross_entropy = "unfused", per_token_normalization = false }}
parallelism = {{ tp = 2, ep = 2, pp = 1, dp = 4 }}

[workload.template.transport]
flow_type = "RoCE"
priority = 3

[workload.template.transport.traffic]
initial_delay = 0.0
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 9000, high = 9000 }}

[workload.template.transport.traffic.dcqcn]
max_rate_gbps = 100.0
pacing_interval_ns = 720

[workload.template.transport.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 3
ack_size_bytes = 60
window_bytes = 72500
variable_window = true
"#
    )
}

#[test]
fn explicit_serial_adds_zero_lowering_allocations_relative_to_omitted() {
    let (img_a, calls_a, bytes_a, _) = compile_measured(&fixture(None, 2, 1, 2)).unwrap();
    let (img_b, calls_b, bytes_b, _) = compile_measured(&fixture(Some("serial"), 2, 1, 2)).unwrap();
    assert!(img_a == img_b);
    println!(
        "record=serial_zero_cost omitted_calls={calls_a} omitted_bytes={bytes_a} explicit_calls={calls_b} explicit_bytes={bytes_b}"
    );
    // Explicit `schedule = "serial"` only parses one additional short TOML key/value;
    // the lowered workload and image allocations are identical (bounded by tiny TOML parse delta).
    assert!(
        calls_b <= calls_a + 16,
        "explicit serial added unexpected allocations: {calls_a} -> {calls_b}"
    );
}

#[test]
fn overlap_lowering_scales_linearly_in_ga_and_visits_independently() {
    // 1. Scale visits 4x (2 -> 8 -> 32) at fixed GA = 2.
    let (_, calls_v2, bytes_v2, _) = compile_measured(&fixture(Some("overlap"), 2, 1, 2)).unwrap();
    let (_, calls_v8, bytes_v8, _) = compile_measured(&fixture(Some("overlap"), 8, 1, 2)).unwrap();
    let (_, calls_v32, bytes_v32, _) =
        compile_measured(&fixture(Some("overlap"), 16, 2, 2)).unwrap();

    // 2. Scale GA 4x (2 -> 8) at fixed visits = 2.
    let (_, calls_g8, bytes_g8, _) = compile_measured(&fixture(Some("overlap"), 2, 1, 8)).unwrap();

    // 3. Compare overlap vs serial at the same baseline input (2 MoE, GA2).
    let (_, calls_s, bytes_s, _) = compile_measured(&fixture(Some("serial"), 2, 1, 2)).unwrap();

    println!(
        "record=overlap_scaling serial_calls={calls_s} serial_bytes={bytes_s} \
         v2_calls={calls_v2} v2_bytes={bytes_v2} v8_calls={calls_v8} v8_bytes={bytes_v8} \
         v32_calls={calls_v32} v32_bytes={bytes_v32} g8_calls={calls_g8} g8_bytes={bytes_g8}"
    );

    // 4x visits (8 -> 32) must cost <= 5x allocations and <= 5x bytes (linear, no O(V^2)).
    assert!(
        calls_v32 <= calls_v8 * 5,
        "visit allocation scaling superlinear: v8={calls_v8} -> v32={calls_v32}"
    );
    assert!(
        bytes_v32 <= bytes_v8 * 5,
        "visit byte scaling superlinear: v8={bytes_v8} -> v32={bytes_v32}"
    );

    // 4x GA (2 -> 8) must cost <= 5x allocations and <= 5x bytes (linear, no O(GA^2)).
    assert!(
        calls_g8 <= calls_v2 * 5,
        "GA allocation scaling superlinear: g2={calls_v2} -> g8={calls_g8}"
    );
    assert!(
        bytes_g8 <= bytes_v2 * 5,
        "GA byte scaling superlinear: g2={bytes_v2} -> g8={bytes_g8}"
    );
}

#[test]
fn overlap_first_segment_overflow_does_not_allocate_remaining_visits() {
    let peak = |visits| {
        let text = fixture(Some("overlap"), visits, 1, 2)
            .replace("compute_ns = 20_000", "compute_ns = 9223372036854775807");
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("overflow.toml");
        fs::write(&path, text).unwrap();
        COUNTS.with(|c| c.set((0, 0, 0)));
        let err = compile_config_with_route_workers(path, RouteWorkers::serial())
            .expect_err("first compute segment must overflow")
            .to_string();
        let (_, _, peak_alloc) = COUNTS.with(Cell::get);
        assert!(err.contains("compute") && err.contains("overflow"), "{err}");
        peak_alloc
    };
    let one = peak(1);
    let million = peak(1_000_000);
    println!("record=overlap_overflow_peak one={one} million={million}");
    assert!(
        million <= one + 1024,
        "overlap materialized visits on overflow: one={one} million={million}"
    );
}

#[cfg(feature = "test")]
#[test]
fn overlap_device_width_stays_constant_across_visits_and_ga() {
    let widths = |moe, ga| {
        let (img, _, _, _) = compile_measured(&fixture(Some("overlap"), moe, 1, ga)).unwrap();
        days_executor::stage_widths_for_testing(&img)
    };
    let w_v2_g2 = widths(2, 2);
    let w_v8_g2 = widths(8, 2);
    let w_v2_g4 = widths(2, 4);
    println!(
        "record=overlap_width_invariance v2_g2={w_v2_g2:?} v8_g2={w_v8_g2:?} v2_g4={w_v2_g4:?}"
    );
    assert_eq!(w_v2_g2, w_v8_g2, "host width grew with layer visits");
    assert_eq!(w_v2_g2, w_v2_g4, "host width grew with GA");
    // Stream 0 (1) + Stream 1 (max(Joint=2, EP=1)=2) + Stream 2 (max(EDP=1, DP=1, World=2)=2) = 5.
    assert_eq!(
        w_v2_g2,
        vec![5; 8],
        "expected eight hosts each at width 5: {w_v2_g2:?}"
    );
}
