//! Deterministic allocation, scaling, stage-width and hot-struct budgets for P19 MoE inference.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::mem::size_of;

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::{FlowDescriptor, FlowGeneratorState, HostState, SimulationImage};

struct CountingProbe;

thread_local! {
    static ALLOC_CALLS: Cell<u64> = const { Cell::new(0) };
    static ALLOC_BYTES: Cell<u64> = const { Cell::new(0) };
    static MAX_ALLOC: Cell<usize> = const { Cell::new(0) };
}

fn record(bytes: usize) {
    let _ = ALLOC_CALLS.try_with(|c| c.set(c.get().wrapping_add(1)));
    let _ = ALLOC_BYTES.try_with(|b| b.set(b.get().wrapping_add(bytes as u64)));
    let _ = MAX_ALLOC.try_with(|m| m.set(m.get().max(bytes)));
}

// SAFETY: forwards every allocation and deallocation unchanged to System.
unsafe impl GlobalAlloc for CountingProbe {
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
static ALLOCATOR: CountingProbe = CountingProbe;

fn reset_counters() {
    ALLOC_CALLS.with(|c| c.set(0));
    ALLOC_BYTES.with(|b| b.set(0));
    MAX_ALLOC.with(|m| m.set(0));
}

fn compile_measured(text: &str) -> (Result<SimulationImage, String>, u64, u64, usize) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("budget.toml");
    std::fs::write(&path, text).unwrap();
    reset_counters();
    let result =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).map_err(|e| e.to_string());
    let calls = ALLOC_CALLS.with(Cell::get);
    let bytes = ALLOC_BYTES.with(Cell::get);
    let peak = MAX_ALLOC.with(Cell::get);
    (result, calls, bytes, peak)
}

#[test]
fn hot_executor_struct_sizes_stay_within_bounds() {
    assert!(size_of::<FlowGeneratorState>() <= 352);
    assert!(size_of::<HostState>() <= 224);
    assert!(size_of::<FlowDescriptor>() <= 80);
}

#[test]
fn an_inference_compute_overflow_does_not_allocate_the_remaining_visits() {
    let scenario = include_str!("../configs/p19/inkling-inference-ep2.toml");
    let (prefix, rest) = scenario.split_once("layers = [").unwrap();
    let (_, suffix) = rest.split_once("]\n").unwrap();
    let peak = |visits: u32| {
        let input = format!(
            "{prefix}layers = [{{ first = 0, count = {visits}, kind = \"moe\" }}]\n{}",
            suffix
                .replace(
                    "attention_router = 2000",
                    "attention_router = 9223372036854775807"
                )
                .replace("expert = 3000", "expert = 9223372036854775807")
                .replace("combine = 100", "combine = 9223372036854775807")
        );
        let (result, _, _, max_alloc) = compile_measured(&input);
        let err = result.expect_err("compute sum must overflow");
        assert!(err.contains("compute") && err.contains("overflow"), "{err}");
        max_alloc
    };
    let one = peak(1);
    let million = peak(1_000_000);
    println!(
        "record=inference_overflow_allocation one_visit_max_bytes={one} million_visits_max_bytes={million}"
    );
    assert!(
        million <= one + 1024,
        "largest allocation grew from {one} to {million} bytes"
    );
}

#[test]
fn inference_lowering_allocations_scale_linearly_with_decode_steps() {
    let base = include_str!("../configs/p19/inkling-inference-ep2.toml");
    let large_text = base.replacen("decode_steps = 2", "decode_steps = 16", 1);

    // Measure the inference template lowering itself (workload IR emission): must scale linearly
    // with total phases (3 -> 17 phases = 5.67x).
    #[cfg(feature = "test")]
    {
        reset_counters();
        let small_ir = days::workload::template::inspect(base).expect("EP2 decode_steps=2 IR");
        let small_ir_calls = ALLOC_CALLS.with(Cell::get);
        let small_ir_bytes = ALLOC_BYTES.with(Cell::get);

        reset_counters();
        let large_ir =
            days::workload::template::inspect(&large_text).expect("EP2 decode_steps=16 IR");
        let large_ir_calls = ALLOC_CALLS.with(Cell::get);
        let large_ir_bytes = ALLOC_BYTES.with(Cell::get);

        println!(
            "record=inference_ir_scaling small_ops={} large_ops={} small_calls={} large_calls={} small_bytes={} large_bytes={}",
            small_ir.workload.operations.len(),
            large_ir.workload.operations.len(),
            small_ir_calls,
            large_ir_calls,
            small_ir_bytes,
            large_ir_bytes
        );
        assert_eq!(
            large_ir.workload.operations.len() * 3,
            small_ir.workload.operations.len() * 17
        );
        assert!(
            large_ir_calls <= small_ir_calls * 7,
            "inference IR allocation calls grew super-linearly: {small_ir_calls} -> {large_ir_calls}"
        );
        assert!(
            large_ir_bytes <= small_ir_bytes * 7,
            "inference IR allocated bytes grew super-linearly: {small_ir_bytes} -> {large_ir_bytes}"
        );
    }

    let (small_res, small_calls, small_bytes, _) = compile_measured(base);
    let small = small_res.expect("EP2 decode_steps=2 must compile");
    let (large_res, large_calls, large_bytes, _) = compile_measured(&large_text);
    let large = large_res.expect("EP2 decode_steps=16 must compile");

    println!(
        "record=inference_compile_scaling small_flows={} large_flows={} small_calls={} large_calls={} small_bytes={} large_bytes={}",
        small.flows.len(),
        large.flows.len(),
        small_calls,
        large_calls,
        small_bytes,
        large_bytes
    );

    assert_eq!(large.flows.len() * 3, small.flows.len() * 17);
    assert!(small.stage_streams.is_empty());
    assert!(large.stage_streams.is_empty());

    #[cfg(feature = "test")]
    {
        // Stream 0 holds all operations sequentially, so device stage width stays constant (<= EP - 1 = 1).
        assert_eq!(days_executor::stage_widths_for_testing(&small), vec![1; 2]);
        assert_eq!(days_executor::stage_widths_for_testing(&large), vec![1; 2]);
    }
}

#[cfg(feature = "test")]
#[test]
fn inference_ep32_device_stage_width_stays_constant_as_decode_steps_grow() {
    let base = include_str!("../configs/p19/inkling-inference-ep32.toml");
    let (res2, _, _, _) = compile_measured(base);
    let img2 = res2.expect("EP32 decode_steps=2 must compile");
    let (res6, _, _, _) =
        compile_measured(&base.replacen("decode_steps = 2", "decode_steps = 6", 1));
    let img6 = res6.expect("EP32 decode_steps=6 must compile");

    assert!(img2.stage_streams.is_empty());
    assert!(img6.stage_streams.is_empty());
    let w2 = days_executor::stage_widths_for_testing(&img2);
    let w6 = days_executor::stage_widths_for_testing(&img6);
    assert_eq!(w2.len(), 32);
    assert!(
        w2.iter().all(|&w| w <= 31),
        "EP32 stage width must be <= N - 1: {w2:?}"
    );
    assert_eq!(
        w2, w6,
        "device stage width must stay constant as decode_steps grows"
    );
}
