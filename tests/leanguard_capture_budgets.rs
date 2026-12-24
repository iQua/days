//! LeanGuard budgets for ordinary Scalar runs with certificate capture off.
//! Pin the sizes of frequently used structs on 64-bit targets and bound allocation calls
//! and bytes in Summary mode. Check the length and FNV-1a hash of each complete result's
//! debug rendering in Summary and Full modes for 15 fixtures and seven corpus workloads.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fmt::{self, Debug, Write as _};
use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Event, FlowDescriptor, FlowGeneratorState, HostState, MechanismTransitionRecord,
    ObservationMode, PacketDescriptor, RunResult, SimulationImage, SwitchQueueState, SwitchState,
    run_scalar_with_observations,
};

const FNV1A64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A64_PRIME: u64 = 0x0000_0100_0000_01b3;

struct FingerprintWriter {
    bytes: u64,
    fnv1a64: u64,
}

impl fmt::Write for FingerprintWriter {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        self.bytes = self
            .bytes
            .checked_add(value.len() as u64)
            .ok_or(fmt::Error)?;
        self.fnv1a64 = value.bytes().fold(self.fnv1a64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(FNV1A64_PRIME)
        });
        Ok(())
    }
}

fn fingerprint(value: &impl Debug) -> (u64, u64) {
    let mut writer = FingerprintWriter {
        bytes: 0,
        fnv1a64: FNV1A64_OFFSET_BASIS,
    };
    write!(&mut writer, "{value:#?}").expect("debug serialization fits in u64");
    (writer.bytes, writer.fnv1a64)
}

struct ThreadCountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
    static ALLOCATED_BYTES: Cell<u64> = const { Cell::new(0) };
}

fn record_allocation(bytes: usize) {
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
    let _ = ALLOCATED_BYTES.try_with(|total| total.set(total.get().wrapping_add(bytes as u64)));
}

// SAFETY: every method forwards to `System` unchanged and only adds thread-local bookkeeping.
unsafe impl GlobalAlloc for ThreadCountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            record_allocation(layout.size());
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            record_allocation(layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded with the caller's pointer and layout.
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded with the caller's pointer, layout and size.
        let resized = unsafe { System.realloc(pointer, layout, new_size) };
        if !resized.is_null() {
            record_allocation(new_size);
        }
        resized
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

fn scenario_path(relative: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

#[cfg(target_pointer_width = "64")]
#[test]
fn hot_structs_keep_base_598e66ab_sizes() {
    assert_eq!(std::mem::size_of::<FlowGeneratorState>(), 352);
    assert_eq!(std::mem::size_of::<MechanismTransitionRecord>(), 384);
    assert_eq!(std::mem::size_of::<SimulationImage>(), 280);
    assert_eq!(std::mem::size_of::<RunResult>(), 432);
    assert_eq!(std::mem::size_of::<HostState>(), 224);
    assert_eq!(std::mem::size_of::<SwitchState>(), 64);
    assert_eq!(std::mem::size_of::<SwitchQueueState>(), 496);
    assert_eq!(std::mem::size_of::<FlowDescriptor>(), 80);
    assert_eq!(std::mem::size_of::<PacketDescriptor>(), 64);
    assert_eq!(std::mem::size_of::<Event>(), 56);
}

#[test]
fn summary_runs_with_capture_off_keep_base_allocation_budgets() {
    // The allocation caps use the `598e66ab` baseline and account for test instrumentation.
    // The bytes of `tcp_reno.toml` are measured: after its timeouts it sends more before the end.
    // In debug builds, `debug_assert_switch_queue_aux` also allocates temporary vectors
    // to verify FIFO PFC class order in `fifo_pfc.toml`.
    let caps = match (cfg!(debug_assertions), cfg!(feature = "test")) {
        (false, false) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 105_536_u64),
            ("configs/leanguard/fifo_pfc.toml", 84, 29_936),
            (
                "configs/benchmarks/evaluation/tcp_loss_k4.toml",
                554,
                165_896,
            ),
            ("configs/rail/rail_mini_roce.toml", 1_699, 429_576),
        ],
        (false, true) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 105_856_u64),
            ("configs/leanguard/fifo_pfc.toml", 84, 30_192),
            (
                "configs/benchmarks/evaluation/tcp_loss_k4.toml",
                554,
                166_920,
            ),
            ("configs/rail/rail_mini_roce.toml", 1_699, 430_088),
        ],
        (true, false) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 105_536_u64),
            ("configs/leanguard/fifo_pfc.toml", 146, 34_704),
            (
                "configs/benchmarks/evaluation/tcp_loss_k4.toml",
                554,
                165_896,
            ),
            ("configs/rail/rail_mini_roce.toml", 1_699, 429_576),
        ],
        (true, true) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 105_856_u64),
            ("configs/leanguard/fifo_pfc.toml", 146, 34_960),
            (
                "configs/benchmarks/evaluation/tcp_loss_k4.toml",
                554,
                166_920,
            ),
            ("configs/rail/rail_mini_roce.toml", 1_699, 430_088),
        ],
    };
    for (relative, max_allocs, max_bytes) in caps {
        let image = compile_config(scenario_path(relative)).unwrap();
        let before = (ALLOCATIONS.get(), ALLOCATED_BYTES.get());
        let result = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
        let after = (ALLOCATIONS.get(), ALLOCATED_BYTES.get());
        assert!(result.diagnostics.is_none());
        drop(result);
        let allocs = after.0 - before.0;
        let bytes = after.1 - before.1;
        assert!(
            allocs <= max_allocs && bytes <= max_bytes,
            "{relative}: {allocs} allocations, {bytes} bytes; base 598e66ab cap is \
             {max_allocs} allocations, {max_bytes} bytes"
        );
    }
}

#[test]
fn existing_leanguard_and_ecmp_fixtures_keep_base_summary_and_full_fingerprints() {
    type Fingerprint = (u64, u64);
    // Each fixture has separate Scalar fingerprints for Summary and Full observations.
    let pins: [(&str, Fingerprint, Fingerprint); 15] = [
        // The TCP fixtures exercise NewReno and RFC 9438 CUBIC.
        (
            "configs/leanguard/tcp_reno.toml",
            (22_087, 0xf614_407a_439e_0cb1),
            (2_011_375, 0x1915_303d_b183_a966),
        ),
        (
            "configs/leanguard/tcp_cubic.toml",
            (28_436, 0x330b_65f7_6bab_8107),
            (2_545_340, 0xcdd0_4d42_5614_de06),
        ),
        (
            "configs/leanguard/pfc_switch.toml",
            (32_863, 0x40cb_6035_9609_bc64),
            (391_794, 0xbb02_ceaf_4c04_749d),
        ),
        // DRR resets a class's credit when its queue drains.
        (
            "configs/leanguard/sched_drr.toml",
            (13_951, 0x77c0_1aa3_84bf_2fa2),
            (100_398, 0xaee7_11ec_ed14_ef84),
        ),
        (
            "configs/leanguard/sched_wrr.toml",
            (13_924, 0x8a82_8653_b9b1_2bae),
            (97_251, 0x4d89_8241_ab2a_ef14),
        ),
        // WFQ uses the exact DKS fluid model.
        (
            "configs/leanguard/sched_wfq.toml",
            (19_530, 0xa864_8b3e_a7c9_8526),
            (328_600, 0xfe6a_bd31_3337_3f7c),
        ),
        (
            "configs/leanguard/wfq_pfc.toml",
            (47_879, 0x026b_9b20_6c67_9944),
            (1_128_365, 0x1685_dba6_c91a_3bc4),
        ),
        (
            "configs/leanguard/sched_sp.toml",
            (11_341, 0x78c4_ff38_0c62_e865),
            (150_955, 0x9981_bb84_57f7_dac3),
        ),
        (
            "configs/leanguard/sched_fifo.toml",
            (9_892, 0x69b5_bbc5_4625_3a10),
            (140_359, 0xaf0d_6e0a_d202_9b59),
        ),
        (
            "configs/leanguard/fifo_pfc.toml",
            (32_874, 0x00fe_3e9a_4a3d_c82d),
            (491_351, 0x166e_afd6_0ea3_464b),
        ),
        (
            "configs/leanguard/aqm_roce_acks.toml",
            (48_549, 0x131a_3289_276a_a9cf),
            (5_401_970, 0x0baf_80a9_c449_28ec),
        ),
        (
            "configs/leanguard/aqm_roce_acks_ramp.toml",
            (68_721, 0x2c2d_176f_8d3a_013e),
            (321_069_532, 0x2a60_eaac_42de_2041),
        ),
        // The cross-pod loss fixture exercises NewReno recovery.
        (
            "configs/benchmarks/evaluation/tcp_loss_k4.toml",
            (97_379, 0x84be_7da2_4562_af9b),
            (1_927_524, 0x7c69_0bc4_504f_bc27),
        ),
        // Reverse rail links use the 60 B ACK size for `max_frame_bytes`.
        (
            "configs/rail/rail_mini_roce.toml",
            (663_358, 0x2dfa_b3b6_7734_cf2b),
            (28_355_971, 0x64e2_a374_2cf6_1974),
        ),
        (
            "configs/roce/roce_gbn_lossy.toml",
            (46_488, 0x9159_37dc_3c0c_15fb),
            (100_755_239, 0xe3a6_b389_6761_3010),
        ),
    ];
    for (relative, summary_pin, full_pin) in pins {
        let image = compile_config(scenario_path(relative)).unwrap();
        let summary = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
        assert_eq!(fingerprint(&summary), summary_pin, "{relative} Summary");
        let full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        assert_eq!(fingerprint(&full), full_pin, "{relative} Full");
    }
}

#[test]
#[ignore = "requires external days-gpu corpus fixtures and release-scale runtime; run with --release -- --ignored"]
fn corpus_workloads_keep_base_summary_and_full_fingerprints() {
    use days::scenario::compile_config_with_route_workers;
    use days::topos::route::RouteWorkers;
    use std::path::PathBuf;

    type Fingerprint = (u64, u64);
    let external_root = PathBuf::from(std::env::var("DAYS_CORPUS_FIXTURES").unwrap_or_else(|_| {
        "/Users/bli/Playground/days-gpu/evidence/P18/timing/tooling/fixtures".to_owned()
    }));

    // Each workload pins both Scalar fingerprints at the same exclusive horizon in ns.
    let pins: [(&str, PathBuf, u64, Fingerprint, Fingerprint); 7] = [
        (
            "reduce_scatter_1_ring",
            external_root.join("dp16rs-b4-1ring.toml"),
            500_000,
            (2_392_240, 0x3ad9_0ff0_28cc_37b0),
            (273_976_496, 0x1c38_5a13_dced_661f),
        ),
        (
            "all_to_all_ep32",
            external_root.join("a2a-ep32-m2s.toml"),
            500_000,
            (417_989_411, 0xef66_0504_e16e_f030),
            (6_795_714_370, 0x8a6b_59d8_3b94_9015),
        ),
        (
            "reduce_scatter_8_rings",
            external_root.join("dp16rs-b4-8rings.toml"),
            500_000,
            (13_608_757, 0x8304_dfd5_2647_50f8),
            (2_187_416_080, 0xde03_1f76_876f_08fb),
        ),
        (
            "gpt13b",
            scenario_path("tests/fixtures/aicb/gpt13b-simai.toml"),
            29_000_000,
            (14_189_989, 0x227f_279e_0501_ae5b),
            (49_121_635_438, 0xda1f_7110_7a16_df58),
        ),
        (
            "moe_128_gbs64",
            external_root.join("m2s/m2s-simai.toml"),
            7_267_228,
            (1_193_902_468, 0xbf9d_7e74_f6a2_535f),
            (34_728_375_360, 0xa628_9de5_271f_b02c),
        ),
        // The wide fat tree uses RFC 9438 CUBIC.
        (
            "tcp_cubic_wide_k32_q200",
            scenario_path("configs/benchmarks/evaluation/tcp_cubic_wide_k32_q200.toml"),
            30_000,
            (89_529_690, 0x5a5d_a9ee_02fa_d4d2),
            (1_400_167_966, 0x41e8_6ae6_e675_2a0e),
        ),
        (
            "open_loop_20ms_k32_load_30",
            scenario_path("configs/benchmarks/evaluation/open_loop_20ms_k32_load_30.toml"),
            30_000,
            (140_187_381, 0xa672_3d3c_b907_dc08),
            (9_547_900_895, 0x997d_2759_3f40_9175),
        ),
    ];

    for (name, path, horizon, summary_pin, full_pin) in pins {
        let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
            .unwrap_or_else(|err| panic!("{name} ({}) failed to lower: {err}", path.display()));
        let summary =
            run_scalar_with_observations(&image, Some(horizon), ObservationMode::Summary).unwrap();
        assert_eq!(fingerprint(&summary), summary_pin, "{name} Summary");
        drop(summary);
        let full =
            run_scalar_with_observations(&image, Some(horizon), ObservationMode::Full).unwrap();
        assert_eq!(fingerprint(&full), full_pin, "{name} Full");
    }
}
