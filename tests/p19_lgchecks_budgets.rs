//! P19 lgchecks zero-cost and fingerprint guards, pinned against `598e66ab` before any
//! executor or compiler edits.
//!
//! 1. Hot-struct sizes stay identical to `598e66ab` (zero extra hot-struct bytes).
//! 2. Summary-mode Scalar runs with capture off allocate no more calls or bytes than at `598e66ab`.
//! 3. Ordinary Summary and Full complete-state fingerprints across all 15 LeanGuard, TailDrop and
//!    ECMP scenarios stay byte-identical to `598e66ab`.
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
    // Pinned at `598e66ab`. `fifo_pfc.toml` runs `debug_assert_switch_queue_aux` in debug builds,
    // which verifies the FIFO PFC class order with temporary vectors; the other scenarios allocate
    // identically in debug and release.
    let caps = match (cfg!(debug_assertions), cfg!(feature = "test")) {
        (false, false) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 87_920_u64),
            ("configs/leanguard/fifo_pfc.toml", 84, 29_936),
            (
                "configs/benchmarks/evaluation/e5_legacy_k4_loss.toml",
                554,
                165_896,
            ),
            ("configs/p16/rail_mini_roce.toml", 1_699, 429_576),
        ],
        (false, true) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 88_240_u64),
            ("configs/leanguard/fifo_pfc.toml", 84, 30_192),
            (
                "configs/benchmarks/evaluation/e5_legacy_k4_loss.toml",
                554,
                166_920,
            ),
            ("configs/p16/rail_mini_roce.toml", 1_699, 430_088),
        ],
        (true, false) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 87_920_u64),
            ("configs/leanguard/fifo_pfc.toml", 146, 34_704),
            (
                "configs/benchmarks/evaluation/e5_legacy_k4_loss.toml",
                554,
                165_896,
            ),
            ("configs/p16/rail_mini_roce.toml", 1_699, 429_576),
        ],
        (true, true) => [
            ("configs/leanguard/tcp_reno.toml", 302_u64, 88_240_u64),
            ("configs/leanguard/fifo_pfc.toml", 146, 34_960),
            (
                "configs/benchmarks/evaluation/e5_legacy_k4_loss.toml",
                554,
                166_920,
            ),
            ("configs/p16/rail_mini_roce.toml", 1_699, 430_088),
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
    // Pinned at `598e66ab` (Summary and Full, Scalar oracle).
    let pins: [(&str, Fingerprint, Fingerprint); 15] = [
        (
            "configs/leanguard/tcp_reno.toml",
            (28_886, 0x0b85_deb1_df13_cb1f),
            (1_366_179, 0xa066_2588_b59c_4444),
        ),
        (
            "configs/leanguard/tcp_cubic.toml",
            (34_707, 0x0bd7_282f_18c7_0b15),
            (1_458_847, 0x079e_6a5a_7b93_6b3e),
        ),
        (
            "configs/leanguard/pfc_switch.toml",
            (32_863, 0x40cb_6035_9609_bc64),
            (391_794, 0xbb02_ceaf_4c04_749d),
        ),
        (
            "configs/leanguard/sched_drr.toml",
            (13_954, 0x5348_496c_5504_9470),
            (97_897, 0x2c10_d7ae_9cca_eac2),
        ),
        (
            "configs/leanguard/sched_wrr.toml",
            (13_924, 0x8a82_8653_b9b1_2bae),
            (97_251, 0x4d89_8241_ab2a_ef14),
        ),
        (
            "configs/leanguard/sched_wfq.toml",
            (19_530, 0xa864_8b3e_a7c9_8526),
            (328_600, 0x3802_1a75_aacb_02e3),
        ),
        (
            "configs/leanguard/wfq_pfc.toml",
            (47_879, 0x9f08_70cd_c554_25fc),
            (1_133_453, 0x46b8_8481_3955_01e5),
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
        (
            "configs/benchmarks/evaluation/e5_legacy_k4_loss.toml",
            (97_352, 0x991e_e784_2613_06ac),
            (1_928_636, 0x1803_ce6c_9edf_8ef9),
        ),
        (
            "configs/p16/rail_mini_roce.toml",
            (663_358, 0xe751_9b33_3b17_eb1b),
            (28_355_971, 0xb932_6699_1852_e044),
        ),
        (
            "configs/p15/roce_gbn_lossy.toml",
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
