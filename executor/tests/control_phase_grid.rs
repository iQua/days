//! Check how CUDA and Metal split round control across dispatches.
//!
//! Each multi-block reduction starts with a full-grid sweep. Each block publishes its own
//! partial result, then a single block combines those results in a separate dispatch.
//! CUDA stream ordering and Metal `MTLDispatchType::Serial` make the writes visible to
//! the combine. This also publishes the worklist from the horizon to the drain.
//!
//! A last-arrival ticket within a dispatch cannot by itself guarantee that the winning
//! block sees all partials. In particular, `volatile device ulong *` does not provide
//! that ordering. Keep cross-block communication at the dispatch boundary.
//!
//! These source checks cover launch geometry and synchronization. The frozen anchors,
//! four-backend comparisons and `k32_byte_policy_strict_run_is_retry_free` in
//! `tests/queue_byte_capacity.rs` check device results.

use days_executor::device_sizing::{
    ROUND_SCRATCH_CACHE_WORDS, round_compaction_count_words, round_scratch_words,
};

#[path = "support/kernel_span.rs"]
mod kernel_span;

use kernel_span::{CUDA_MARKER, METAL_MARKER, kernel_body};

const CUDA_KERNELS: &str = include_str!("../src/cuda_kernels.cu");
const METAL_KERNELS: &str = include_str!("../src/metal_kernels.metal");
const CUDA_BACKEND: &str = include_str!("../src/cuda.rs");
const METAL_BACKEND: &str = include_str!("../src/metal.rs");
const DEVICE_SIZING: &str = include_str!("../src/device_sizing.rs");

/// Pin the control sweep width independently of the host and kernel declarations.
const CONTROL_SWEEP_BLOCKS: usize = 128;
/// Scratch words reserved for each sweep block.
const ROUND_SCRATCH_PARTIAL_WORDS: usize = 8;

fn cuda_kernel(entry: &str) -> &'static str {
    kernel_body(CUDA_KERNELS, CUDA_MARKER, entry)
}

fn metal_kernel(entry: &str) -> &'static str {
    kernel_body(METAL_KERNELS, METAL_MARKER, entry)
}

/// The contents of a `const NAME: [...] = [ … ];` array literal in a Rust source, as raw text.
fn const_array<'a>(source: &'a str, name: &str) -> &'a str {
    let declaration = format!("const {name}: [");
    let start = source
        .find(&declaration)
        .unwrap_or_else(|| panic!("`{name}` must be declared in the backend source"));
    let rest = &source[start..];
    let open = rest
        .find("= [")
        .unwrap_or_else(|| panic!("`{name}` must be an array literal"));
    let body = &rest[open + "= [".len()..];
    let close = body
        .find("];")
        .unwrap_or_else(|| panic!("`{name}`'s array literal must be closed"));
    &body[..close]
}

/// The `usize` elements of a `const NAME: [usize; N] = [...]` array.
fn const_indices(source: &str, name: &str) -> Vec<usize> {
    const_array(source, name)
        .split(',')
        .filter_map(|element| element.trim().parse::<usize>().ok())
        .collect()
}

/// The double-quoted elements of a `const NAME: [&str; N] = [...]` array, in order.
fn const_strings(source: &str, name: &str) -> Vec<String> {
    let mut values = Vec::new();
    let mut rest = const_array(source, name);
    while let Some(open) = rest.find('"') {
        rest = &rest[open + 1..];
        let Some(close) = rest.find('"') else { break };
        values.push(rest[..close].to_string());
        rest = &rest[close + 1..];
    }
    values
}

/// Every `(kernel, geometry)` pair of Metal's `ATTEMPT_DISPATCHES`, in encode order, read out of
/// the backend source rather than out of the backend's own unit tests.
fn metal_dispatch_geometry() -> Vec<(String, String)> {
    let table = const_array(METAL_BACKEND, "ATTEMPT_DISPATCHES");
    let mut pairs = Vec::new();
    let mut rest = table;
    while let Some(offset) = rest.find("AttemptKernel::") {
        rest = &rest[offset + "AttemptKernel::".len()..];
        let kernel: String = rest
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        let Some(geometry_at) = rest.find("DispatchGeometry::") else {
            break;
        };
        let after = &rest[geometry_at + "DispatchGeometry::".len()..];
        let geometry: String = after
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        pairs.push((kernel, geometry));
    }
    pairs
}

/// Every `(backend, sweep body, combine body)` triple for one phase.
fn phase(sweep: &str, combine: &str) -> [(&'static str, &'static str, &'static str); 2] {
    [
        ("CUDA", cuda_kernel(sweep), cuda_kernel(combine)),
        ("Metal", metal_kernel(sweep), metal_kernel(combine)),
    ]
}

/// Does this kernel body assign to a `control[...]` word?
///
/// The sweeps are allowed to *read* control — they replay their phase's guard — but a sweep that
/// wrote a control word would make the combine's identical guard unsound, because the guard is the
/// one thing that must evaluate the same in both dispatches.
fn writes_control(body: &str) -> bool {
    let mut rest = body;
    while let Some(open) = rest.find("control[") {
        rest = &rest[open + "control[".len()..];
        let Some(close) = rest.find(']') else {
            return false;
        };
        let after = rest[close + 1..].trim_start();
        if let Some(tail) = after.strip_prefix('=') {
            if !tail.starts_with('=') {
                return true;
            }
        }
    }
    false
}

/// Both backends reset in the sweep and compact in a single ordered pass over tiles.
#[test]
fn reset_precedes_stable_worklist_compaction() {
    for (backend, reset, prepare) in [
        (
            "CUDA",
            cuda_kernel("days_horizon_sweep"),
            kernel_span::cuda_compaction(CUDA_KERNELS),
        ),
        (
            "Metal",
            metal_kernel("days_horizon_sweep"),
            metal_kernel("days_horizon"),
        ),
    ] {
        assert!(
            reset.contains("L_ERROR_DEMAND] = 0"),
            "{backend} reset owns the per-LP error reset",
        );
        assert!(
            reset.contains("remote_meta["),
            "{backend} reset owns the per-LP remote-count reset",
        );
        assert!(
            reset.contains("CHANNEL_BATCH_WORDS"),
            "{backend} reset owns the per-channel batch reset",
        );
        assert!(
            !writes_control(reset),
            "{backend} reset must not write a control word",
        );
        let compaction = if backend == "CUDA" {
            assert!(reset.contains("lp_state[state + L_FINISHED] = 0"));
            assert!(prepare.contains("constexpr uint nodes_per_thread = 8;"));
            assert!(prepare.contains("tile_size = 1024 * nodes_per_thread"));
            assert!(prepare.contains("base += tile_size"));
            assert!(prepare.contains("load_fel_root(roots, OWNED_LP(index)) < limit"));
            assert!(prepare.contains("beyond_max ? 1 : horizon_lo"));
            assert!(prepare.contains("counts[(base / tile_size) % 2]"));
            assert!(prepare.contains("tile[warp] = warp_count"));
            assert!(prepare.contains("total + prefix"));
            assert!(prepare.contains("write < capacity"));
            assert!(prepare.contains("worklist[write] = OWNED_LP(first + 32 * i)"));
            assert!(prepare.contains("control[C_ERROR_DEMAND] = total"));
            assert_eq!(prepare.matches("__syncthreads()").count(), 1);
            prepare
        } else {
            assert!(reset.contains("lp_state[state + L_FINISHED] = 0"));
            let (publish, scan) = prepare
                .split_once(
                    "threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup)",
                )
                .expect("every lane sees the new horizon before compaction");
            for guard in ["C_ERROR", "C_DONE", "C_CONTINUATION", "C_ROUNDS"] {
                assert!(reset.contains(&format!("control[{guard}]")));
                assert!(publish.contains(&format!("control[{guard}]")));
                assert!(!publish.contains(&format!("control[{guard}] = ")));
            }
            assert!(publish.contains("control[C_HORIZON_LO] = horizon_lo"));
            assert!(scan.contains("constexpr uint nodes_per_lane = 8;"));
            assert!(scan.contains("tile_size = 1024 * nodes_per_lane"));
            assert!(scan.contains("base += tile_size"));
            assert!(scan.contains("simd_prefix_exclusive_sum(popcount(selected))"));
            assert!(scan.contains("counts[(base / tile_size) & 1]"));
            assert_eq!(scan.matches("threadgroup_barrier(").count(), 1);
            assert!(scan.contains("active + simd_sum(before) + rank"));
            assert!(scan.contains("write < params[P_WORKLIST_CAPACITY]"));
            assert!(scan.contains("worklist[write++] = node"));
            assert!(scan.contains("control[C_ERROR_DEMAND] = active"));
            scan
        };
        assert!(
            !compaction.contains("control[C_DONE] != 0")
                && !compaction.contains("control[C_CONTINUATION] != 0")
                && !compaction.contains("control[C_ROUNDS] >="),
            "{backend} compaction must not guard on control words it can publish",
        );
        assert!(
            !prepare.contains("L_ERROR_DEMAND] = 0"),
            "{backend} compaction no longer performs the Θ(N) reset",
        );
        assert!(
            !prepare.contains("CHANNEL_BATCH_WORDS"),
            "{backend} compaction no longer performs the Θ(C) reset",
        );
    }
    assert!(
        CUDA_BACKEND.contains("\"days_horizon_sweep\""),
        "the CUDA attempt DAG dispatches the sweep with reset",
    );
    assert!(
        METAL_BACKEND.contains("AttemptKernel::HorizonSweep"),
        "the Metal attempt DAG dispatches the sweep with reset",
    );
}

/// `days_horizon_sweep` scans the FEL roots and publishes a minimum and validity flag
/// per block. Only `days_horizon` combines those partials and sets the frontier and horizon.
#[test]
fn the_horizon_scan_runs_on_the_whole_grid() {
    for (backend, sweep, combine) in phase("days_horizon_sweep", "days_horizon") {
        assert_eq!(
            sweep.matches("fel_root_time(").count(),
            1,
            "{backend} `days_horizon_sweep` still evaluates the FEL root exactly once per node",
        );
        assert_eq!(
            sweep.matches("store_fel_root(").count(),
            1,
            "{backend} `days_horizon_sweep` must cache the FEL root for compaction",
        );
        assert!(
            sweep.contains("store_round_partial("),
            "{backend} `days_horizon_sweep` publishes one partial per block",
        );
        assert!(
            !writes_control(sweep),
            "{backend} `days_horizon_sweep` must not write a control word",
        );
        assert_eq!(
            combine.matches("fel_root_time(").count(),
            0,
            "{backend} `days_horizon` combines partials; it does not re-scan the FEL",
        );
        assert!(
            combine.contains("load_round_partial("),
            "{backend} `days_horizon` reads the partials the sweep published",
        );
    }
}

/// Each round-control block publishes only one error and one unfinished bit
/// per warp. The second reduction needs exactly one block-wide barrier.
#[test]
fn cuda_round_control_reductions_use_one_block_barrier() {
    assert!(CUDA_BACKEND.contains("const LANES: usize = 1_024;"));
    for name in ["days_round_control_sweep", "days_round_control"] {
        let body = cuda_kernel(name);
        assert_eq!(
            body.matches("__syncthreads()").count(),
            1,
            "{name} must synchronize only between warp reductions"
        );
        let (publish, combine) = body.split_once("__syncthreads()").unwrap();
        assert!(publish.contains("__shared__ ulong first_errors[32]"));
        assert!(publish.contains("__shared__ uint unfinished_lanes[32]"));
        for stage in [publish, combine] {
            assert!(stage.contains("reduce_round_control_warp(first_error, unfinished);"));
        }
    }
}

/// The first error is a minimum and the unfinished flag is a logical OR. Both reductions
/// give the same result for any partition of the active worklist.
#[test]
fn round_control_reduces_all_active_nodes_before_publishing() {
    {
        let backend = "CUDA";
        let sweep = cuda_kernel("days_round_control_sweep");
        let combine = cuda_kernel("days_round_control");
        assert!(
            sweep.contains("L_FINISHED") && sweep.contains("L_ERROR"),
            "{backend} `days_round_control_sweep` owns both scans",
        );
        assert!(
            sweep.contains("store_round_partial("),
            "{backend} `days_round_control_sweep` publishes one partial per block",
        );
        assert!(
            !writes_control(sweep),
            "{backend} `days_round_control_sweep` must not write a control word",
        );
        assert!(
            combine.contains("load_round_partial("),
            "{backend} `days_round_control` reads the partials the sweep published",
        );
    }
    let control = metal_kernel("days_round_control");
    let (scan, winner) = control.split_once("if (!reduce_control_group(").unwrap();
    assert!(scan.contains("L_FINISHED") && scan.contains("L_ERROR"));
    assert!(scan.contains("active += 1024"));
    assert!(!writes_control(scan));
    assert!(!control.contains("round_partial("));
    assert!(winner.contains("first_error, unfinished"));
    let fault = winner.find("if (first_error != NONE)").unwrap();
    let retry = winner.find("control[C_RELAUNCHES] += 1").unwrap();
    let exchange = winner.find("control[C_CONTINUATION] = 2").unwrap();
    assert!(fault < retry && retry < exchange);
}

/// The combine reads all 128 rows. A block with no input must overwrite both words
/// without entering the reduction, including when the previous round had an error.
#[test]
fn empty_cuda_control_blocks_publish_identities_before_the_first_barrier() {
    for (name, count, identity) in [
        ("days_horizon_sweep", "OWNED_LP_COUNT", "0"),
        ("days_round_control_sweep", "control[C_ACTIVE]", "NONE"),
    ] {
        let (before_barrier, _) = cuda_kernel(name).split_once("__syncthreads()").unwrap();
        let (guard, empty) = before_barrier
            .split_once(&format!("if (block_first >= {count}) {{"))
            .unwrap_or_else(|| panic!("{name} must skip the reduction for empty blocks"));
        let row = if name == "days_horizon_sweep" {
            assert!(guard.contains("uint row = blockIdx.x / 2;"));
            assert!(guard.contains("ulong block_first = ulong(row) * blockDim.x;"));
            assert!(guard.contains("ulong first = block_first + lane;"));
            assert!(guard.contains("ulong stride = ulong(gridDim.x / 2) * blockDim.x;"));
            "row"
        } else {
            assert!(guard.contains("ulong block_first = ulong(blockIdx.x) * ulong(blockDim.x);"));
            assert!(empty.contains("block_first + ulong(threadIdx.x)"));
            "blockIdx.x"
        };
        assert!(
            guard.contains("return;"),
            "{name} must honor the entry guard first"
        );
        let (stores, rest) = empty.split_once("return;").unwrap();
        assert!(stores.contains("if (lane == 0) {"));
        for (word, value) in [(0, identity), (1, "0")] {
            assert!(stores.contains(&format!(
                "store_round_partial(stream_state, params, {row}, {word}, {value});"
            )));
        }
        assert!(rest.contains("= first;"));
    }
}

/// The heap exchange assigns outbox positions in node order. Its prefix scan uses one
/// block of 1,024 lanes over contiguous chunks. Streams write directly into rings.
#[test]
fn the_exchange_prefix_is_the_legacy_node_ordered_scan() {
    for (backend, combine) in [
        ("CUDA", cuda_kernel("days_exchange_prefix")),
        ("Metal", metal_kernel("days_exchange_prefix")),
    ] {
        assert!(
            combine.contains("remote_meta[base + 2] = write"),
            "{backend} `days_exchange_prefix` keeps the legacy node-ordered prefix scan, which is \
             NOT partition-free and therefore does NOT move",
        );
        assert!(
            !combine.contains("load_round_partial(") && !combine.contains("P_STREAMS_ENABLED"),
            "{backend} `days_exchange_prefix` has no streams branch left",
        );
    }
    for (backend, source) in [("CUDA", CUDA_KERNELS), ("Metal", METAL_KERNELS)] {
        assert!(
            !source.contains("days_exchange_prefix_sweep"),
            "{backend} kernels no longer carry the streams prefix sweep",
        );
    }
}

/// `days_round_finalize` reduces a first-error `min` and three clamped observation-log totals with
/// their capacity flags. Seven words per block.
#[test]
fn the_round_finalize_scan_runs_on_the_whole_grid() {
    for (backend, sweep, combine) in phase("days_round_finalize_sweep", "days_round_finalize") {
        assert!(
            sweep.contains("P_FULL_OBSERVATIONS") && sweep.contains("observation_meta["),
            "{backend} `days_round_finalize_sweep` owns the observation-log totals",
        );
        assert!(
            sweep.contains("store_round_partial("),
            "{backend} `days_round_finalize_sweep` publishes one partial per block",
        );
        assert!(
            !writes_control(sweep),
            "{backend} `days_round_finalize_sweep` must not write a control word",
        );
        assert!(
            combine.contains("load_round_partial("),
            "{backend} `days_round_finalize` reads the partials the sweep published",
        );
    }
}

/// Each sweep block writes its own slot. Only the next dispatch reads the partials,
/// so a block never has to wait for a peer or publish a completion ticket.
#[test]
fn no_kernel_synchronizes_across_blocks_inside_a_dispatch() {
    for (backend, source) in [("CUDA", CUDA_KERNELS), ("Metal", METAL_KERNELS)] {
        for forbidden in [
            "atomic_",
            "atomicAdd(",
            "atomicExch(",
            "atomicInc(",
            "volatile ",
            "__threadfence",
            "memory_order",
        ] {
            assert_eq!(
                source.matches(forbidden).count(),
                0,
                "{backend} kernels must contain no `{forbidden}`: the only barrier this design \
                 uses is the dispatch boundary",
            );
        }
    }
    // The sweeps do not fence between groups. The horizon and control each use
    // a barrier within one group to order reads before a guard word can change.
    for sweep in ["days_horizon_sweep", "days_round_finalize_sweep"] {
        assert_eq!(
            metal_kernel(sweep).matches("mem_flags::mem_device").count(),
            0,
            "Metal `{sweep}` must not reach for a device-scope fence",
        );
    }
}

/// Both backends join reset and prepare with the two horizon launches and skip the
/// exchange prefix and scatter on streams.
#[test]
fn both_attempt_graphs_keep_their_dispatch_order() {
    assert!(
        METAL_BACKEND.contains("const ATTEMPT_DISPATCHES: [(AttemptKernel, DispatchGeometry); 9]"),
        "the Metal heap attempt has nine dispatches",
    );
    assert!(
        METAL_BACKEND.contains("DispatchGeometry::ControlSweep"),
        "the Metal backend has a full-grid control geometry",
    );
    let names = [
        "days_horizon_sweep",
        "days_horizon",
        "days_round_reset",
        "days_round_prepare",
        "days_round",
        "days_round_control_sweep",
        "days_round_control",
        "days_exchange_prefix",
        "days_exchange_scatter",
        "days_exchange_merge",
        "days_round_finalize_sweep",
        "days_round_finalize",
    ];
    let cuda = const_strings(CUDA_BACKEND, "KERNEL_NAMES");
    assert_eq!(cuda.len(), 10);
    assert_eq!(
        cuda,
        names
            .into_iter()
            .filter(|name| !matches!(*name, "days_round_reset" | "days_round_prepare"))
            .collect::<Vec<_>>(),
    );
    for name in names {
        assert_eq!(
            METAL_BACKEND.contains(&format!("\"{name}\"")),
            !matches!(
                name,
                "days_round_reset" | "days_round_prepare" | "days_round_control_sweep"
            ),
            "unexpected Metal pipeline selection for `{name}`",
        );
    }
}

/// Check every entry in both dispatch tables. Metal also votes in a single block.
/// `worklist_compaction.rs` checks the resulting worklist on the devices.
#[test]
fn every_attempt_dispatch_has_its_intended_geometry() {
    // The complete expected geometry of the attempt DAG, in encode order. `FixedControl` is one
    // threadgroup; `ControlSweep` is `CONTROL_SWEEP_BLOCKS` of them.
    const EXPECTED: [(&str, &str); 9] = [
        ("HorizonSweep", "ControlSweep"),
        ("Horizon", "FixedControl"),
        ("DrainExecute", "ActiveWorklist"),
        ("ContinuationControl", "FixedControl"),
        // The legacy node-ordered prefix still depends on its retained partition.
        ("ExchangePrefix", "FixedControl"),
        ("ExchangeScatter", "Parallel"),
        ("TargetMerge", "Parallel"),
        ("FinalControlSweep", "ControlSweep"),
        ("FinalControl", "FixedControl"),
    ];
    let observed = metal_dispatch_geometry();
    assert_eq!(
        observed.len(),
        EXPECTED.len(),
        "every Metal dispatch must have an expected geometry recorded here; saw {observed:?}",
    );
    for (index, ((kernel, geometry), (expected_kernel, expected_geometry))) in
        observed.iter().zip(EXPECTED).enumerate()
    {
        assert_eq!(
            (kernel.as_str(), geometry.as_str()),
            (expected_kernel, expected_geometry),
            "Metal dispatch {index} must be `{expected_kernel}` at `{expected_geometry}`",
        );
    }

    // CUDA classifies each entry in `KERNEL_NAMES` by membership in `SWEEP_KERNELS`
    // or `PARALLEL_KERNELS`. The remaining entries launch at `grid_dim: (1, 1, 1)`.
    let names = const_strings(CUDA_BACKEND, "KERNEL_NAMES");
    let sweeps = const_indices(CUDA_BACKEND, "SWEEP_KERNELS");
    let parallel = const_indices(CUDA_BACKEND, "PARALLEL_KERNELS");
    assert_eq!(names.len(), 10, "CUDA launch order {names:?}");
    for (kernel, expected) in [
        ("days_exchange_prefix", "FixedControl"),
        ("days_horizon_sweep", "ControlSweep"),
        ("days_round_control_sweep", "ControlSweep"),
        ("days_round_finalize_sweep", "ControlSweep"),
        ("days_horizon", "FixedControl"),
        ("days_round_control", "FixedControl"),
        ("days_round_finalize", "FixedControl"),
        ("days_round", "Parallel"),
        ("days_exchange_scatter", "Parallel"),
        ("days_exchange_merge", "Parallel"),
    ] {
        let index = names
            .iter()
            .position(|name| name == kernel)
            .unwrap_or_else(|| panic!("CUDA `KERNEL_NAMES` must contain `{kernel}`"));
        let geometry = if sweeps.contains(&index) {
            "ControlSweep"
        } else if parallel.contains(&index) {
            "Parallel"
        } else {
            "FixedControl"
        };
        assert_eq!(
            geometry, expected,
            "CUDA `{kernel}` (index {index}) must launch at `{expected}`",
        );
    }
    assert!(
        CUDA_BACKEND.contains("grid_dim: (1, 1, 1)"),
        "the width-1 CUDA control geometry must still exist for combines and the legacy scan",
    );
}

/// Scratch holds two root-cache words per LP, 128 eight-word partial rows, and one
/// count per possible compaction block. The widest grid has one LP per block.
/// Even an empty image needs a count for its single inactive block.
#[test]
fn sweep_partials_and_compaction_counts_are_sized_exactly() {
    assert_eq!(ROUND_SCRATCH_CACHE_WORDS, 2);
    assert!(
        DEVICE_SIZING.contains("CONTROL_SWEEP_BLOCKS: usize = 128"),
        "the host allocates for a 128-block sweep",
    );
    assert!(
        DEVICE_SIZING.contains("ROUND_SCRATCH_PARTIAL_WORDS: usize = 8"),
        "the host allocates eight words per sweep block",
    );
    let partials = CONTROL_SWEEP_BLOCKS * ROUND_SCRATCH_PARTIAL_WORDS;
    assert_eq!(round_compaction_count_words(0), 1);
    assert_eq!(round_compaction_count_words(1), 1);
    assert_eq!(round_compaction_count_words(49_152), 49_152);
    assert_eq!(round_scratch_words(0), Some(partials + 1));
    assert_eq!(round_scratch_words(1), Some(2 + partials + 1));
    // Open-loop k=32 fabric with 49,152 LPs.
    assert_eq!(round_scratch_words(49_152), Some(148_480));
    // Tripling the LP count triples the variable storage and keeps the 1,024 partial words.
    assert_eq!(round_scratch_words(147_456), Some(443_392));
    assert_eq!(round_scratch_words(usize::MAX), None);
    for (backend, source) in [("CUDA", CUDA_KERNELS), ("Metal", METAL_KERNELS)] {
        assert!(
            source.contains("CONTROL_SWEEP_BLOCKS = 128"),
            "{backend} kernels pin the same sweep width the host allocates for",
        );
        assert!(
            source.contains("ROUND_SCRATCH_PARTIAL_WORDS = 8"),
            "{backend} kernels pin the same partial stride the host allocates for",
        );
        assert!(
            !source.contains("round_scratch_compaction_counts"),
            "{backend} must not use the retired compaction counts",
        );
    }
    assert!(
        CUDA_BACKEND.contains("CONTROL_SWEEP_BLOCKS"),
        "the CUDA sweep grid is that constant",
    );
    assert!(
        METAL_BACKEND.contains("CONTROL_SWEEP_BLOCKS"),
        "the Metal sweep grid is that constant",
    );
}

/// The sweep exchanges warp winners. The combine broadcasts the final horizon directly.
#[test]
fn cuda_horizon_barriers_publish_the_reduction_and_worklist_inputs() {
    assert!(CUDA_BACKEND.contains("const LANES: usize = 1_024;"));
    for name in ["days_horizon_sweep", "days_horizon"] {
        let body = cuda_kernel(name);
        assert_eq!(
            body.matches("__syncthreads()").count(),
            1,
            "{name} reduction and broadcast barriers"
        );
        let (publish, combine) = body.split_once("__syncthreads()").unwrap();
        assert!(publish.contains("reduce_horizon_warp(minimum, valid);"));
        if name == "days_horizon" {
            assert!(publish.contains("if (lane < 32)"));
            assert!(publish.contains("first += 32"));
            assert!(publish.contains("uint block = first + lane;"));
            assert!(publish.contains("control[C_HORIZON_LO] = lo;"));
            assert!(publish.contains("control[C_HORIZON_HI] = hi;"));
            // All warps must read the entry guard before lane zero can change it.
            assert!(!publish.contains("control[C_DONE] = 1"));
            assert!(combine.contains("if (!enabled)"));
            assert!(combine.contains("control[C_DONE] = 1"));
            assert!(combine.contains("compact_active("));
        } else {
            assert!(publish.contains("__shared__ ulong minima[32]"));
            assert!(publish.contains("__shared__ uint validity[32]"));
            assert!(combine.contains("reduce_horizon_warp(minimum, valid);"));
        }
    }
}
