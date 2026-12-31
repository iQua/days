//! Only Summary plans with streams and no side table of HPCC, SACK or Falcon can skip
//! the finalize sweep. Full observations need cumulative log totals and
//! heap or side-table merge can still report an LP error.
//! Every plan must publish round completion before the next horizon.

use days_executor::device_sizing::finalize_sweep_required;

#[path = "support/kernel_span.rs"]
mod kernel_span;

use kernel_span::{CUDA_MARKER, METAL_MARKER, kernel_body};

const CUDA_KERNELS: &str = include_str!("../src/cuda_kernels.cu");
const METAL_KERNELS: &str = include_str!("../src/metal_kernels.metal");
const CUDA_BACKEND: &str = include_str!("../src/cuda.rs");
const METAL_BACKEND: &str = include_str!("../src/metal.rs");

fn cuda_kernel(entry: &str) -> &'static str {
    kernel_body(CUDA_KERNELS, CUDA_MARKER, entry)
}

fn metal_kernel(entry: &str) -> &'static str {
    kernel_body(METAL_KERNELS, METAL_MARKER, entry)
}

#[test]
fn only_streams_summary_omits_the_finalize_sweep() {
    assert!(!finalize_sweep_required(false, true));
    assert!(
        finalize_sweep_required(true, true),
        "Full observations retain cumulative whole-LP totals even with streams",
    );
    assert!(
        finalize_sweep_required(false, false),
        "legacy Summary merge can still write an LP error",
    );
    assert!(finalize_sweep_required(true, false));

    for (backend, source) in [("CUDA", CUDA_BACKEND), ("Metal", METAL_BACKEND)] {
        assert!(
            source.contains("let finalize_sweep_required = hpcc_offset.is_some()")
                && source.contains("crate::device_sizing::finalize_sweep_required(")
                && source.contains("plan.params[8] != 0")
                && source.contains("plan.params[14] != 0"),
            "{backend} must derive the finalize policy from the lowered Full and streams words",
        );
    }
    // Both backends decide which dispatches to omit from the lowered plan.
    assert_eq!(
        CUDA_BACKEND
            .matches("buffers.finalize_sweep_required,\n                        staged_exchange_required,")
            .count(),
        1,
        "CUDA production encoding must apply the lowered-plan policy directly",
    );
    assert!(
        CUDA_BACKEND.contains(
            "FINALIZE_SWEEP_KERNEL_INDEX | FINALIZE_KERNEL_INDEX => finalize_sweep_required,"
        ),
        "CUDA must apply the finalize policy to both final launches",
    );
    assert_eq!(
        METAL_BACKEND
            .matches("kernel.encoded(buffers.finalize_sweep_required, staged_exchange_required)")
            .count(),
        1,
        "Metal ordinary encoding must apply the lowered-plan policy directly",
    );
    assert!(
        METAL_BACKEND.contains("Self::FinalControlSweep => finalize_sweep_required,"),
        "Metal must apply the finalize policy to the finalize-sweep dispatch",
    );
    // Summary streams without a side table complete in control. A stale permit would merge
    // a second time when a later attempt stops or the drain needs another launch.
    let control = cuda_kernel("days_round_control");
    let (entry, decision) = control.split_once("control[C_MERGE] = 0;").unwrap();
    assert!(!entry.contains("return;"));
    let (errors, success) = decision.split_once("control[C_MERGE] = 1;").unwrap();
    assert!(errors.contains("control[C_RELAUNCHES] += 1;"));
    assert!(success.contains(
        "!DAYS_HPCC && !DAYS_SACK && !DAYS_FALCON && params[P_STREAMS_ENABLED] != 0 && params[P_FULL_OBSERVATIONS] == 0"
    ));
    assert!(success.contains("control[C_CONTINUATION] = 2;"));
    assert!(include_str!("../src/cuda_exchange_merge_body.inc").contains("control[C_MERGE] == 0"));

    let metal = metal_kernel("days_round_finalize");
    assert!(metal.contains("P_FULL_OBSERVATIONS"));
    assert!(metal.contains("#if DAYS_SACK || DAYS_FALCON\n    fast = false;\n#endif"));
    assert!(
        metal.find("params[P_STREAMS_ENABLED]").unwrap()
            < metal.find("load_round_partial(").unwrap()
    );
    for finish in [success, cuda_kernel("days_round_finalize"), metal] {
        assert!(finish.contains("control[C_CONTINUATION] = 0"));
        assert!(finish.contains("control[C_ROUNDS] += 1"));
    }
}
