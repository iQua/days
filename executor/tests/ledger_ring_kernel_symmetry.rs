//! Check both device TCP kernels without requiring a GPU. Normalize language differences
//! in the ledger and DCTCP functions and require character-for-character equality.
//!
//! The source checks also rule out linear scans and compaction, even behind a guard.

/// Ledger ring functions in source order.
const LEDGER_FUNCTIONS: [&str; 5] = [
    "tcp_ledger_slot",
    "tcp_ledger_lower_bound",
    "tcp_ledger_find",
    "tcp_ledger_insert",
    "tcp_ledger_acknowledge",
];

const METAL: &str = include_str!("../src/metal_kernels.metal");
const CUDA: &str = include_str!("../src/cuda_kernels.cu");

/// Extracts one function definition, brace-balanced, from a kernel source.
fn extract(kernel: &str, declaration_prefixes: &[&str], name: &str) -> String {
    let mut lines = kernel.lines().peekable();
    while let Some(line) = lines.next() {
        let declares = declaration_prefixes
            .iter()
            .any(|prefix| line.starts_with(prefix))
            && (line.contains(&format!("{name}("))
                || line.trim_end().ends_with(&format!("{name}(")));
        if !declares {
            continue;
        }
        let mut body = vec![line.to_string()];
        let mut depth = line.matches('{').count() as isize - line.matches('}').count() as isize;
        let mut opened = line.contains('{');
        while !(opened && depth == 0) {
            let next = lines
                .next()
                .unwrap_or_else(|| panic!("{name} definition is unterminated"));
            depth += next.matches('{').count() as isize - next.matches('}').count() as isize;
            opened |= next.contains('{');
            body.push(next.to_string());
        }
        return body.join("\n");
    }
    panic!("{name} is not defined in this kernel source");
}

/// Erases the Metal/CUDA spelling differences so only semantics remain.
fn normalize(source: &str) -> String {
    let mut text = source.replace("__device__ __forceinline__ ", "");
    for (from, to) in [
        ("inline ulong ", "ulong "),
        ("inline bool ", "bool "),
        ("const device ulong *", "const ulong *"),
        ("device ulong *", "ulong *"),
        ("const thread ulong *", "const ulong *"),
        ("thread ulong &", "ulong &"),
        ("thread ulong *", "ulong *"),
    ] {
        text = text.replace(from, to);
    }
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn the_metal_and_cuda_ledger_kernels_are_transliterations_of_each_other() {
    // The partitioned CUDA module packs ledger metadata by source ownership. For whole plans
    // the address remains the global flow ID, just as it is in Metal.
    assert!(CUDA.contains("#else\n#define SOURCE_FLOW_ROW(flow, params) flow\n"));
    for name in LEDGER_FUNCTIONS {
        let metal = normalize(&extract(METAL, &["inline ulong ", "inline bool "], name));
        let cuda = normalize(&extract(
            CUDA,
            &[
                "__device__ __forceinline__ ulong ",
                "__device__ __forceinline__ bool ",
            ],
            name,
        ))
        .replace(
            "params[P_TCP_LEDGER_META_OFFSET] + SOURCE_FLOW_ROW(flow, params) * TCP_LEDGER_META_WORDS",
            "params[P_TCP_LEDGER_META_OFFSET] + flow * TCP_LEDGER_META_WORDS",
        );
        assert_eq!(
            metal, cuda,
            "{name} must be identical across the Metal and CUDA kernels once the language \
             spelling is erased; the Apple suite is the only backend that executes it locally"
        );
    }
}

#[test]
fn dctcp_observation_and_reduction_match_in_both_kernels() {
    let name = "dctcp_observe";
    let metal = normalize(&extract(METAL, &["inline bool "], name));
    let cuda = normalize(&extract(CUDA, &["__device__ __forceinline__ bool "], name))
        .replace("__umul64hi(", "mulhi(");
    assert_eq!(metal, cuda);
}

#[test]
fn both_kernels_declare_the_six_word_ring_metadata_row() {
    assert!(METAL.contains("constant uint TCP_LEDGER_META_WORDS = 6;"));
    assert!(METAL.contains("constant uint TCP_LEDGER_META_HEAD = 4;"));
    assert!(METAL.contains("constant uint TCP_LEDGER_META_HIGH_WATER = 5;"));
    assert!(CUDA.contains("constexpr uint TCP_LEDGER_META_WORDS = 6;"));
    assert!(CUDA.contains("constexpr uint TCP_LEDGER_META_HEAD = 4;"));
    assert!(CUDA.contains("constexpr uint TCP_LEDGER_META_HIGH_WATER = 5;"));
}

#[test]
fn the_acknowledge_compaction_loop_is_deleted_not_gated() {
    // The pre-ring acknowledge copied every surviving record down to index 0. That loop is the
    // O(n) cost the ring exists to remove, so it must be absent from the source rather than
    // skipped at runtime.
    for (backend, kernel) in [("Metal", METAL), ("CUDA", CUDA)] {
        let acknowledge = extract(
            kernel,
            &["inline bool ", "__device__ __forceinline__ bool "],
            "tcp_ledger_acknowledge",
        );
        assert!(
            !acknowledge.contains("(keep + index)"),
            "{backend} acknowledge must not compact the surviving records"
        );
        assert!(
            acknowledge.contains("TCP_LEDGER_META_HEAD] = advanced"),
            "{backend} acknowledge must advance the ring head instead"
        );
        // Prefix removal walks only the records it removes; the sole surviving record access is
        // the partial-ACK boundary re-key, which reads the size and sequence and writes them back.
        assert_eq!(
            acknowledge.matches("tcp_state[first + ").count(),
            4,
            "{backend} acknowledge must touch only the partial-ACK boundary record"
        );
    }
}

#[test]
fn the_high_water_word_has_exactly_one_writer_in_each_kernel() {
    // Determinism of the fault payload rests on this: the high-water mark is a max over a
    // deterministic execution, raised only where `count` itself is raised.
    for (backend, kernel) in [("Metal", METAL), ("CUDA", CUDA)] {
        let writes = kernel
            .matches("tcp_state[meta + TCP_LEDGER_META_HIGH_WATER] =")
            .count();
        assert_eq!(
            writes, 1,
            "{backend} must raise the ledger high-water at exactly one site"
        );
        let insert = extract(
            kernel,
            &["inline bool ", "__device__ __forceinline__ bool "],
            "tcp_ledger_insert",
        );
        assert!(
            insert.contains("tcp_state[meta + TCP_LEDGER_META_HIGH_WATER] ="),
            "{backend}'s single high-water writer must be the insert path"
        );
    }
}

#[test]
fn the_ring_head_word_has_exactly_two_writers_in_each_kernel() {
    // The head locates logical index zero. A prefix insert retreats it by one and prefix
    // removal advances it past the acknowledged records. A third writer could rotate the
    // decoded sequence while preserving `count`, `high_water` and every record byte.
    // Check the number of writers independently since both kernels could share the bug.
    for (backend, kernel) in [("Metal", METAL), ("CUDA", CUDA)] {
        let writes = kernel
            .matches("tcp_state[meta + TCP_LEDGER_META_HEAD] =")
            .count();
        assert_eq!(
            writes, 2,
            "{backend} must write the ledger ring head only on prefix insertion and removal"
        );
        let insert = extract(
            kernel,
            &["inline bool ", "__device__ __forceinline__ bool "],
            "tcp_ledger_insert",
        );
        assert_eq!(
            insert
                .matches("tcp_state[meta + TCP_LEDGER_META_HEAD] =")
                .count(),
            1,
            "{backend}'s insert path must write the head only for a prefix insert"
        );
        assert!(
            insert.contains("TCP_LEDGER_META_HEAD] = retreated"),
            "{backend}'s prefix insert must retreat the ring head"
        );
        let acknowledge = extract(
            kernel,
            &["inline bool ", "__device__ __forceinline__ bool "],
            "tcp_ledger_acknowledge",
        );
        assert_eq!(
            acknowledge
                .matches("tcp_state[meta + TCP_LEDGER_META_HEAD] =")
                .count(),
            1,
            "{backend}'s ACK path must write the head only for prefix removal"
        );
        assert!(
            acknowledge.contains("TCP_LEDGER_META_HEAD] = advanced"),
            "{backend}'s prefix removal must advance the ring head"
        );
    }
}

#[test]
fn neither_kernel_retains_a_linear_ledger_scan() {
    // Both the find scan and the insert-position scan became a binary search over the ring window.
    for (backend, kernel) in [("Metal", METAL), ("CUDA", CUDA)] {
        for name in ["tcp_ledger_find", "tcp_ledger_insert"] {
            let function = extract(
                kernel,
                &["inline bool ", "__device__ __forceinline__ bool "],
                name,
            );
            assert!(
                function.contains("tcp_ledger_lower_bound("),
                "{backend} {name} must locate a sequence by binary search"
            );
            assert!(
                !function.contains("for (ulong index = 0; index < count; ++index)"),
                "{backend} {name} must not walk the ledger linearly"
            );
        }
    }
}
