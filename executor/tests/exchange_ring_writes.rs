//! Check direct ring writes in the streams exchange kernels. A host model compares every
//! ring byte with the result of a staged scatter.

const CUDA: &str = include_str!("../src/cuda_kernels.cu");
const CUDA_MERGE: &str = include_str!("../src/cuda_exchange_merge_body.inc");
const METAL: &str = include_str!("../src/metal_kernels.metal");

const CHANNEL_EVENT_WORDS: usize = 11;

fn kernel_body<'a>(source: &'a str, start: &str, end: &str) -> &'a str {
    let start = source
        .find(start)
        .unwrap_or_else(|| panic!("missing kernel marker `{start}`"));
    let tail = &source[start..];
    let end = tail
        .find(end)
        .unwrap_or_else(|| panic!("missing kernel end marker `{end}`"));
    &tail[..end]
}

/// `body` without its `#ifdef DAYS_MERGE_AUDIT` ... `#endif` blocks: what a production build
/// compiles.
fn production(body: &str) -> String {
    let mut kept = String::new();
    let mut rest = body;
    while let Some(start) = rest.find("#ifdef DAYS_MERGE_AUDIT") {
        kept.push_str(&rest[..start]);
        let end = rest[start..]
            .find("#endif")
            .unwrap_or_else(|| panic!("an unterminated hooks block"));
        rest = &rest[start + end + "#endif".len()..];
    }
    kept.push_str(rest);
    kept
}

/// Keep literals intact so comment markers and directive names within them are ordinary text.
fn cpp_tokens(mut text: &str) -> impl Iterator<Item = &str> {
    std::iter::from_fn(move || {
        let first = text.chars().next()?;
        let len = if text.starts_with("//") {
            text.find('\n').unwrap_or(text.len())
        } else if let Some(comment) = text.strip_prefix("/*") {
            2 + comment.find("*/").expect("unterminated block comment") + 2
        } else if text.starts_with("%:") {
            2 // The C++ alternative spelling of the # token.
        } else if matches!(first, '"' | '\'') {
            let mut chars = text[1..].char_indices();
            loop {
                let (index, ch) = chars.next().expect("unterminated quoted literal");
                if ch == first {
                    break index + 2;
                }
                if ch == '\\' {
                    chars.next();
                }
            }
        } else {
            let word = text
                .find(|c: char| {
                    !(c.is_ascii_alphanumeric()
                        || c == '_'
                        || (first.is_ascii_digit() && c == '\''))
                })
                .unwrap_or(text.len());
            let (prefix, rest) = text.split_at(word);
            if matches!(prefix, "R" | "u8R" | "uR" | "UR" | "LR") && rest.starts_with('"') {
                let (delimiter, contents) =
                    rest[1..].split_once('(').expect("raw string delimiter");
                let close = format!("){delimiter}\"");
                let (_, after) = contents
                    .split_once(&close)
                    .expect("unterminated raw string");
                text.len() - after.len()
            } else {
                word.max(first.len_utf8())
            }
        };
        let (token, rest) = text.split_at(len);
        text = rest;
        Some(token)
    })
}

/// C++ splices physical lines before replacing each comment with one space. A line
/// comment leaves its terminating newline; a block comment may span physical lines.
fn uncommented_source(source: &str) -> String {
    let source = source.replace("\r\n", "\n").replace('\r', "\n");
    let mut spliced = String::with_capacity(source.len());
    for physical in source.split_inclusive('\n') {
        let continued = physical.strip_suffix('\n').and_then(|line| {
            line.trim_end_matches([' ', '\t', '\x0b', '\x0c'])
                .strip_suffix('\\')
        });
        spliced.push_str(continued.unwrap_or(physical));
    }
    let mut out = String::with_capacity(spliced.len());
    for token in cpp_tokens(&spliced) {
        if token.starts_with("//") || token.starts_with("/*") {
            out.push(' ');
        } else if token == "%:" {
            out.push('#');
        } else if token.len() > 1 && token.contains('\n') {
            // Keep a multiline literal on one scanner line, including its delimiters.
            out.push_str(&token.replace('\n', "\\n"));
        } else {
            out.push_str(token);
        }
    }
    out
}

fn hook_tokens(text: &str) -> Vec<&str> {
    cpp_tokens(text)
        .filter(|token| !token.trim().is_empty())
        .collect()
}

fn check_directive_positions(body: &str) {
    const DIRECTIVES: &[&str] = &[
        "if", "ifdef", "ifndef", "elif", "else", "endif", "define", "undef", "pragma",
    ];
    for line in body.lines().filter(|line| line.contains('#')) {
        let tokens = hook_tokens(line);
        for (index, pair) in tokens.windows(2).enumerate() {
            if pair[0] == "#" && DIRECTIVES.contains(&pair[1]) {
                assert_eq!(
                    index, 0,
                    "misplaced preprocessor directive in producer: {line}"
                );
            }
        }
    }
}

fn module_2_guard(line: &str) -> bool {
    line.trim_start().starts_with('#')
        && hook_tokens(line) == ["#", "if", "DAYS_ROUND_MODULE", "=", "=", "2"]
}

/// Check all partition-only code in the streams branch and return its shared source.
fn check_cuda_bitmap_hook(streams: &str) -> String {
    const FIRST_APPEND: &str = "if (written == 0) {
        ulong bit = remote_meta[params[P_NODE_COUNT] * META_WORDS + channel];
        if (bit != NONE) {
            atomicOr(reinterpret_cast<unsigned long long *>(remote_meta + bit / 64),
                     1ull << (bit % 64));
        }
    }";
    let mut shared = String::new();
    let mut found_hook = false;
    let mut lines = streams.split_inclusive('\n');
    while let Some(line) = lines.next() {
        if !module_2_guard(line) {
            assert!(
                !(line.trim_start().starts_with('#') && line.contains("DAYS_ROUND_MODULE")),
                "unexpected producer module guard"
            );
            shared.push_str(line);
            continue;
        }
        let mut block = String::new();
        loop {
            let line = lines.next().expect("unterminated module-2 producer block");
            if line.trim_start().starts_with('#') && hook_tokens(line) == ["#", "endif"] {
                break;
            }
            block.push_str(line);
        }
        let tokens = hook_tokens(&block);
        if !tokens.is_empty() {
            assert_eq!(
                tokens,
                hook_tokens(FIRST_APPEND),
                "unexpected module-2 producer code"
            );
            assert!(!found_hook, "duplicate first-append bitmap hook");
            assert!(
                shared
                    .trim_end()
                    .ends_with("stream_state[batch] = written + 1;"),
                "publish the touched-channel bit after the successful append"
            );
            found_hook = true;
        }
    }
    assert!(found_hook, "missing first-append bitmap hook");
    shared
}

/// The producer path writes the ring with plain stores: one writer per batch word (the channel's
/// unique producer LP), no atomics or fences, and the slot from the reset's snapshot with one
/// conditional subtraction instead of a 64-bit modulo on the round kernel's hot path.
#[test]
fn producers_write_their_rings_without_atomics_or_a_modulo() {
    for (backend, source, start, end) in [
        (
            "CUDA",
            CUDA,
            "\n__device__ __forceinline__ bool append_remote(",
            "\n__device__ __forceinline__ bool build_child(",
        ),
        (
            "Metal",
            METAL,
            "\ninline bool append_remote(",
            "\ninline bool emit_child(",
        ),
    ] {
        let source = uncommented_source(source);
        let body = kernel_body(&source, start, end);
        check_directive_positions(body);
        let streams = kernel_body(
            body,
            "\n    if (params[P_STREAMS_ENABLED] != 0) {",
            "\n    ulong base = node * META_WORDS;",
        );
        let shared = (backend == "CUDA").then(|| {
            assert_eq!(
                body.lines().filter(|line| module_2_guard(line)).count(),
                streams.lines().filter(|line| module_2_guard(line)).count(),
                "partition-only producer code belongs in the streams branch"
            );
            check_cuda_bitmap_hook(streams)
        });
        let streams = production(shared.as_deref().unwrap_or(streams));
        if backend == "CUDA" {
            assert!(streams.contains("if (written == 0 && receiver != 0)"));
            assert!(streams.contains("stream_state[receiver] = channel | CHANNEL_READY;"));
            assert!(streams.contains("record[E_TIME] <= stream_state[order_limit(params)]"));
        }
        for fragment in [
            "ulong tail = stream_state[batch + 1];",
            "ulong pending = stream_state[batch + 2];",
            "if (written >= capacity - pending) {",
            "ARENA_CHANNEL_INBOX,\n                channel,",
            "ulong slot = tail + written;",
            "if (slot >= capacity) {\n            slot -= capacity;",
            "encode_channel_record(record, stream_records + word);",
            "stream_state[batch] = written + 1;",
        ] {
            assert!(
                streams.contains(fragment),
                "{backend} producer must contain `{fragment}`"
            );
        }
        for forbidden in [
            "atomic",
            "volatile",
            "threadfence",
            "memory_order",
            "remote_staging",
            "remote_meta",
            "% max(",
        ] {
            assert!(
                !streams.contains(forbidden),
                "{backend} producer must not contain `{forbidden}`"
            );
        }
    }
}

/// The round-start snapshot: `tail0 = (head + count) mod capacity` and `count0 = count`, taken by
/// the reset before any processing attempt of the round.
#[test]
fn the_reset_snapshots_each_channel_tail_and_count() {
    for (backend, source, start, end) in [
        (
            "CUDA",
            CUDA,
            "extern \"C\" __global__ void days_horizon_sweep(",
            "extern \"C\" __global__ void days_horizon(",
        ),
        (
            "Metal",
            METAL,
            "kernel void days_horizon_sweep(",
            "kernel void days_horizon(",
        ),
    ] {
        let body = production(kernel_body(source, start, end));
        for fragment in [
            "stream_state[batch] = 0;",
            if backend == "Metal" {
                "stream_state[batch + 1] = tail < capacity ? tail : tail - capacity;"
            } else {
                "stream_state[batch + 1] = ring_slot(
                stream_state[stream_base + 2], count, stream_state[stream_base + 1]
            );"
            },
            "stream_state[batch + 2] = count;",
            if backend == "CUDA" {
                "stream_state[params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS + 3] = slot;"
            } else {
                "ulong tail = stream_state[stream_base + 2] + count;"
            },
        ] {
            assert!(
                body.contains(fragment),
                "{backend} reset must contain `{fragment}`"
            );
        }
    }
    let horizon = production(kernel_body(
        METAL,
        "kernel void days_horizon(",
        "kernel void days_round(",
    ));
    assert!(horizon.contains("store_round_partial(stream_state, params, 0, 7,"));
    assert!(horizon.contains("horizon_hi != 0 ? NONE : horizon_lo - min(horizon_lo, 1ul)"));
    assert!(METAL.contains(
        "written == 0 && record[E_TIME] <= stream_state[round_scratch_partials(params) + 7]"
    ));
}

/// The streams exchange merge maintains the active list incrementally. It reads only inbound
/// channels in the LP's declared prefix before the service stream. It publishes each channel's
/// round with `count += b` and appends an entry if the channel was empty. Only the hooks audit
/// may scan every declared stream. That scan includes one generator stream per sourced flow,
/// which can reach 14,443 per host.
#[test]
fn merge_publishes_the_inbound_channel_prefix() {
    for (backend, body) in [
        (
            "CUDA",
            kernel_body(
                CUDA_MERGE,
                "ulong target =",
                "    ulong inbound_base = ulong(target) * INBOUND_META_WORDS;",
            ),
        ),
        (
            "Metal",
            kernel_body(
                METAL,
                "kernel void days_exchange_merge",
                "    ulong inbound_base = ulong(target) * INBOUND_META_WORDS;",
            ),
        ),
    ] {
        let production = production(body)
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        if backend == "CUDA" {
            assert!(production.contains("ulong(blockIdx.x) * blockDim.y + threadIdx.y"));
            assert!(production.contains("uint width = blockDim.x;"));
            assert!(production.contains("uint part = threadIdx.x;"));
            assert!(production.contains("base = declared; base < end; base += width"));
            assert!(production.contains("ulong slot = base + part;"));
            assert_eq!(
                production
                    .matches("slot < end ? stream_state[slot] : 0")
                    .count(),
                1
            );
            assert!(production.contains("ulong stream = marked & ~CHANNEL_READY;"));
            let (scan, publish) = production.split_once("if (marked != stream)").unwrap();
            assert!(!scan.contains("P_CHANNEL_BATCH_OFFSET"));
            assert!(publish.contains("stream_state[slot] = stream;"));
            assert!(publish.contains("append = count == 0;"));
            assert!(publish.contains("__ballot_sync(mask, append) & mask"));
            assert!(publish.contains("rank = __popc(heads & ((1u << lane) - 1))"));
            assert!(publish.contains("(active_count + rank) * ACTIVE_STREAM_ENTRY_WORDS"));
            assert!(publish.contains("active_count += __popc(heads);"));
            let (writes, commit) = publish.split_once("__syncwarp(mask)").unwrap();
            assert!(writes.contains("stream_state[entry] = stream;"));
            assert!(commit.contains("if (part != 0) { return; }"));
            assert!(commit.contains("stream_state[meta + 3] = active_count;"));
        } else {
            assert!(production.contains("if (stream >= params[P_SERVICE_STREAM_BASE]) { break;"));
            assert!(production.contains("if (written == 0) { continue;"));
            assert!(production.contains("if (count == 0) {"));
        }
        for fragment in [
            "ulong active_count = stream_state[meta + 3];",
            "params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS",
            "stream_state[stream_base + 3] = count + written;",
        ] {
            assert!(
                production.contains(fragment),
                "{backend} streams merge must contain `{fragment}`"
            );
        }
        for forbidden in ["ulong active_count = 0;", "atomic", "fel_records["] {
            assert!(
                !production.contains(forbidden),
                "{backend} streams merge must not contain `{forbidden}`"
            );
        }
    }
}

#[test]
fn cuda_captures_the_tracked_merge_only_when_final_ring_capacities_clip() {
    const HOST: &str = include_str!("../src/cuda.rs");
    const PARTITION: &str = include_str!("../src/cuda/partitioned.rs");
    let eager_names = kernel_body(HOST, "const KERNEL_NAMES:", "\n];");
    let eager = kernel_body(HOST, "    fn load_from(", "\n    }");
    let merge_index = eager_names
        .lines()
        .skip(1)
        .position(|name| name.trim() == "\"days_exchange_merge\",")
        .expect("default DAG includes the original merge");
    assert!(HOST.contains(&format!(
        "const EXCHANGE_MERGE_KERNEL_INDEX: usize = {merge_index};"
    )));
    assert!(eager.contains("let name = round_kernel_name(index, build, false);"));
    assert!(!eager_names.contains("days_exchange_merge_tracked"));
    assert!(!eager.contains("TRACKED_MERGE_KERNEL_NAME"));

    let selector = kernel_body(HOST, "    fn attempt_functions(", "\n    }");
    let (default, clipped) = selector
        .split_once("if buffers.stream_layout.channel_high_water_offset != 0 {")
        .expect("only a clipped attempt may resolve the tracked merge");
    assert!(default.contains("&self.functions[index]"));
    let (clipped, _) = clipped.split_once("\n        }").expect("clipped branch");
    assert!(clipped.contains("functions[EXCHANGE_MERGE_KERNEL_INDEX] ="));
    assert!(clipped.contains(".load_function(TRACKED_MERGE_KERNEL_NAME)"));
    assert!(
        HOST.contains("const TRACKED_MERGE_KERNEL_NAME: &str = \"days_exchange_merge_tracked\";")
    );
    assert_eq!(
        HOST.matches(".load_function(TRACKED_MERGE_KERNEL_NAME)")
            .count(),
        1
    );
    assert!(
        kernel_body(HOST, "    fn run(\n", "\n    }")
            .contains("module.attempt_functions(buffers)?")
    );
    assert!(
        kernel_body(PARTITION, "fn capture(\n", "\n}")
            .contains("module.round.attempt_functions(buffers)?")
    );

    for (name, tracked) in [
        ("days_exchange_merge", false),
        ("days_exchange_merge_tracked", true),
    ] {
        let bound = if tracked { "__maxnreg__(56) " } else { "" };
        let declaration = format!("extern \"C\" __global__ {bound}void {name}(DAYS_BUFFERS)");
        let entry = kernel_body(CUDA, &declaration, "\n}");
        assert!(entry.contains(&format!(
            "constexpr bool TRACK_CHANNEL_HIGH_WATER = {tracked};"
        )));
        assert!(entry.contains("#include \"cuda_exchange_merge_body.inc\""));
    }
}

/// The staged exchange is the legacy heap path's alone: no kernel reads a staging record in the
/// 12-word streams layout, and the streams-only prefix sweep is gone.
#[test]
fn the_staged_exchange_serves_only_the_legacy_path() {
    for (backend, source) in [("CUDA", CUDA), ("CUDA merge", CUDA_MERGE), ("Metal", METAL)] {
        for retired in [
            "days_exchange_prefix_sweep",
            "REMOTE_STAGING_EVENT_WORDS",
            "encode_remote_staging_record",
            "copy_staging_to_channel",
            "scatter_stream_",
            "SCATTER_",
        ] {
            assert!(
                !source.contains(retired),
                "{backend} must not contain the retired `{retired}`"
            );
        }
    }
}

/// One channel ring, as `stream_state` holds it.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Ring {
    capacity: usize,
    head: usize,
    count: usize,
    slots: Vec<Option<[u64; CHANNEL_EVENT_WORDS]>>,
}

impl Ring {
    fn new(capacity: usize) -> Self {
        Self {
            capacity,
            head: 0,
            count: 0,
            slots: vec![None; capacity],
        }
    }

    fn pop(&mut self) -> [u64; CHANNEL_EVENT_WORDS] {
        let record = self.slots[self.head].expect("a live record");
        self.head = (self.head + 1) % self.capacity;
        self.count -= 1;
        record
    }
}

fn record(round: usize, index: usize) -> [u64; CHANNEL_EVENT_WORDS] {
    std::array::from_fn(|word| ((round as u64) << 40) | ((index as u64) << 8) | word as u64)
}

/// Design §1.3, on a host model. Each round the consumer pops some records (only it moves `head`
/// and `count` during processing) while the producer emits some; the retired path stages the
/// emissions and, after processing, scatters them to `(head + count + j) mod capacity` and adds
/// them to `count`; the direct path writes them during processing to `(tail0 + j) mod capacity`,
/// with `tail0` snapshotted at round start, and publishes `count += b` at the merge. The rings are
/// equal after every round, and the direct path's capacity check, against the snapshot, never
/// admits a record the scatter's after-consumption check would refuse.
#[test]
fn direct_writes_leave_every_ring_byte_where_the_scatter_did() {
    let capacity = 7;
    let mut scattered = Ring::new(capacity);
    let mut direct = Ring::new(capacity);
    // (pops, emissions) per round, interleaved within the round as pop, emit, pop, emit, ...
    // Pops never exceed the round-start count (records written this round are not visible), and
    // `count0 + emissions` never exceeds the capacity; the ring wraps several times.
    let rounds = [
        (0, 3),
        (2, 4),
        (1, 0),
        (4, 2),
        (0, 5),
        (3, 0),
        (4, 3),
        (2, 2),
        (0, 0),
        (3, 4),
    ];
    for (round, &(pops, emissions)) in rounds.iter().enumerate() {
        let tail0 = (direct.head + direct.count) % capacity;
        let count0 = direct.count;
        let mut staged = Vec::new();
        let mut written = 0;
        for step in 0..pops.max(emissions) {
            if step < pops {
                assert_eq!(scattered.pop(), direct.pop(), "round {round}: same pops");
                assert_eq!(
                    (direct.head + direct.count) % capacity,
                    tail0,
                    "a pop leaves the tail where the snapshot put it"
                );
            }
            if step < emissions {
                let emitted = record(round, step);
                staged.push(emitted);
                assert!(written < capacity - count0, "the snapshot check admits it");
                let slot = (tail0 + written) % capacity;
                assert!(
                    (0..direct.count).all(|live| (direct.head + live) % capacity != slot),
                    "round {round}: the producer never writes a slot the consumer can still read"
                );
                direct.slots[slot] = Some(emitted);
                written += 1;
            }
        }
        // The scatter's after-consumption check, which the snapshot check is stricter than.
        assert!(scattered.count + staged.len() <= capacity);
        for (index, emitted) in staged.iter().enumerate() {
            let slot = (scattered.head + scattered.count + index) % capacity;
            scattered.slots[slot] = Some(*emitted);
        }
        scattered.count += staged.len();
        direct.count += written;
        assert_eq!(direct, scattered, "round {round}: identical rings");
    }
}
