//! Check that CUDA and Metal guard every call or plane read that enters mechanism code.
//! The host rejects an incompatible plan in `device_mechanism::plain_round_kernel_refusal`
//! before the plain kernel runs.
//!
//! CUDA declares `constexpr bool MECHANISMS` in each round kernel and passes it to
//! templated helpers. Metal uses the `DAYS_MECHANISMS` function constant.
//! Outside the listed helpers, each entry must test the constant in its statement
//! or an enclosing condition. An `else` branch inherits no guard from its `if`.
//! Check both settings of `DAYS_CREDIT` and compare entry points across backends.
//! The fingerprint suites check the resulting state.

#[path = "../src/kernel_modules.rs"]
mod kernel_modules;

use kernel_modules::*;

const CUDA: &str = include_str!("../src/cuda_kernels.cu");
const METAL: &str = include_str!("../src/metal_kernels.metal");
/// The CUDA round body, included by both round kernels.
const CUDA_ROUND_BODY: &str = "src/cuda_round_body.inc";

/// The CUDA round body's text, read at run time so a missing file fails as a test.
fn cuda_round_body() -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(CUDA_ROUND_BODY);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{} must exist: {error}", path.display()))
}

/// The texts of `src/kernels`, which both kernels include.
fn shared_texts() -> Vec<(String, String)> {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/kernels");
    let mut texts = std::fs::read_dir(&directory)
        .expect("src/kernels")
        .map(|entry| {
            let path = entry.expect("a file of src/kernels").path();
            let name = path.file_name().unwrap().to_str().unwrap().to_owned();
            (name, std::fs::read_to_string(&path).expect("kernel text"))
        })
        .collect::<Vec<_>>();
    texts.sort();
    texts
}

/// A kernel file with the shared texts in place of their includes.
fn with_shared_texts(kernel: &str) -> String {
    shared_texts()
        .iter()
        .fold(kernel.to_owned(), |source, (name, text)| {
            source.replace(&format!("#include \"kernels/{name}\"\n"), text)
        })
}

/// The CUDA source as the compiler sees the round kernels: the kernel file and the round body.
fn cuda_source() -> String {
    format!("{}\n{}", with_shared_texts(CUDA), cuda_round_body())
}

/// The Metal source as `build.rs` assembles it.
fn metal_source() -> String {
    with_shared_texts(METAL)
}

/// Both kernels take every shared text once. A missing include would leave a protocol out of one
/// backend, and an include that is not replaced stops the Metal compiler.
#[test]
fn both_kernels_include_every_shared_text_once() {
    let texts = shared_texts();
    for (backend, kernel, assembled) in [
        ("CUDA", CUDA, with_shared_texts(CUDA)),
        ("Metal", METAL, metal_source()),
    ] {
        for (name, _) in &texts {
            let include = format!("#include \"kernels/{name}\"\n");
            assert_eq!(kernel.matches(&include).count(), 1, "{backend}: {name}");
        }
        assert!(!assembled.contains("#include \"kernels/"), "{backend}");
    }
}

/// Helpers for DCTCP, DCQCN, PFC, link credits, RoCE queue pairs and pacing, Swift delay-based CC,
/// HPCC INT and controller transitions, the RoCE senders of a card, collective and compute stages, and stage notifications.
/// Only calls from outside this set need a separate specialization guard.
const MECHANISM_FUNCTIONS: [&str; 98] = [
    "card_ask",
    "card_first",
    "card_seat",
    "card_sends",
    "card_step",
    "card_waits",
    "compute_timer",
    "credit_ingress_for_link",
    "credit_next_eligible_position",
    "credit_packet_units",
    "credit_queue_row",
    "dcqcn_alpha_through",
    "dcqcn_decrease_check",
    "dcqcn_decrease_due",
    "dcqcn_due",
    "dcqcn_first_decrease_at_or_after",
    "dcqcn_increase_due",
    "dcqcn_increase_fire",
    "dcqcn_materialize",
    "dcqcn_materialize_if_due",
    "dcqcn_mul_shr63",
    "dcqcn_on_feedback",
    "dcqcn_settle",
    "dctcp_observe",
    "emit_pfc_frame",
    "flow_route_mechanisms",
    "host_card",
    "hpcc_clamp_window_u128",
    "hpcc_compute_wind",
    "hpcc_ewma_q32",
    "hpcc_int_dequeue",
    "hpcc_link_util_q32",
    "hpcc_live_int_delete_at",
    "hpcc_live_int_find",
    "hpcc_lp_row",
    "hpcc_mul_div_floor_q32",
    "hpcc_on_ack",
    "hpcc_outbound_push",
    "hpcc_rate_from_window",
    "hpcc_switch_int_drop",
    // Sender timer for a stage notification.
    "notify_timer",
    "packet_egress_mechanisms",
    "packet_incoming_link",
    "packet_remote_target_mechanisms",
    "pfc_copy_queue_record",
    "pfc_enabled_ingress",
    "pfc_first_eligible",
    "pfc_frame_arrival",
    "pfc_packet_priority",
    "pfc_paused_mask",
    "pfc_priority_paused",
    "pfc_queue_row",
    "roce_data_arrival",
    "roce_feedback_arrival",
    "roce_packet_size",
    "roce_receive",
    "roce_receiver_packet",
    "roce_selective_has_work",
    "roce_selective_is_complete",
    "roce_selective_next_ordinal",
    "roce_selective_tx_offset",
    "roce_selective_window_bound",
    "roce_timeout",
    "sender_emit_timers",
    "sender_frame",
    "sender_frame_bytes",
    "sender_needs",
    "sender_next",
    "sender_settle",
    "sender_tick",
    "sender_turn",
    "stage_after_event",
    "stage_prerequisites",
    "stage_release",
    "swift_aligned",
    "swift_clamp_u64",
    "swift_compute_ipg",
    "swift_data_arrival",
    "swift_div_ceil_u64",
    "swift_drain_tick",
    "swift_effective_cwnd",
    "swift_ema_u128",
    "swift_ema_u64",
    "swift_fabric_delay_target",
    "swift_feedback_arrival",
    "swift_has_rtt_elapsed",
    "swift_mantissa_of",
    "swift_octave_of",
    "swift_pack_ack_meta",
    "swift_packet_size",
    "swift_quantize_pool_u128",
    "swift_rx_buffer_level",
    "swift_scale_bin",
    "swift_stamp_tx_ready",
    "swift_timeout",
    "swift_token_packet",
    "swift_update_time_marker",
    "swift_window_open",
];

/// Optional link-control, receiver, sender and stage state.
const MECHANISM_READS: [&str; 4] = [
    "params[P_PFC_OFFSET]",
    "DCTCP_RECEIVER_MARKER",
    "CTL_DCTCP_ALPHA",
    "params[P_STAGE_OFFSET]",
];

/// The flags of the mechanisms that are set.
fn flags(credit: bool, selective: bool, spray: bool, swift: bool, hpcc: bool) -> u64 {
    [
        (credit, MECHANISM_CREDIT),
        (selective, MECHANISM_ROCE_SELECTIVE),
        (spray, MECHANISM_SPRAY),
        (swift, MECHANISM_SWIFT),
        (hpcc, MECHANISM_HPCC),
    ]
    .iter()
    .filter(|(set, _)| *set)
    .fold(0, |flags, (_, flag)| flags | flag)
}

/// The selective, Swift and HPCC guards that a kernel module can combine: HPCC has neither.
const RECOVERY_AND_CONTROL: [(bool, bool, bool); 5] = [
    (false, false, false),
    (true, false, false),
    (false, true, false),
    (true, true, false),
    (false, false, true),
];

/// Elide the unselected arms of the preprocessor guards of `MODULE_MACROS` (supporting nested
/// guards). Keep line numbers intact so diagnostics match original lines.
fn preprocess(source: &str, flags: u64) -> String {
    let guard = |line: &str| {
        let condition = line.strip_prefix("#if ")?;
        let mut any = false;
        for part in condition.split(" || ") {
            let name = part.strip_prefix('!');
            let (_, set) = MODULE_MACROS
                .iter()
                .map(|(flag, macro_name)| (macro_name, flags & flag != 0))
                .find(|(macro_name, _)| **macro_name == name.unwrap_or(part))?;
            any |= set == name.is_none();
        }
        Some(any)
    };
    let mut stack: Vec<Option<bool>> = Vec::new();
    let mut result = String::new();
    for line in source.lines() {
        let trimmed = line.trim();
        match trimmed {
            _ if guard(trimmed).is_some() => stack.push(guard(trimmed)),
            _ if trimmed.starts_with("#if") => stack.push(None),
            "#else" => {
                if let Some(top) = stack.last_mut() {
                    *top = top.map(|arm| !arm);
                }
            }
            "#endif" => {
                assert!(stack.pop().is_some(), "unmatched #endif");
            }
            _ => {
                let active = stack.iter().all(|arm| *arm != Some(false));
                if active {
                    result.push_str(line);
                }
            }
        }
        result.push('\n');
    }
    assert!(stack.is_empty(), "unterminated preprocessor guard");
    result
}

fn kernels() -> Vec<(&'static str, String, &'static str)> {
    let cuda = cuda_source();
    let mut out = Vec::with_capacity(20);
    for (credit, selective, swift, hpcc, cuda_name, metal_name) in [
        (false, false, false, false, "CUDA", "Metal"),
        (true, false, false, false, "CUDA credit", "Metal credit"),
        (
            false,
            true,
            false,
            false,
            "CUDA selective",
            "Metal selective",
        ),
        (
            true,
            true,
            false,
            false,
            "CUDA selective+credit",
            "Metal selective+credit",
        ),
        (false, false, true, false, "CUDA swift", "Metal swift"),
        (
            true,
            false,
            true,
            false,
            "CUDA swift+credit",
            "Metal swift+credit",
        ),
        (
            false,
            true,
            true,
            false,
            "CUDA swift+selective",
            "Metal swift+selective",
        ),
        (
            true,
            true,
            true,
            false,
            "CUDA swift+selective+credit",
            "Metal swift+selective+credit",
        ),
        (false, false, false, true, "CUDA hpcc", "Metal hpcc"),
        (
            true,
            false,
            false,
            true,
            "CUDA hpcc+credit",
            "Metal hpcc+credit",
        ),
    ] {
        out.push((
            cuda_name,
            preprocess(&cuda, flags(credit, selective, false, swift, hpcc)),
            "MECHANISMS",
        ));
        out.push((
            metal_name,
            preprocess(
                &metal_source(),
                flags(credit, selective, false, swift, hpcc),
            ),
            "DAYS_MECHANISMS",
        ));
    }
    out
}

/// A source line without its trailing `//` comment.
fn code(line: &str) -> &str {
    line.find("//").map_or(line, |comment| &line[..comment])
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// The first line of the statement (or block header) that ends at line `index`.
fn statement_start(lines: &[&str], index: usize) -> usize {
    let mut start = index;
    while start > 0 {
        let previous = code(lines[start - 1]).trim();
        if previous.is_empty()
            || previous.ends_with(';')
            || previous.ends_with('{')
            || previous.ends_with('}')
        {
            break;
        }
        start -= 1;
    }
    start
}

/// The function a line belongs to: the name in the nearest column-0 header above it.
fn enclosing_function(lines: &[&str], index: usize) -> Option<String> {
    (0..=index).rev().find_map(|at| {
        let line = code(lines[at]);
        if indent(line) != 0 || line.trim().is_empty() || line.starts_with('}') {
            return None;
        }
        // The first `name(` on the header line, skipping `__launch_bounds__(...)`.
        let mut rest = line;
        while let Some(open) = rest.find('(') {
            let name = rest[..open]
                .rsplit(|character: char| !(character.is_alphanumeric() || character == '_'))
                .next()
                .unwrap_or_default();
            if !name.is_empty() && name != "__launch_bounds__" {
                return Some(name.to_owned());
            }
            rest = &rest[open + 1..];
        }
        None
    })
}

/// Whether line `index` sits in a statement, or under an enclosing condition, naming `constant`.
fn guarded(lines: &[&str], index: usize, constant: &str) -> bool {
    let mut start = statement_start(lines, index);
    if lines[start..=index]
        .iter()
        .any(|line| code(line).contains(constant))
    {
        return true;
    }
    loop {
        let depth = indent(lines[start]);
        // The enclosing block: the nearest header above whose first line is shallower. A
        // multi-line condition's continuation lines sit at the body's depth, so the header's depth
        // is its first line's.
        let Some(opener) = (0..start).rev().find(|&at| {
            code(lines[at]).trim_end().ends_with('{')
                && indent(lines[statement_start(lines, at)]) < depth
        }) else {
            return false;
        };
        let header = statement_start(lines, opener);
        if indent(lines[header]) == 0 {
            // The function header: nothing on the way up tested the constant.
            return false;
        }
        let text = lines[header..=opener]
            .iter()
            .map(|line| code(line))
            .collect::<Vec<_>>()
            .join("\n");
        if !text.contains("else") && text.contains(constant) {
            return true;
        }
        start = header;
    }
}

/// Calls and plane reads outside mechanism helpers, as `(line number, token)`.
fn entry_points(source: &str) -> Vec<(usize, String)> {
    let lines = source.lines().collect::<Vec<_>>();
    let mut sites = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let text = code(line);
        // A call is the name followed by `(`, or by template arguments (`name<MECHANISMS>(`).
        let calls = MECHANISM_FUNCTIONS
            .iter()
            .filter(|function| {
                text.match_indices(**function).any(|(at, _)| {
                    let before = text[..at]
                        .chars()
                        .next_back()
                        .is_some_and(|previous| previous.is_alphanumeric() || previous == '_');
                    let after = text[at + function.len()..].chars().next();
                    !before && matches!(after, Some('(' | '<'))
                })
            })
            .map(|function| format!("{function}("));
        let reads = MECHANISM_READS
            .iter()
            .filter(|read| text.contains(**read))
            .map(|read| (*read).to_owned());
        let tokens = calls.chain(reads).collect::<Vec<_>>();
        if tokens.is_empty() {
            continue;
        }
        let function = enclosing_function(&lines, index).unwrap_or_default();
        if MECHANISM_FUNCTIONS.contains(&function.as_str()) || indent(text) == 0 {
            // Skip calls inside mechanism helpers and top-level declarations.
            continue;
        }
        for token in tokens {
            sites.push((index, token));
        }
    }
    sites
}

#[test]
fn every_mechanism_entry_point_tests_the_specialization_constant() {
    for (backend, source, constant) in kernels() {
        let lines = source.lines().collect::<Vec<_>>();
        let sites = entry_points(&source);
        assert!(
            sites.len() >= 20,
            "{backend}: the entry-point scan found only {} sites",
            sites.len()
        );
        let unguarded = sites
            .iter()
            .filter(|(index, _)| !guarded(&lines, *index, constant))
            .map(|(index, token)| format!("{}: {token} {}", index + 1, lines[*index].trim()))
            .collect::<Vec<_>>();
        assert!(
            unguarded.is_empty(),
            "{backend}: mechanism entry points outside the specialization guard:\n{}",
            unguarded.join("\n")
        );
    }
}

#[test]
fn both_kernels_guard_the_same_entry_points() {
    let tokens = |source: &str| {
        entry_points(source)
            .into_iter()
            .map(|(_, token)| token)
            // Metal asks the card in each arm of its dispatch, CUDA once after the transition.
            .filter(|token| *token != "card_step(")
            .collect::<Vec<_>>()
    };
    for credit in [false, true] {
        for (selective, swift, hpcc) in RECOVERY_AND_CONTROL {
            let mut cuda = tokens(&preprocess(
                &cuda_source(),
                flags(credit, selective, false, swift, hpcc),
            ));
            let mut metal = tokens(&preprocess(
                &metal_source(),
                flags(credit, selective, false, swift, hpcc),
            ));
            cuda.sort_unstable();
            metal.sort_unstable();
            assert_eq!(
                cuda, metal,
                "the Metal port must guard exactly the CUDA entry points (credit={credit}, selective={selective}, swift={swift}, hpcc={hpcc})"
            );
        }
    }
}

/// Even a dead credit branch can change register allocation in the plain round.
/// The preprocessor must remove credit state and helpers before either compiler
/// sees a non-credit build.
#[test]
fn non_credit_builds_exclude_link_credit_code() {
    for (backend, source) in [("CUDA", cuda_source()), ("Metal", metal_source())] {
        for (selective, swift, hpcc) in RECOVERY_AND_CONTROL {
            let ordinary = preprocess(&source, flags(false, selective, false, swift, hpcc));
            for (index, line) in ordinary.lines().enumerate() {
                for token in code(line).split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
                    assert!(
                        !["credit_", "CREDIT_", "CR_", "CI_"]
                            .iter()
                            .any(|prefix| token.starts_with(prefix))
                            && token != "is_credit",
                        "{backend}:{}: {token} visible without DAYS_CREDIT (selective={selective}, swift={swift}, hpcc={hpcc})",
                        index + 1
                    );
                }
            }
        }
    }
}

/// Non-HPCC builds must exclude all HPCC controller and INT helper code before compilation so
/// every other module stays register- and spill-identical.
#[test]
fn non_hpcc_builds_exclude_hpcc_code() {
    for (backend, source) in [("CUDA", cuda_source()), ("Metal", metal_source())] {
        for credit in [false, true] {
            for (selective, swift) in [(false, false), (true, false), (false, true), (true, true)] {
                let ordinary = preprocess(&source, flags(credit, selective, false, swift, false));
                for (index, line) in ordinary.lines().enumerate() {
                    for token in code(line).split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    {
                        if token == "DAYS_HPCC" {
                            continue;
                        }
                        assert!(
                            !["hpcc_", "HPCC_", "G_HPCC_"]
                                .iter()
                                .any(|prefix| token.starts_with(prefix)),
                            "{backend}:{}: {token} visible without DAYS_HPCC (credit={credit}, selective={selective}, swift={swift})",
                            index + 1
                        );
                    }
                }
            }
        }
    }
}

/// Non-Swift builds must not see any Swift helper, state or packet token so modules 0..=5 stay
/// register- and code-identical to main.
#[test]
fn non_swift_builds_exclude_swift_code() {
    for (backend, source) in [("CUDA", cuda_source()), ("Metal", metal_source())] {
        for credit in [false, true] {
            for selective in [false, true] {
                let ordinary = preprocess(&source, flags(credit, selective, false, false, false));
                for (index, line) in ordinary.lines().enumerate() {
                    let text = code(line);
                    if text.trim_start().starts_with('#') {
                        continue;
                    }
                    for token in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
                        assert!(
                            !["swift_", "SWIFT_", "G_SWIFT_", "SW_"]
                                .iter()
                                .any(|prefix| token.starts_with(prefix)),
                            "{backend}:{}: {token} visible without DAYS_SWIFT (credit={credit}, selective={selective})",
                            index + 1
                        );
                    }
                }
            }
        }
    }
}

/// Non-selective builds must see zero selective-recovery symbols so existing Plain,
/// Mechanisms, Partitioned, Credit, and non-selective Swift modules pay zero instructions,
/// registers, or spills.
#[test]
fn non_selective_builds_exclude_selective_recovery_code() {
    for (backend, source) in [("CUDA", cuda_source()), ("Metal", metal_source())] {
        for credit in [false, true] {
            for (swift, hpcc) in [(false, false), (true, false), (false, true)] {
                let filtered = preprocess(&source, flags(credit, false, false, swift, hpcc));
                for (index, line) in filtered.lines().enumerate() {
                    let text = code(line);
                    if text.trim_start().starts_with('#') {
                        continue;
                    }
                    for token in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
                        assert!(
                            !["ROCE_SELECTIVE_", "SRX_", "STX_", "roce_selective_", "sel_"]
                                .iter()
                                .any(|prefix| token.starts_with(prefix)),
                            "{backend}:{}: {token} visible without DAYS_SELECTIVE (credit={credit}, swift={swift}, hpcc={hpcc})",
                            index + 1
                        );
                    }
                }
            }
        }
    }
}

/// Non-spray builds must see zero per-packet spraying symbols so existing Plain,
/// Mechanisms, Partitioned, Credit, Selective, and Selective+Credit modules pay zero
/// instructions, registers, or spills (decision 1097).
#[test]
fn non_spray_builds_exclude_spray_code() {
    for (backend, source) in [("CUDA", cuda_source()), ("Metal", metal_source())] {
        for credit in [false, true] {
            for (selective, swift) in [(false, false), (true, false), (false, true), (true, true)] {
                let filtered = preprocess(&source, flags(credit, selective, false, swift, false));
                for (index, line) in filtered.lines().enumerate() {
                    for token in code(line).split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    {
                        assert!(
                            ![
                                "spray_",
                                "SPRAY_",
                                "PK_SPRAY_",
                                "P_SPRAY_",
                                "pk_has_spray",
                                "pk_spray_val",
                                "pk_with_spray",
                                "SFB_",
                            ]
                            .iter()
                            .any(|prefix| token.starts_with(prefix)),
                            "{backend}:{}: {token} visible without DAYS_SPRAY (credit={credit}, selective={selective}, swift={swift})",
                            index + 1
                        );
                    }
                }
            }
        }
    }
}

/// Include the same body directly in both CUDA round kernels after declaring
/// `constexpr bool MECHANISMS`. A forwarding function can prevent the compiler
/// from hoisting loads of launch-constant `params`.
#[test]
fn both_cuda_round_kernels_include_one_body_without_a_forwarding_function() {
    assert!(!CUDA.contains("days_round_body"), "no forwarding function");
    assert!(
        !CUDA.contains("DAYS_BUFFER_ARGS"),
        "no forwarded argument list"
    );
    // The cap and the launch bounds are mutually exclusive. Keep the explicit
    // one-block minimum on sm_121, where the cap would spill.
    assert!(CUDA.contains(
        "#if (__CUDA_ARCH__ == 860 || __CUDA_ARCH__ == 890) && DAYS_ROUND_MODULE <= 5\n\
         #define MECHANISMS_BOUNDS __maxnreg__(168)\n\
         #else\n\
         #define MECHANISMS_BOUNDS __launch_bounds__(256, 1)\n\
         #endif"
    ));
    for (build, bounds, value) in [
        ("days_round", "__launch_bounds__(256)", "false"),
        ("days_round_mechanisms", "MECHANISMS_BOUNDS", "true"),
    ] {
        assert!(
            CUDA.contains(&format!(
                "extern \"C\" __global__ {bounds} void {build}(DAYS_BUFFERS) {{\n    \
                 constexpr bool MECHANISMS = {value};\n#include \"cuda_round_body.inc\"\n}}"
            )),
            "{build}"
        );
    }
    assert_eq!(CUDA.matches("#include \"cuda_round_body.inc\"").count(), 2);
    let body = cuda_round_body();
    assert!(body.contains("dispatch_event<MECHANISMS>("));
    assert!(
        !body.contains("#include") && !body.contains("__global__"),
        "the body is statements only"
    );
    let build = include_str!("../build.rs");
    assert!(build.contains("cargo:rerun-if-changed=src/cuda_round_body.inc"));
    assert!(METAL.contains("constant bool DAYS_MECHANISMS [[function_constant(0)]];"));
    assert_eq!(METAL.matches("[[function_constant(").count(), 1);
}

/// Compile each CUDA module with its shared kernels and exactly one round entry.
/// Including both round kernels can change the layout of the code that follows them.
#[test]
fn each_round_kernel_is_built_into_its_own_module() {
    // Every module but 0 uses `days_round_mechanisms`.
    assert!(CUDA.contains("#ifndef DAYS_ROUND_MODULE\n#error"));
    for (backend, source) in [("CUDA", CUDA), ("Metal", METAL)] {
        for (_, name) in MODULE_MACROS {
            assert!(
                source.contains(&format!("#ifndef {name}\n#define {name} 0\n#endif")),
                "{backend} has no default for {name}"
            );
            assert_eq!(source.matches(&format!("#define {name} ")).count(), 1);
        }
    }
    let plain = CUDA
        .find("#if DAYS_ROUND_MODULE == 0\n")
        .expect("the plain module's branch");
    let split = CUDA[plain..]
        .find("#else\n")
        .expect("the mechanisms branch")
        + plain;
    let end = CUDA[split..]
        .find("#undef MECHANISMS_BOUNDS\n#endif\n")
        .expect("the end of the branches")
        + split;
    assert!(CUDA[plain..split].contains("void days_round(DAYS_BUFFERS)"));
    assert!(!CUDA[plain..split].contains("days_round_mechanisms("));
    assert!(CUDA[split..end].contains("void days_round_mechanisms(DAYS_BUFFERS)"));
    assert!(!CUDA[split..end].contains("void days_round("));
    assert_eq!(CUDA.matches("void days_round(DAYS_BUFFERS)").count(), 1);
    assert_eq!(
        CUDA.matches("void days_round_mechanisms(DAYS_BUFFERS)")
            .count(),
        1
    );

    let build = include_str!("../build.rs");
    assert!(build.contains("-DDAYS_ROUND_MODULE={module}"));
    assert!(build.contains("kernel_modules::module_macros(flags)"));
    let cuda_host = include_str!("../src/cuda.rs");
    assert_eq!(cuda_host.matches("\"/fatbins.rs\"").count(), 1);
    // The partitioned module is loaded only by the device partition kind.
    assert!(!cuda_host.contains("PARTITIONED_MODULE"));
    let partitioned = include_str!("../src/cuda/partitioned.rs");
    assert_eq!(partitioned.matches("FATBINS[").count(), 1);
    assert!(partitioned.contains("FATBINS[PARTITIONED_MODULE]"));
}

/// The number, the macros and the file of every module, as `cuda_kernels.cu` and `build.rs` had
/// them before one table held them. An image finds its module from its mechanism flags.
#[test]
fn every_image_finds_the_module_of_its_mechanisms() {
    let names = |module: usize| {
        let (flags, file) = KERNEL_MODULES[module];
        (file, module_macros(flags).collect::<Vec<_>>())
    };
    let credit = "DAYS_CREDIT";
    let selective = "DAYS_SELECTIVE";
    let (spray, swift, hpcc) = ("DAYS_SPRAY", "DAYS_SWIFT", "DAYS_HPCC");
    let expected: [(&str, &[&str]); KERNEL_MODULES.len()] = [
        ("days_cuda_kernels", &[]),
        ("days_cuda_kernels_mechanisms", &[]),
        ("days_cuda_kernels_partitioned", &[]),
        ("days_cuda_kernels_credit", &[credit]),
        ("days_cuda_kernels_selective", &[selective]),
        ("days_cuda_kernels_selective_credit", &[credit, selective]),
        ("days_cuda_kernels_spray", &[selective, spray]),
        (
            "days_cuda_kernels_spray_credit",
            &[credit, selective, spray],
        ),
        ("days_cuda_kernels_swift", &[swift]),
        ("days_cuda_kernels_swift_credit", &[credit, swift]),
        ("days_cuda_kernels_swift_selective", &[selective, swift]),
        (
            "days_cuda_kernels_swift_selective_credit",
            &[credit, selective, swift],
        ),
        ("days_cuda_kernels_hpcc", &[hpcc]),
        ("days_cuda_kernels_hpcc_credit", &[credit, hpcc]),
        (
            "days_cuda_kernels_trim",
            &[
                selective,
                spray,
                swift,
                "DAYS_TRIM",
                "DAYS_NSCC",
                "DAYS_MARK_AT_DEPARTURE",
            ],
        ),
        (
            "days_cuda_kernels_plb",
            &[
                selective,
                spray,
                swift,
                "DAYS_MARK_AT_DEPARTURE",
                "DAYS_PLB",
            ],
        ),
        ("days_cuda_kernels_sack", &[spray, "DAYS_SACK"]),
        (
            "days_cuda_kernels_falcon",
            &[spray, swift, "DAYS_PLB", "DAYS_FALCON"],
        ),
        ("days_cuda_kernels_bbr", &[spray, "DAYS_SACK", "DAYS_BBR"]),
        (
            "days_cuda_kernels_adaptive",
            &[
                selective,
                spray,
                "DAYS_TRIM",
                "DAYS_NSCC",
                "DAYS_MARK_AT_DEPARTURE",
                "DAYS_ADAPTIVE",
            ],
        ),
        (
            "days_cuda_kernels_adaptive_sack",
            &[spray, "DAYS_SACK", "DAYS_ADAPTIVE"],
        ),
    ];
    for (module, (file, macros)) in expected.into_iter().enumerate() {
        assert_eq!(names(module), (file, macros.to_vec()), "module {module}");
    }
    assert_eq!(KERNEL_MODULES[PARTITIONED_MODULE].1, expected[2].0);

    assert_eq!(MECHANISM_MARK_AT_DEPARTURE, 65536);
    let departure = MECHANISM_MARK_AT_DEPARTURE | MECHANISM_ROCE_SELECTIVE;
    assert_eq!(kernel_module(departure), Some(14));
    assert_eq!(kernel_module(departure | MECHANISM_SWIFT), Some(14));
    assert_eq!(kernel_module(departure | MECHANISM_CREDIT), None);
    assert_eq!(kernel_module(MECHANISM_MARK_AT_DEPARTURE), None);
    for spray in [0, MECHANISM_SPRAY] {
        let flags = MECHANISM_TRIM | MECHANISM_ROCE_SELECTIVE | spray;
        assert_eq!(kernel_module(flags), Some(14));
        assert_eq!(kernel_module(flags | MECHANISM_CREDIT), None);
    }

    let nscc = 8192;
    assert_eq!(kernel_module(nscc), None);
    for opt in [
        0,
        MECHANISM_SPRAY,
        MECHANISM_TRIM,
        MECHANISM_MARK_AT_DEPARTURE,
    ] {
        let flags = nscc | MECHANISM_ROCE_SELECTIVE | opt;
        assert_eq!(kernel_module(flags), Some(14));
        for neighbor in [
            MECHANISM_CREDIT,
            MECHANISM_HPCC,
            MECHANISM_SWIFT,
            MECHANISM_PLB,
            MECHANISM_TCP_SACK,
        ] {
            assert_eq!(kernel_module(flags | neighbor), None);
        }
    }
    assert_eq!(MECHANISM_TCP_SACK, 32768);
    for flags in [MECHANISM_TCP_SACK, MECHANISM_TCP_SACK | MECHANISM_SPRAY] {
        assert_eq!(kernel_module(flags), Some(16));
        for neighbor in [
            MECHANISM_CREDIT,
            MECHANISM_ROCE_SELECTIVE,
            MECHANISM_HPCC,
            MECHANISM_SWIFT,
            MECHANISM_PLB,
        ] {
            assert_eq!(kernel_module(flags | neighbor), None);
        }
    }
    let adaptive = MECHANISM_ADAPTIVE | MECHANISM_SPRAY;
    for (flags, module) in [
        (adaptive, 19),
        (adaptive | MECHANISM_ROCE_SELECTIVE | nscc, 19),
        (adaptive | MECHANISM_TRIM | departure, 19),
        (adaptive | MECHANISM_TCP_SACK, 20),
    ] {
        assert_eq!(kernel_module(flags), Some(module));
        for neighbor in [
            MECHANISM_CREDIT,
            MECHANISM_HPCC,
            MECHANISM_SWIFT,
            MECHANISM_PLB,
            MECHANISM_FALCON,
            MECHANISM_BBR,
        ] {
            assert_eq!(kernel_module(flags | neighbor), None);
        }
    }
    assert_eq!(
        kernel_module(adaptive | MECHANISM_TCP_SACK | departure),
        None
    );
    let bbr = MECHANISM_BBR | MECHANISM_TCP_SACK;
    for flags in [MECHANISM_BBR, bbr, bbr | MECHANISM_SPRAY] {
        assert_eq!(kernel_module(flags), Some(18));
        for neighbor in [
            MECHANISM_CREDIT,
            MECHANISM_ROCE_SELECTIVE,
            MECHANISM_HPCC,
            MECHANISM_SWIFT,
            MECHANISM_PLB,
            MECHANISM_FALCON,
        ] {
            assert_eq!(kernel_module(flags | neighbor), None);
        }
    }
    for beside in [0, MECHANISM_SPRAY, MECHANISM_SWIFT, MECHANISM_PLB] {
        let flags = MECHANISM_FALCON | beside;
        assert_eq!(kernel_module(flags), Some(17));
        for neighbor in [
            MECHANISM_CREDIT,
            MECHANISM_ROCE_SELECTIVE,
            MECHANISM_HPCC,
            MECHANISM_TRIM,
            MECHANISM_NSCC,
            MECHANISM_MARK_AT_DEPARTURE,
            MECHANISM_TCP_SACK,
        ] {
            assert_eq!(kernel_module(flags | neighbor), None);
        }
    }
    let plb = MECHANISM_PLB | MECHANISM_SWIFT | MECHANISM_SPRAY;
    assert_eq!(kernel_module(plb), Some(15));
    assert_eq!(kernel_module(plb | departure), Some(15));
    assert_eq!(kernel_module(plb | MECHANISM_ROCE_SELECTIVE), Some(15));
    assert_eq!(kernel_module(plb | MECHANISM_MARK_AT_DEPARTURE), None);
    assert_eq!(kernel_module(plb | MECHANISM_CREDIT), None);
    assert_eq!(kernel_module(plb | MECHANISM_TRIM), None);
    assert_eq!(kernel_module(plb | MECHANISM_HPCC), None);
    assert_eq!(kernel_module(MECHANISM_PLB | MECHANISM_SPRAY), None);
    assert_eq!(kernel_module(MECHANISM_PLB | MECHANISM_SWIFT), None);

    let module = |credit, selective, spray, swift, hpcc| {
        // Flags without a macro do not take part in the choice.
        let other = !MODULE_MACROS.iter().fold(0, |all, (flag, _)| all | flag);
        let set = flags(credit, selective, spray, swift, hpcc);
        assert_eq!(kernel_module(set | other), kernel_module(set));
        kernel_module(set)
    };
    for credit in [false, true] {
        let with_credit = usize::from(credit);
        assert_eq!(
            module(credit, false, false, false, false),
            Some(1 + 2 * with_credit)
        );
        assert_eq!(
            module(credit, true, false, false, false),
            Some(4 + with_credit)
        );
        // A spray image needs no selective queue pair.
        assert_eq!(
            module(credit, false, true, false, false),
            Some(6 + with_credit)
        );
        assert_eq!(
            module(credit, true, true, false, false),
            Some(6 + with_credit)
        );
        assert_eq!(
            module(credit, false, false, true, false),
            Some(8 + with_credit)
        );
        assert_eq!(
            module(credit, true, false, true, false),
            Some(10 + with_credit)
        );
        assert_eq!(
            module(credit, false, false, false, true),
            Some(12 + with_credit)
        );
        // Validation refuses these images.
        for (selective, spray, swift) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            assert_eq!(module(credit, selective, spray, swift, true), None);
        }
        assert_eq!(module(credit, false, true, true, false), None);
    }
}

/// The host checks the uploaded plan. The plain kernel needs neither a branch
/// on the negated specialization constant nor a mechanism-specific error code.
#[test]
fn the_plain_build_has_no_device_side_stop() {
    for (backend, source, constant) in kernels() {
        let negated = format!("!{constant}");
        let lines = source
            .lines()
            .enumerate()
            .filter(|(_, line)| code(line).contains(&negated))
            .map(|(index, line)| format!("{}: {}", index + 1, line.trim()))
            .collect::<Vec<_>>();
        assert!(lines.is_empty(), "{backend}: {}", lines.join("\n"));
        assert!(
            !source.contains("ERROR_MECHANISMS_REQUIRED"),
            "{backend}: no mechanism error code"
        );
    }
}

/// `days_round` reaches these helpers from many sites or through long bodies. If Apple's
/// compiler inlines them all, one cold round kernel takes tens of minutes to compile.
#[test]
fn metal_keeps_the_large_round_helpers_out_of_line() {
    for helper in [
        "heap_push",
        "source_queue_insert",
        "emit_child",
        "prepare_tcp_attempts",
        "roce_feedback_arrival",
        "roce_timeout",
        "roce_data_arrival",
        "pfc_frame_arrival",
        "stage_release",
        "stage_after_event",
    ] {
        let definition = format!("\n[[gnu::noinline]]\ninline bool {helper}(");
        assert_eq!(METAL.matches(&definition).count(), 1, "{helper}");
    }
}

#[test]
fn each_protocol_is_in_its_own_modules() {
    let mut cuda = cuda_source();
    cuda.push_str(include_str!("../src/cuda_exchange_merge_body.inc"));
    for (backend, source) in [("CUDA", cuda), ("Metal", metal_source())] {
        for (index, &(flags, _)) in KERNEL_MODULES.iter().enumerate() {
            let text = preprocess(&source, flags);
            for (symbol, modules) in [
                ("sack_step(", &[16_usize, 18, 20][..]),
                ("sack_ring(", &[16, 18, 20]),
                ("sack_blocks(", &[16, 18, 20]),
                ("sack_forward(", &[16, 17, 18, 20]),
                ("sack_merge(", &[16, 17, 18, 20]),
                ("adaptive_", &[19, 20]),
                ("bbr_", &[18]),
                ("TCP_PACING_TIMER_PACKET", &[18]),
                ("falcon_data_arrival(", &[17]),
                ("FALCON_DATA_PACKET", &[17]),
            ] {
                assert_eq!(
                    text.contains(symbol),
                    modules.contains(&index),
                    "{backend} module {index} and {symbol}"
                );
            }
        }
    }
}

#[test]
fn only_modules_14_and_19_contain_nscc() {
    for (backend, source) in [("CUDA", cuda_source()), ("Metal", metal_source())] {
        for (index, &(flags, _)) in KERNEL_MODULES.iter().enumerate() {
            let text = preprocess(&source, flags);
            for symbol in [
                "nscc_on_ack(",
                "nscc_can_send(",
                "nscc_depart(",
                "nscc_on_nack(",
                "nscc_on_inferred_loss(",
                "nscc_stamp(",
                "ROCE_NSCC_ACK_PACKET",
            ] {
                let count = text.matches(symbol).count();
                if matches!(index, 14 | 19) {
                    assert!(
                        count >= 2,
                        "{backend} module {index} must define and use {symbol}"
                    );
                } else {
                    assert_eq!(count, 0, "{backend} module {index} and {symbol}");
                }
            }
        }
    }
}
