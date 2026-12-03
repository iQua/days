//! P19 fixed-schedule MoE inference (`kind = "moe_inference"`) through the public scenario
//! compiler and executor backends.

#[path = "support/aicb.rs"]
mod support;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};

use days::scenario::{CompileError, compile_config, compile_config_validated};
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, CollectiveAlgorithm, CpuConfig, GeneratorStatus, ObservationMode, RoutingSkew,
    RunResult, SeededAllToAll, SimulationImage, StageRole, run_cpu_with_observations,
    run_scalar_with_observations,
};

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/p19")
        .join(name)
}

fn compile_text(text: &str) -> Result<SimulationImage, CompileError> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("inference.toml");
    fs::write(&path, text).unwrap();
    compile_config(path)
}

fn read_text(name: &str) -> String {
    fs::read_to_string(fixture(name)).unwrap()
}

fn replace_once(text: &str, needle: &str, replacement: &str) -> String {
    assert!(
        text.contains(needle),
        "expected fixture substring `{needle}`"
    );
    text.replacen(needle, replacement, 1)
}

/// Every finished compute stage's completion time on one host, sorted chronologically.
fn host_compute_completions_ns(result: &RunResult, host_index: usize) -> Vec<(u64, u64)> {
    let host = &result.host_states[host_index];
    let mut times = Vec::new();
    for (generator, stage) in host.generators_with_stages() {
        let Some(stage) = stage else { continue };
        if let StageRole::Compute(compute) = stage.role {
            assert_eq!(generator.next_emission.status, GeneratorStatus::Finished);
            times.push((
                generator.next_emission.departure_time_ns,
                compute.duration_ns,
            ));
        }
    }
    times.sort_unstable();
    times
}

#[test]
fn inference_refuses_cross_server_tp_and_unsupported_tp_widths() {
    // Cross-server TP2 on a 1-GPU-per-server fabric must report UnsupportedCrossServerTemplateTp.
    let ep2 = read_text("inkling-inference-ep2.toml");
    let cross_server = replace_once(
        &ep2,
        "parallelism = { tp = 1, ep = 2 }",
        "parallelism = { tp = 2, ep = 2 }",
    );
    let err = compile_text(&cross_server)
        .map(drop)
        .expect_err("cross-server TP2 must be refused")
        .to_string();
    assert!(
        err.contains("UnsupportedCrossServerTemplateTp"),
        "expected UnsupportedCrossServerTemplateTp, got: {err}"
    );

    // Same-server TP2 (gpus_per_server = 2) is not cross-server, so it is refused as unsupported TP for inference.
    let same_server = replace_once(
        &replace_once(&ep2, "gpus_per_server = 1", "gpus_per_server = 2"),
        "parallelism = { tp = 1, ep = 2 }",
        "parallelism = { tp = 2, ep = 2 }",
    );
    let err = compile_text(&same_server)
        .map(drop)
        .expect_err("TP2 must be refused for moe_inference")
        .to_string();
    assert!(
        !err.contains("UnsupportedCrossServerTemplateTp") && err.contains("parallelism.tp"),
        "expected parallelism.tp refusal, got: {err}"
    );

    // TP = 0 is also refused cleanly.
    let zero_tp = replace_once(
        &ep2,
        "parallelism = { tp = 1, ep = 2 }",
        "parallelism = { tp = 0, ep = 2 }",
    );
    let err = compile_text(&zero_tp)
        .map(drop)
        .expect_err("TP0 must be refused")
        .to_string();
    assert!(err.contains("parallelism.tp"), "{err}");
}

#[test]
fn inference_refuses_invalid_dimensions_layers_topology_and_overflows() {
    let ep2 = read_text("inkling-inference-ep2.toml");
    let mut wrong = Vec::new();
    for (needle, replacement, expected) in [
        (
            "parallelism = { tp = 1, ep = 2 }",
            "parallelism = { tp = 1, ep = 1 }",
            "parallelism.ep",
        ),
        ("gpus = 2\n", "gpus = 4\n", "gpus"),
        ("batch = 2", "batch = 0", "batch"),
        ("batch = 2", "batch = 3", "batch"),
        ("prompt_length = 16", "prompt_length = 0", "prompt_length"),
        ("hidden = 2304", "hidden = 0", "hidden"),
        (
            "activation_bytes = 2",
            "activation_bytes = 0",
            "activation_bytes",
        ),
        ("experts = 128", "experts = 0", "experts"),
        ("experts = 128", "experts = 127", "experts"),
        ("top_k = 8", "top_k = 0", "top_k"),
        ("top_k = 8", "top_k = 129", "top_k"),
        (
            "{ first = 6, count = 12, kind = \"moe\", repeat = 3 },",
            "{ first = 6, count = 0, kind = \"moe\", repeat = 3 },",
            "count",
        ),
        (
            "{ first = 6, count = 12, kind = \"moe\", repeat = 3 },",
            "{ first = 6, count = 12, kind = \"moe\", repeat = 0 },",
            "repeat",
        ),
        (
            "{ first = 18, count = 6, kind = \"moe\" },",
            "{ first = 4294967295, count = 6, kind = \"moe\" },",
            "first",
        ),
        (
            "{ first = 6, count = 12, kind = \"moe\", repeat = 3 },",
            "{ first = 6, count = 12, kind = \"moe\", repeat = 4294967295 },",
            "repeat",
        ),
        (
            "{ first = 18, count = 6, kind = \"moe\" },",
            "{ first = 6, count = 6, kind = \"dense\" },",
            "kind",
        ),
        (
            "prompt_length = 16",
            "prompt_length = 9223372036854775807",
            "overflow",
        ),
        (
            "expert_routing = \"uniform\"",
            "expert_routing = \"imbalanced\"",
            "imbalanced",
        ),
        (
            "expert_routing = \"uniform\"",
            "expert_routing = \"uniform\"\nimbalanced = { seed = 1, zipf = 0 }",
            "imbalanced",
        ),
        (
            "expert_routing = \"uniform\"",
            "expert_routing = \"imbalanced\"\nimbalanced = { seed = 1, zipf = 2 }",
            "zipf",
        ),
        (
            "expert_routing = \"uniform\"",
            "expert_routing = \"round_robin\"",
            "expert_routing",
        ),
        (
            "compute_ns.decode = { dense = 500, attention_router = 300, expert = 500, combine = 100, final = 300 }",
            "",
            "compute_ns.decode",
        ),
        ("expert = 3000", "expert = 0", "expert"),
        (
            "attention_router = 2000",
            "attention_router = 0",
            "compute_ns",
        ),
        (
            "attention_router = 2000",
            "attention_router = 9223372036854775807",
            "overflow",
        ),
    ] {
        let mutated = replace_once(&ep2, needle, replacement);
        match compile_text(&mutated) {
            Ok(_) => wrong.push(format!("{needle} -> {replacement}: accepted unexpectedly")),
            Err(err) => {
                let msg = err.to_string();
                if !msg.contains(expected) {
                    wrong.push(format!(
                        "{needle} -> {replacement}: expected `{expected}` in `{msg}`"
                    ));
                }
            }
        }
    }
    // Empty layer list refused.
    let empty_layers = replace_once(
        &ep2,
        "layers = [\n  { first = 0, count = 6, kind = \"moe\" },\n  { first = 6, count = 12, kind = \"moe\", repeat = 3 },\n  { first = 18, count = 6, kind = \"moe\" },\n]",
        "layers = []",
    );
    match compile_text(&empty_layers) {
        Ok(_) => wrong.push("empty layers: accepted unexpectedly".into()),
        Err(err) => {
            let msg = err.to_string();
            if !msg.contains("layers") {
                wrong.push(format!("empty layers: expected `layers` in `{msg}`"));
            }
        }
    }
    // Non-SpectrumX topology refused.
    let fat_tree = replace_once(&ep2, "category = \"SpectrumX\"", "category = \"FatTree\"");
    match compile_text(&fat_tree) {
        Ok(_) => wrong.push("non-SpectrumX: accepted unexpectedly".into()),
        Err(err) => {
            let msg = err.to_string();
            if !msg.contains("topology.category") {
                wrong.push(format!(
                    "non-SpectrumX: expected `topology.category` in `{msg}`"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn inference_refuses_uniform_ep_fractional_copy_and_zero_byte_quotient() {
    // 1. Positive fractional copy: EP32, batch = 32, top_k = 8, W = 4,608 B ->
    //    decode routes 8 copies = 36,864 B across 32 ranks -> 1,152 B/peer (1/4 of a copy).
    let ep32 = read_text("inkling-inference-ep32.toml");
    let uniform_fractional = replace_once(
        &replace_once(
            &ep32,
            "expert_routing = \"imbalanced\"",
            "expert_routing = \"uniform\"",
        ),
        "imbalanced = { seed = 7, zipf = 0 }\n",
        "",
    );
    let err = compile_text(&uniform_fractional)
        .map(drop)
        .expect_err("fractional uniform EP32 decode must be refused")
        .to_string();
    assert!(
        err.contains("UnsupportedFractionalUniformEpCopy") && err.contains("decode"),
        "expected UnsupportedFractionalUniformEpCopy for decode, got: {err}"
    );

    // 2. Zero byte quotient: EP32, batch = 32, top_k = 1, hidden = 4, activation_bytes = 2 ->
    //    W = 8 B, decode routes 1 copy = 8 B across 32 ranks -> 8 / 32 = 0 B/peer.
    let zero_quotient = replace_once(
        &replace_once(&uniform_fractional, "top_k = 8", "top_k = 1"),
        "hidden = 2304",
        "hidden = 4",
    );
    let err = compile_text(&zero_quotient)
        .map(drop)
        .expect_err("zero byte quotient uniform decode must be refused")
        .to_string();
    assert!(
        err.contains("UnsupportedFractionalUniformEpCopy"),
        "expected UnsupportedFractionalUniformEpCopy for zero quotient, got: {err}"
    );

    // 3. When decode_steps = 0 and prefill divides evenly, decode is not executed so uniform succeeds.
    //    EP2, batch = 2, prompt_length = 2, decode_steps = 0, top_k = 1 ->
    //    prefill has C = 2 copies (divisible by 2); unexecuted decode would have C = 1.
    let ep2 = read_text("inkling-inference-ep2.toml");
    let prefill_only = replace_once(
        &replace_once(
            &replace_once(
                &replace_once(&ep2, "prompt_length = 16", "prompt_length = 2"),
                "decode_steps = 2",
                "decode_steps = 0",
            ),
            "top_k = 8",
            "top_k = 1",
        ),
        "compute_ns.decode = { dense = 500, attention_router = 300, expert = 500, combine = 100, final = 300 }\n",
        "",
    );
    let image = compile_text(&prefill_only).expect("prefill-only uniform EP2 must succeed");
    assert_eq!(image.host_states.len(), 2);
    let a2a_stages: Vec<u64> = image.host_states[0]
        .stages
        .iter()
        .flatten()
        .filter_map(|s| match s.role {
            StageRole::Collective(id) if id.algorithm == CollectiveAlgorithm::AllToAll => {
                Some(id.chunk_bytes)
            }
            _ => None,
        })
        .collect();
    // 48 MoE apps x 2 directions (dispatch + combine), 1 copy = 4,608 B per peer.
    assert_eq!(a2a_stages.len(), 96);
    assert!(a2a_stages.iter().all(|&b| b == 4608));
}

#[test]
fn inference_sub_4kib_decode_uses_exact_bytes_without_forward_clamp() {
    // Design §3 pin: EP2, batch = 4, top_k = 1, copy width = 512 B (hidden = 256, activation_bytes = 2).
    // Decode row = 2 copies * 512 B = 1,024 B -> exact 512 B per peer (NOT 2,048 B from 4 KiB clamp).
    let ep2 = read_text("inkling-inference-ep2.toml");
    let small = replace_once(
        &replace_once(
            &replace_once(
                &replace_once(
                    &replace_once(&ep2, "batch = 2", "batch = 4"),
                    "prompt_length = 16",
                    "prompt_length = 2",
                ),
                "decode_steps = 2",
                "decode_steps = 1",
            ),
            "hidden = 2304",
            "hidden = 256",
        ),
        "top_k = 8",
        "top_k = 1",
    );
    let small = replace_once(
        &small,
        "layers = [\n  { first = 0, count = 6, kind = \"moe\" },\n  { first = 6, count = 12, kind = \"moe\", repeat = 3 },\n  { first = 18, count = 6, kind = \"moe\" },\n]",
        "layers = [{ first = 0, count = 1, kind = \"moe\" }]",
    );
    let image = compile_text(&small).expect("sub-4 KiB exact inference must compile");

    // Prefill: reqs_per_rank = 2, prompt_length = 2, top_k = 1 -> C = 4, S = 2,048 B -> 1,024 B/peer.
    // Decode:  reqs_per_rank = 2, top_k = 1 -> C = 2, S = 1,024 B -> 512 B/peer.
    let mut chunks = BTreeMap::<u64, usize>::new();
    for host in &image.host_states {
        for stage in host.stages.iter().flatten() {
            if let StageRole::Collective(id) = stage.role {
                assert_eq!(id.algorithm, CollectiveAlgorithm::AllToAll);
                *chunks.entry(id.chunk_bytes).or_default() += 1;
            }
        }
    }
    // 2 ranks x 2 directions (dispatch + combine) = 4 stages at 1,024 B (prefill) and 4 at 512 B (decode).
    assert_eq!(chunks, BTreeMap::from([(512, 4), (1024, 4)]));

    // Also verify it drains to completion with zero drops and exact received bytes.
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(support::unfinished(&scalar), 0);
    assert!(scalar.pending_events.is_empty());
    assert_eq!(scalar.summary.dropped_packets, 0);
    assert_eq!(scalar.summary.received_bytes, 4 * 1024 + 4 * 512);

    #[cfg(feature = "test")]
    {
        let inspected = days::workload::template::inspect(&small).unwrap();
        assert_eq!(inspected.rows.len(), 4);
        assert_eq!(inspected.rows[0].phase, "prefill");
        assert_eq!(inspected.rows[0].raw_bytes, 2048);
        assert_eq!(inspected.rows[0].effective_bytes, 2048);
        assert_eq!(inspected.rows[0].message_bytes, 1024);
        assert_eq!(inspected.rows[2].phase, "decode");
        assert_eq!(inspected.rows[2].microbatch, Some(0));
        assert_eq!(inspected.rows[2].raw_bytes, 1024);
        assert_eq!(inspected.rows[2].effective_bytes, 1024);
        assert_eq!(inspected.rows[2].message_bytes, 512);
    }
}

#[test]
fn uniform_ep2_inkling_conserves_bytes_uses_one_leaf_and_drains_byte_identically() {
    let path = fixture("inkling-inference-ep2.toml");
    let (validated, _) =
        compile_config_validated(&path, RouteWorkers::serial(), Backend::Scalar).unwrap();
    let image = validated.into_image();

    // Reproducibility: a second compile produces the exact same image.
    let image2 = compile_config(&path).unwrap();
    assert_eq!(image, image2);

    assert_eq!(image.host_states.len(), 2);
    assert!(
        image.stage_streams.is_empty(),
        "every stage must stay on stream 0"
    );

    // Verify 1-leaf Spectrum-X routes: every cross-server flow crosses exactly ASW 0 (2 links:
    // host -> ASW 0 -> host) and never crosses a PSW.
    let mut cross_flows = 0_usize;
    let mut prefill_cross_bytes = 0_u64;
    let mut decode_cross_bytes = 0_u64;
    let mut collective_ids = BTreeSet::new();
    for host in &image.host_states {
        for (gen, stage) in host.generators_with_stages() {
            let Some(stage) = stage else { continue };
            if let StageRole::Collective(id) = stage.role {
                assert_eq!(id.algorithm, CollectiveAlgorithm::AllToAll);
                assert_eq!(id.group_size, 2);
                collective_ids.insert(id.collective_id);
                let flow = &image.flows[gen.flow.0 as usize];
                assert_ne!(flow.source, flow.target, "diagonal must be excluded");
                assert_eq!(flow.route.len(), 2, "one-leaf data route must have 2 links");
                assert_eq!(
                    flow.reverse_route.len(),
                    2,
                    "one-leaf feedback route must have 2 links"
                );
                cross_flows += 1;
                match id.chunk_bytes {
                    294_912 => prefill_cross_bytes += id.chunk_bytes,
                    18_432 => decode_cross_bytes += id.chunk_bytes,
                    other => panic!("unexpected EP2 pair chunk_bytes {other}"),
                }
            }
        }
    }
    // 48 MoE apps * 3 phases * 2 directions = 288 collectives, 2 off-diagonal pairs each = 576 flows.
    assert_eq!(collective_ids.len(), 288);
    assert_eq!(cross_flows, 576);
    assert_eq!(prefill_cross_bytes, 56_623_104);
    assert_eq!(decode_cross_bytes, 7_077_888);
    assert_eq!(prefill_cross_bytes + decode_cross_bytes, 63_700_992);

    // Run to completion on Scalar and CPU with 1, 2, and 4 workers.
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(support::unfinished(&scalar), 0);
    assert!(scalar.pending_events.is_empty());
    assert_eq!(scalar.summary.dropped_packets, 0);
    assert_eq!(scalar.summary.received_bytes, 63_700_992);

    // Locate prefill and decode step 1 & 2 completion timestamps per rank.
    // Each phase has 2 * 48 + 1 = 97 compute stages (index 96, 193, 290 are phase markers).
    for rank in 0..2 {
        let computes = host_compute_completions_ns(&scalar, rank);
        assert_eq!(computes.len(), 3 * 97);
        // Prefill marker duration = combine (100) + final (1000) = 1100 ns.
        assert_eq!(computes[96].1, 1_100);
        // Decode markers = combine (100) + final (300) = 400 ns.
        assert_eq!(computes[193].1, 400);
        assert_eq!(computes[290].1, 400);
        let (prefill_end, decode1_end, decode2_end) =
            (computes[96].0, computes[193].0, computes[290].0);
        assert!(0 < prefill_end && prefill_end < decode1_end && decode1_end < decode2_end);
    }

    for workers in [1, 2, 4] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Summary,
        )
        .unwrap()
        .result;
        assert_eq!(
            cpu, scalar,
            "EP2 CPU workers={workers} must match Scalar byte-for-byte"
        );
    }
}

#[test]
fn seeded_ep32_inkling_conserves_copies_matches_transpose_and_validates() {
    let path = fixture("inkling-inference-ep32.toml");
    let (validated, _) =
        compile_config_validated(&path, RouteWorkers::serial(), Backend::Scalar).unwrap();
    let image = validated.into_image();

    // Reproducibility check.
    let image2 = compile_config(&path).unwrap();
    assert_eq!(image, image2);

    assert_eq!(image.host_states.len(), 32);
    assert!(
        image.stage_streams.is_empty(),
        "every stage must stay on stream 0"
    );

    // Independent verification of every seeded matrix (48 apps x 3 phases = 144 matrices, 2 directions each).
    assert_eq!(image.seeded_all_to_alls.len(), 288);
    let mut by_matrix = BTreeMap::<u64, Vec<(u64, SeededAllToAll)>>::new();
    for entry in &image.seeded_all_to_alls {
        assert_eq!(entry.matrix.seed, 7);
        assert_eq!(entry.matrix.group, 0);
        assert_eq!(entry.matrix.experts, 128);
        assert_eq!(entry.matrix.topk, 8);
        assert_eq!(entry.matrix.bytes_per_copy, 4608);
        assert_eq!(entry.matrix.skew, RoutingSkew::Uniform);
        by_matrix
            .entry(entry.matrix.matrix)
            .or_default()
            .push((entry.collective_id, entry.matrix));
    }
    assert_eq!(by_matrix.len(), 144);

    // Map each collective_id to its compiled (source, target) -> (chunk_bytes, is_cross_server) stages.
    let mut compiled_pairs = BTreeMap::<u64, BTreeMap<(u32, u32), (u64, bool)>>::new();
    for (host_idx, host) in image.host_states.iter().enumerate() {
        for (gen, stage) in host.generators_with_stages() {
            let Some(stage) = stage else { continue };
            if let StageRole::Collective(id) = stage.role {
                assert_eq!(id.algorithm, CollectiveAlgorithm::AllToAll);
                assert_eq!(id.group_size, 32);
                let flow = &image.flows[gen.flow.0 as usize];
                assert_eq!(flow.source.0 as usize, host_idx);
                assert_ne!(flow.source, flow.target, "diagonal must be excluded");
                let same_server = (flow.source.0 / 8) == (flow.target.0 / 8);
                let is_cross = !flow.route.is_empty();
                assert_eq!(
                    is_cross, !same_server,
                    "route presence must match server locality"
                );
                let prev = compiled_pairs.entry(id.collective_id).or_default().insert(
                    (flow.source.0 as u32, flow.target.0 as u32),
                    (id.chunk_bytes, is_cross),
                );
                assert!(prev.is_none(), "duplicate pair stage");
            }
        }
    }

    let mut phase_cross = [0_u64; 3];
    let mut phase_same_nonself = [0_u64; 3];
    let mut phase_self = [0_u64; 3];
    let mut phase_empty_cross_dispatch = [0_u64; 3];
    let mut decode_min_max = (u64::MAX, 0_u64);

    for m_id in 0..144_u64 {
        let phase_idx = (m_id / 48) as usize;
        let expected_tokens = if phase_idx == 0 { 16 } else { 1 };
        let pair = &by_matrix[&m_id];
        assert_eq!(pair.len(), 2);
        let (disp_cid, disp_mat) = pair[0];
        let (comb_cid, comb_mat) = pair[1];
        assert!(!disp_mat.transpose && comb_mat.transpose);
        assert_eq!(disp_mat.tokens, expected_tokens);
        assert_eq!(comb_mat.tokens, expected_tokens);

        let disp_expected = disp_mat.bytes(32).unwrap();
        let comb_expected = comb_mat.bytes(32).unwrap();
        let disp_actual = compiled_pairs.get(&disp_cid).cloned().unwrap_or_default();
        let comb_actual = compiled_pairs.get(&comb_cid).cloned().unwrap_or_default();

        // Whole-copy conservation, diagonal exclusion, exact transpose, same-server vs cross-server.
        let expected_row_bytes = expected_tokens * 8 * 4608;
        for src in 0..32_u32 {
            assert_eq!(disp_expected[(src * 32 + src) as usize], 0);
            assert_eq!(comb_expected[(src * 32 + src) as usize], 0);
            let mut row_wire = 0_u64;
            for dst in 0..32_u32 {
                let d_bytes = disp_expected[(src * 32 + dst) as usize];
                let c_bytes = comb_expected[(dst * 32 + src) as usize];
                assert_eq!(
                    d_bytes, c_bytes,
                    "combine must be exact transpose of dispatch"
                );
                assert_eq!(d_bytes % 4608, 0, "whole-copy bytes required");
                row_wire += d_bytes;
                let same_server = (src / 8) == (dst / 8);
                if src == dst {
                    assert!(!disp_actual.contains_key(&(src, dst)));
                    assert!(!comb_actual.contains_key(&(dst, src)));
                } else if d_bytes == 0 {
                    assert!(!disp_actual.contains_key(&(src, dst)));
                    assert!(!comb_actual.contains_key(&(dst, src)));
                    if !same_server {
                        phase_empty_cross_dispatch[phase_idx] += 1;
                    }
                } else {
                    assert_eq!(disp_actual.get(&(src, dst)), Some(&(d_bytes, !same_server)));
                    assert_eq!(comb_actual.get(&(dst, src)), Some(&(c_bytes, !same_server)));
                    if same_server {
                        phase_same_nonself[phase_idx] += d_bytes + c_bytes;
                    } else {
                        phase_cross[phase_idx] += d_bytes + c_bytes;
                        if phase_idx > 0 {
                            decode_min_max.0 = decode_min_max.0.min(d_bytes);
                            decode_min_max.1 = decode_min_max.1.max(d_bytes);
                        }
                    }
                }
            }
            assert!(row_wire <= expected_row_bytes);
            phase_self[phase_idx] += 2 * (expected_row_bytes - row_wire);
        }
    }

    // Exact match against Phase 0 standalone seeded-matrix check (both directions).
    assert_eq!(phase_cross[0], 1_360_410_624);
    assert_eq!(phase_cross[1], 84_510_720);
    assert_eq!(phase_cross[2], 84_824_064);
    assert_eq!(phase_same_nonself[0], 2 * 198_245_376);
    assert_eq!(phase_same_nonself[1], 2 * 12_529_152);
    assert_eq!(phase_same_nonself[2], 2 * 12_473_856);
    assert_eq!(phase_self[0], 2 * 27_518_976);
    assert_eq!(phase_self[1], 2 * 1_838_592);
    assert_eq!(phase_self[2], 2 * 1_737_216);
    // Conservation: cross + same_nonself + self == 2 * 48 * 32 * tokens * top_k * W.
    for (p, tokens) in [(0, 16_u64), (1, 1), (2, 1)] {
        assert_eq!(
            phase_cross[p] + phase_same_nonself[p] + phase_self[p],
            2 * 48 * 32 * tokens * 8 * 4608
        );
    }
    assert_eq!(phase_empty_cross_dispatch, [579, 28_377, 28_378]);
    assert_eq!(decode_min_max, (4608, 13_824));
}

#[test]
#[ignore = "release gate: simulate 32-GPU Inkling EP32 inference on Scalar and CPU 1/2/4"]
fn seeded_ep32_inkling_drains_across_servers_and_is_cpu_byte_identical() {
    let path = fixture("inkling-inference-ep32.toml");
    let (validated, _) =
        compile_config_validated(&path, RouteWorkers::serial(), Backend::Scalar).unwrap();
    let image = validated.into_image();

    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(support::unfinished(&scalar), 0);
    assert!(scalar.pending_events.is_empty());
    assert_eq!(scalar.summary.dropped_packets, 0);
    let total_cross = 1_360_410_624_u128 + 84_510_720 + 84_824_064;
    assert_eq!(scalar.summary.received_bytes, total_cross);

    for rank in 0..32 {
        let computes = host_compute_completions_ns(&scalar, rank);
        assert_eq!(computes.len(), 3 * 97);
        let (prefill_end, decode1_end, decode2_end) =
            (computes[96].0, computes[193].0, computes[290].0);
        assert!(0 < prefill_end && prefill_end < decode1_end && decode1_end < decode2_end);
    }

    for workers in [1, 2, 4] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Summary,
        )
        .unwrap()
        .result;
        assert_eq!(
            cpu, scalar,
            "EP32 CPU workers={workers} must match Scalar byte-for-byte"
        );
    }
}

#[test]
fn inference_accumulates_dense_and_terminal_delays_and_preserves_order() {
    // Mixed dense + MoE with repeats: dense(0), moe(1), dense(2), repeat=2 for [1..=2] ->
    // sequence: D(0), M(1), D(2), M(1), D(2)
    let ep2 = read_text("inkling-inference-ep2.toml");
    let mixed = replace_once(
        &replace_once(&ep2, "decode_steps = 2", "decode_steps = 1"),
        "layers = [\n  { first = 0, count = 6, kind = \"moe\" },\n  { first = 6, count = 12, kind = \"moe\", repeat = 3 },\n  { first = 18, count = 6, kind = \"moe\" },\n]",
        "layers = [\n  { first = 0, count = 1, kind = \"dense\" },\n  { first = 1, count = 1, kind = \"moe\", repeat = 2 },\n  { first = 2, count = 1, kind = \"dense\" },\n]",
    );
    let image = compile_text(&mixed).unwrap();
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(support::unfinished(&scalar), 0);
    assert!(scalar.pending_events.is_empty());

    // Prefill compute stages per rank:
    //   0: dense(3000) + attention_router(2000) = 5000 (before MoE 0 dispatch)
    //   1: expert(3000) (before MoE 0 combine)
    //   2: combine(100) + attention_router(2000) = 2100 (before MoE 1 dispatch)
    //   3: expert(3000) (before MoE 1 combine)
    //   4: combine(100) + dense(3000) + final(1000) = 4100 (prefill marker)
    // Decode 0 compute stages per rank:
    //   5: dense(500) + attention_router(300) = 800
    //   6: expert(500)
    //   7: combine(100) + attention_router(300) = 400
    //   8: expert(500)
    //   9: combine(100) + dense(500) + final(300) = 900 (decode 0 marker)
    let expected_durations = [5000, 3000, 2100, 3000, 4100, 800, 500, 400, 500, 900];
    for rank in 0..2 {
        let computes = host_compute_completions_ns(&scalar, rank);
        let durations: Vec<u64> = computes.iter().map(|&(_, d)| d).collect();
        assert_eq!(durations, expected_durations, "rank {rank}");
        for pair in computes.windows(2) {
            assert!(
                pair[0].0 < pair[1].0,
                "stages must execute strictly in order"
            );
        }
    }

    // Dense-only inference preserves every phase's terminal delay with zero collectives.
    let dense_only = replace_once(
        &mixed,
        "layers = [\n  { first = 0, count = 1, kind = \"dense\" },\n  { first = 1, count = 1, kind = \"moe\", repeat = 2 },\n  { first = 2, count = 1, kind = \"dense\" },\n]",
        "layers = [{ first = 0, count = 2, kind = \"dense\" }]",
    );
    let image = compile_text(&dense_only).unwrap();
    let (net, notify, computes) = support::stage_kinds(&image);
    assert!(net.is_empty() && notify == 0);
    assert_eq!(computes, 4); // 2 phases x 2 ranks
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(support::unfinished(&scalar), 0);
    assert!(scalar.pending_events.is_empty());
    for rank in 0..2 {
        let times = host_compute_completions_ns(&scalar, rank);
        // Prefill: 2 * 3000 + 1000 = 7000 ns; Decode 0: 2 * 500 + 300 = 1300 ns -> ends at 8300 ns.
        assert_eq!(times, vec![(7000, 7000), (8300, 1300)]);
    }
}

#[test]
fn inference_sparse_seeded_empty_rows_and_empty_exchanges_preserve_rank_local_dependencies() {
    // 4 GPUs on 4 servers (1 GPU/server, 1 leaf ASW), EP4, top_k = 1, batch = 4, prompt_length = 1,
    // decode_steps = 1, 2 MoE layers -> 4 matrices (m = 0..4), 1 copy per rank.
    // With seed = 32, zipf = 1, experts = 128, top_k = 1, tokens = 1:
    //   matrix 0 is collectively empty (every rank routes its single copy to itself),
    //   and later matrices contain ranks with empty outgoing rows alongside active remote pairs.
    let ep2 = read_text("inkling-inference-ep2.toml");
    let sparse = replace_once(
        &replace_once(
            &replace_once(
                &replace_once(
                    &replace_once(
                        &replace_once(
                            &replace_once(
                                &replace_once(&ep2, "gpus = 2\n", "gpus = 4\n"),
                                "nics_per_asw = 2",
                                "nics_per_asw = 4",
                            ),
                            "batch = 2",
                            "batch = 4",
                        ),
                        "prompt_length = 16",
                        "prompt_length = 1",
                    ),
                    "decode_steps = 2",
                    "decode_steps = 1",
                ),
                "top_k = 8",
                "top_k = 1",
            ),
            "parallelism = { tp = 1, ep = 2 }",
            "parallelism = { tp = 1, ep = 4 }",
        ),
        "expert_routing = \"uniform\"",
        "expert_routing = \"imbalanced\"\nimbalanced = { seed = 32, zipf = 1 }",
    );
    let sparse = replace_once(
        &sparse,
        "layers = [\n  { first = 0, count = 6, kind = \"moe\" },\n  { first = 6, count = 12, kind = \"moe\", repeat = 3 },\n  { first = 18, count = 6, kind = \"moe\" },\n]",
        "layers = [{ first = 0, count = 4, kind = \"moe\" }]",
    );

    // Independently verify that this seed exercises BOTH a collectively empty matrix
    // AND a partially sparse matrix with an empty outgoing row.
    let mut saw_empty_exchange = false;
    let mut saw_empty_row_in_nonempty = false;
    let mut expected_total_bytes = 0_u64;
    for matrix in 0..8_u64 {
        let mat = SeededAllToAll {
            seed: 32,
            matrix,
            group: 0,
            transpose: false,
            experts: 128,
            topk: 1,
            tokens: 1,
            bytes_per_copy: 4608,
            skew: RoutingSkew::Zipf1,
        };
        let bytes = mat.bytes(4).unwrap();
        let total: u64 = bytes.iter().sum();
        expected_total_bytes += 2 * total;
        if total == 0 {
            saw_empty_exchange = true;
        } else if bytes
            .as_chunks::<4>()
            .0
            .iter()
            .any(|row| row.iter().all(|&b| b == 0))
        {
            saw_empty_row_in_nonempty = true;
        }
    }
    assert!(
        saw_empty_exchange,
        "fixture must exercise a collectively empty exchange"
    );
    assert!(
        saw_empty_row_in_nonempty,
        "fixture must exercise an empty outgoing row in a nonempty exchange"
    );

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sparse.toml");
    fs::write(&path, &sparse).unwrap();
    let (validated, _) =
        compile_config_validated(&path, RouteWorkers::serial(), Backend::Scalar).unwrap();
    let image = validated.into_image();

    // Every compute stage after the first on each rank must still have at least one local
    // predecessor (chaining through compute release even when an exchange or row is empty).
    for (rank, host) in image.host_states.iter().enumerate() {
        let mut root_computes = 0_usize;
        let mut dependent_computes = 0_usize;
        for stage in host.stages.iter().flatten() {
            if let StageRole::Compute(_) = stage.role {
                if stage.dependencies.local.count() == 0
                    && stage.dependencies.inbound_predecessor_bytes == 0
                {
                    root_computes += 1;
                } else {
                    assert!(
                        stage.dependencies.local.count() >= 1,
                        "rank {rank}: post-exchange compute must retain local predecessor"
                    );
                    dependent_computes += 1;
                }
            }
        }
        // 2 phases x (2 * 4 + 1) = 18 compute stages per rank: 1 root + 17 chained.
        assert_eq!(root_computes, 1, "rank {rank}");
        assert_eq!(dependent_computes, 17, "rank {rank}");
    }

    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(support::unfinished(&scalar), 0);
    assert!(scalar.pending_events.is_empty());
    assert_eq!(scalar.summary.dropped_packets, 0);
    assert_eq!(
        scalar.summary.received_bytes,
        u128::from(expected_total_bytes)
    );

    for rank in 0..4 {
        let times = host_compute_completions_ns(&scalar, rank);
        assert_eq!(times.len(), 18);
        for pair in times.windows(2) {
            assert!(
                pair[0].0 < pair[1].0,
                "rank {rank} compute stages must serialize"
            );
        }
    }

    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .unwrap()
    .result;
    assert_eq!(cpu, scalar);
}

#[test]
fn spectrum_x_nics_per_asw_above_u32_returns_error_without_panicking() {
    let ep2 = read_text("inkling-inference-ep2.toml");
    let text = replace_once(&ep2, "nics_per_asw = 2", "nics_per_asw = 4294967296");
    let err = compile_text(&text)
        .map(drop)
        .expect_err("nics_per_asw = 2^32 must return a named error, never panic")
        .to_string();
    assert!(
        err.contains("nics_per_asw") && err.contains("overflow"),
        "unexpected error: {err}"
    );

    // Training reaches the same shared RailTopology::new validation path.
    let training = read_text("inkling-mini.toml");
    let training_text = replace_once(&training, "nics_per_asw = 2", "nics_per_asw = 4294967296");
    let err = compile_text(&training_text)
        .map(drop)
        .expect_err("training nics_per_asw = 2^32 must return a named error, never panic")
        .to_string();
    assert!(
        err.contains("nics_per_asw") && err.contains("overflow"),
        "unexpected training error: {err}"
    );
}

#[test]
fn spectrum_x_segment_above_u32_returns_error_without_panicking() {
    // Both gpus_per_server = 2 and nics_per_asw = 2^31 fit u32 individually,
    // but their product (segment = 2^32) overflows RailProfile::segment_gpus().
    let ep2 = read_text("inkling-inference-ep2.toml");
    let text = replace_once(
        &replace_once(&ep2, "gpus_per_server = 1", "gpus_per_server = 2"),
        "nics_per_asw = 2",
        "nics_per_asw = 2147483648",
    );
    let err = compile_text(&text)
        .map(drop)
        .expect_err("segment = 2^32 must return a named error, never panic")
        .to_string();
    assert!(
        err.contains("segment") && err.contains("overflow"),
        "unexpected error: {err}"
    );

    // Training (inkling-mini.toml already has gpus_per_server = 2) reaches the same path.
    let training = read_text("inkling-mini.toml");
    let training_text = replace_once(&training, "nics_per_asw = 2", "nics_per_asw = 2147483648");
    let err = compile_text(&training_text)
        .map(drop)
        .expect_err("training segment = 2^32 must return a named error, never panic")
        .to_string();
    assert!(
        err.contains("segment") && err.contains("overflow"),
        "unexpected training error: {err}"
    );
}
