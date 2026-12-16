//! Compile serial training templates through the public scenario entry points.
//! The ignored tests use full parameter counts, including the four-rank completion run.

#[path = "support/image_fnv.rs"]
mod image_fnv;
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
    Backend, CollectiveAlgorithm, CpuConfig, ObservationMode, SimulationImage, StageRole,
    run_cpu_with_observations, run_scalar_with_observations,
};

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/workloads")
        .join(name)
}

fn read_fixture(name: &str) -> toml::Value {
    toml::from_str(&fs::read_to_string(fixture(name)).unwrap()).unwrap()
}

fn compile_text(text: &str) -> Result<SimulationImage, CompileError> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("native.toml");
    fs::write(&path, text).unwrap();
    compile_config(path)
}

fn compile_variant(config: &toml::Value) -> Result<SimulationImage, CompileError> {
    // Preserve the scenario's original fabric and transport. The compiler reads exact decimal
    // literals and requires inline packet distributions in its ordinary traffic parser.
    use std::fmt::Write;
    let original = fs::read_to_string(fixture("inkling-mini.toml")).unwrap();
    let (fabric, workload) = original.split_once("[workload.template]").unwrap();
    let (_, transport) = workload
        .split_once("[workload.template.transport]")
        .unwrap();
    let mut text = format!("{fabric}[workload.template]\n");
    for (field, value) in config["workload"]["template"].as_table().unwrap() {
        if field != "transport" {
            writeln!(text, "{field} = {value}").unwrap();
        }
    }
    text.push_str("[workload.template.transport]");
    text.push_str(transport);
    compile_text(&text)
}

fn check_example_fabric(name: &str) {
    let original = fs::read_to_string(fixture(name)).unwrap();
    let config: toml::Table = toml::from_str(&original).unwrap();
    let topology = &config["topology"]["spectrum_x"];
    let world = topology["gpus"].as_integer().unwrap();
    let next_server = topology["gpus_per_server"].as_integer().unwrap();
    let (fabric, workload) = original.split_once("[workload.template]").unwrap();
    let (_, transport) = workload
        .split_once("[workload.template.transport]")
        .unwrap();
    let transport = transport
        .replace(
            "[workload.template.transport.traffic]",
            "[collective.traffic]\nsize = 9000",
        )
        .replace(
            "[workload.template.transport.traffic.",
            "[collective.traffic.",
        );
    let text = format!(
        "{fabric}[[collective]]\ncollective_type = \"SendRecv\"\nflow_count = 2\nsources = [0, {next_server}]\n{transport}"
    );
    let image = compile_text(&text).unwrap_or_else(|err| panic!("{name}: {err}"));
    assert_eq!(image.host_states.len(), world as usize);
    assert!(image.flows.iter().any(|flow| !flow.route.is_empty()));
}

#[test]
fn four_rank_inkling_fabric_carries_an_ordinary_cross_server_collective() {
    check_example_fabric("inkling-mini.toml");
}

// A multi-channel ring has many stage records per host. Count each group instance once.
type Operations = BTreeMap<(CollectiveAlgorithm, u32, u64), usize>;

fn operations_at_rank_zero(image: &SimulationImage) -> Operations {
    let mut ids = BTreeSet::new();
    let mut counts = BTreeMap::new();
    for stage in image.host_states[0].stages.iter().flatten() {
        let StageRole::Collective(id) = stage.role else {
            continue;
        };
        if ids.insert(id.collective_id) {
            *counts
                .entry((id.algorithm, id.group_size, id.declared_total_bytes))
                .or_default() += 1;
        }
    }
    counts
}

fn rejection(config: &toml::Value, field: &str, value: Option<&str>) -> Option<String> {
    match compile_variant(config) {
        Ok(_) => Some(format!("{field}: configuration was accepted")),
        Err(error) => {
            let reason = error.to_string();
            (!reason.contains(field) || value.is_some_and(|value| !reason.contains(value)))
                .then(|| format!("{field} {value:?}: {reason}"))
        }
    }
}

#[test]
fn the_fixed_profile_rejects_each_unsupported_flag_by_name() {
    use toml::Value;
    let mut wrong = Vec::new();
    for (table, field, value) in [
        ("optimizer", "model_dtype", Value::from("fp16")),
        ("optimizer", "loss_scaling", Value::from("static")),
        ("optimizer", "loss_scaling", Value::from("dynamic")),
        ("optimizer", "clip_grad", Value::from(0.0)),
        ("optimizer", "step", Value::from("first")),
        ("optimizer", "check_success", Value::from(false)),
        ("optimizer", "report_grad_norm", Value::from(false)),
        ("optimizer", "log_zeros", Value::from(true)),
        ("loss", "cross_entropy", Value::from("fused")),
        ("loss", "per_token_normalization", Value::from(true)),
    ] {
        let mut config = read_fixture("inkling-mini.toml");
        let token = value.to_string();
        let token = token.trim_matches('"');
        config["workload"]["template"][table][field] = value;
        wrong.extend(rejection(&config, field, Some(token)));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn every_wire_precision_is_required_independently() {
    let mut wrong = Vec::new();
    for field in ["activation_bytes", "parameter_bytes", "gradient_bytes"] {
        let mut config = read_fixture("inkling-mini.toml");
        let template = config["workload"]["template"].as_table_mut().unwrap();
        template.remove(field).unwrap();
        wrong.extend(rejection(&config, field, None));
    }
    for (field, width) in [
        ("activation_bytes", 0),
        ("parameter_bytes", 1),
        ("gradient_bytes", 3),
    ] {
        let mut config = read_fixture("inkling-mini.toml");
        config["workload"]["template"][field] = width.into();
        wrong.extend(rejection(&config, field, None));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn invalid_layer_ranges_parameter_ledgers_and_group_geometry_are_refused() {
    let valid = read_fixture("inkling-mini.toml");
    let mut wrong = Vec::new();
    for (path, value, field) in [
        ("layers.1.repeat", 0, "repeat"),
        ("layers.1.count", 0, "count"),
        ("layers.1.repeat", i64::from(u32::MAX), "repeat"),
        ("layers.2.first", i64::from(u32::MAX), "first"),
        ("sequence_length", i64::MAX - 1, "activation"),
        (
            "routed_expert_parameters",
            26_070_385_153,
            "routed_expert_parameters",
        ),
        ("tp_replicas.sum", 1_609_204_225, "tp_replicas"),
        (
            "routed_expert_parameters",
            24_461_180_930,
            "routed_expert_parameters",
        ),
        ("hidden", 0, "hidden"),
        ("top_k", 129, "top_k"),
        ("global_batch", 3, "global_batch"),
        ("parallelism.pp", 2, "pp"),
        ("parallelism.ep", 3, "ep"),
    ] {
        let mut config = valid.clone();
        let mut slot = &mut config["workload"]["template"];
        for key in path.split('.') {
            slot = match key.parse::<usize>() {
                Ok(index) => &mut slot[index],
                Err(_) => &mut slot[key],
            };
        }
        *slot = toml::Value::Integer(value);
        wrong.extend(rejection(&config, field, None));
    }
    let mut config = valid.clone();
    config["workload"]["template"]["layers"][2]["first"] = toml::Value::Integer(6);
    config["workload"]["template"]["layers"][2]["kind"] = toml::Value::from("dense");
    wrong.extend(rejection(&config, "kind", None));
    let mut config = valid.clone();
    let template = &mut config["workload"]["template"];
    template["layers"].as_array_mut().unwrap().truncate(1);
    template["layers"][0]["count"] = toml::Value::Integer(i64::from(u32::MAX));
    template["global_batch"] = toml::Value::Integer(i64::from(u32::MAX) * 2);
    wrong.extend(rejection(&config, "issue ticks", None));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn sequence_parallelism_splits_the_sequence_axis_even_when_tokens_divide() {
    let mut wrong = Vec::new();
    for (routing, micro_batch) in [("uniform", 1), ("imbalanced", 2)] {
        let mut config = read_fixture("inkling-mini.toml");
        let t = config["workload"]["template"].as_table_mut().unwrap();
        t.insert("sequence_length".into(), 3.into());
        t.insert("micro_batch".into(), micro_batch.into());
        t.insert("global_batch".into(), (micro_batch * 2).into());
        if routing == "imbalanced" {
            t.insert("expert_routing".into(), routing.into());
            t.insert(
                "imbalanced".into(),
                toml::toml! { seed = 11
                zipf = 1 }
                .into(),
            );
        }
        if let Some(error) = rejection(&config, "sequence_length", Some("3")) {
            wrong.push(format!("{routing}: {error}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_floored_nonzero_chunk_cannot_drop_a_tagged_gradient_element() {
    let mut config = read_fixture("inkling-mini.toml");
    let t = &mut config["workload"]["template"];
    // Keep TP2 server-local. Ten bytes across two ranks and two channels leaves a remainder.
    t["gradient_bytes"] = 2.into();
    t["tp_replicas"] = toml::toml! { sum = 5
    average = 0
    other = 7_196_155 }
    .into();
    assert_eq!(rejection(&config, "tp_grad_sum", Some("10")), None);
}

#[test]
fn shared_experts_require_a_named_refusal() {
    let mut config = read_fixture("inkling-mini.toml");
    config["workload"]["template"]
        .as_table_mut()
        .unwrap()
        .insert("shared_experts".into(), 1.into());
    assert_eq!(
        rejection(
            &config,
            "shared_experts",
            Some("shared_experts = 1 is unsupported")
        ),
        None
    );
}

#[test]
fn four_rank_inkling_uses_every_mapped_norm_and_router_tensor() {
    check_inkling_replica_ledger("inkling-mini.toml");
}

fn check_inkling_replica_ledger(name: &str) {
    // Twenty ordinary attention norms, four triples of special Q/K/V norms,
    // twenty-four MLP norms, two endpoint norms, and each layer's router weight and bias.
    let elements = (20 + 4 * 3 + 24 + 2) * 2_304 + 24 * 128 * (2_304 + 1);
    let config = read_fixture(name);
    assert_eq!(
        config["workload"]["template"]["tp_replicas"]["sum"].as_integer(),
        Some(elements),
        "{name}"
    );
}

#[test]
fn an_inkling_loop_reuses_weights_and_repeats_all_layer_communications() {
    use CollectiveAlgorithm::{AllGather, AllToAll, ReduceScatter};
    let mut config = read_fixture("inkling-mini.toml");
    for (repeats, visits) in [(1, 24), (3, 48)] {
        config["workload"]["template"]["layers"][1]["repeat"] = toml::Value::Integer(repeats);
        let image = compile_variant(&config).unwrap();
        assert_eq!(image.host_states.len(), 4);
        let ops = operations_at_rank_zero(&image);
        // One FP8/BF16-independent int64 token-count gather, then dispatch + combine
        // in forward and their inverses in backward. All four ranks participate in metadata.
        assert_eq!(ops.get(&(AllGather, 4, 8 * 128 * 4)), Some(&visits));
        assert_eq!(
            ops.get(&(AllToAll, 2, 2 * 16 * 2304 * 8 / 2)),
            Some(&(4 * visits))
        );
        let replicated = 7_214_592_u64;
        let ordinary = (26_070_385_152 - 24_461_180_928 - replicated) / 2 + replicated;
        assert_eq!(ops.get(&(ReduceScatter, 2, 4 * ordinary)), Some(&1));
        assert_eq!(ops.get(&(AllGather, 2, 2 * ordinary)), Some(&2));
        // DP/EP = 1: no other RS and no expert AG are generated.
        assert_eq!(
            ops.keys()
                .filter(|(algorithm, _, _)| *algorithm == ReduceScatter)
                .count(),
            1
        );
    }
}

#[test]
fn activation_and_gradient_widths_change_only_their_own_payloads() {
    use CollectiveAlgorithm::{AllGather, AllToAll, ReduceScatter};
    let ordinary = (26_070_385_152_u64 - 24_461_180_928 - 7_214_592) / 2 + 7_214_592;
    for (activation, gradient) in [(2_i64, 4_i64), (1, 4), (2, 2)] {
        let mut config = read_fixture("inkling-mini.toml");
        config["workload"]["template"]["activation_bytes"] = activation.into();
        config["workload"]["template"]["gradient_bytes"] = gradient.into();
        let ops = operations_at_rank_zero(&compile_variant(&config).unwrap());
        let dispatch = activation as u64 * 16 * 2304 * 8 / 2;
        assert_eq!(ops.get(&(AllToAll, 2, dispatch)), Some(&(4 * 48)));
        // Router probabilities have BF16 width even with FP8 activations.
        assert_eq!(ops.get(&(AllToAll, 2, 2 * 16 * 8 / 2)), Some(&(2 * 48)));
        assert_eq!(
            ops.get(&(ReduceScatter, 2, gradient as u64 * ordinary)),
            Some(&1)
        );
        assert_eq!(ops.get(&(AllGather, 2, 2 * ordinary)), Some(&2));
        assert_eq!(ops.get(&(AllGather, 4, 8 * 128 * 4)), Some(&48));
    }
}

#[test]
fn compute_uses_the_default_or_the_per_visit_direction_table() {
    let config = read_fixture("inkling-mini.toml");
    let image = compile_variant(&config).unwrap();
    let mut explicit = config.clone();
    explicit["workload"]["template"]
        .as_table_mut()
        .unwrap()
        .insert("compute_ns".into(), 1.into());
    assert!(
        image == compile_variant(&explicit).unwrap(),
        "default model compute is 1 ns"
    );
    let rank_zero_delay = |fwd: i64, ig: i64, wg: i64| {
        let mut config = read_fixture("inkling-mini.toml");
        let table = toml::toml! { moe = { fwd = fwd, ig = ig, wg = wg } };
        config["workload"]["template"]
            .as_table_mut()
            .unwrap()
            .insert("compute_ns".into(), table.into());
        compile_variant(&config).unwrap().host_states[0]
            .stages
            .iter()
            .flatten()
            .map(|stage| match stage.role {
                StageRole::Compute(compute) => compute.duration_ns,
                StageRole::Collective(_) => 0,
            })
            .sum::<u64>()
    };
    assert_eq!(
        rank_zero_delay(31, 42, 53) - rank_zero_delay(30, 40, 50),
        48 * (1 + 2 + 3)
    );
}

#[test]
#[ignore = "release gate: simulate the full four-rank Inkling decoder step"]
fn four_rank_inkling_drains_across_servers_and_is_cpu_byte_identical() {
    let image = compile_config(fixture("inkling-mini.toml")).unwrap();
    assert_eq!(image.host_states.len(), 4);
    assert!(
        support::stage_kinds(&image)
            .0
            .iter()
            .any(|(algorithm, count)| *algorithm == CollectiveAlgorithm::AllToAll && *count > 0)
    );
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(support::unfinished(&scalar), 0);
    assert!(scalar.pending_events.is_empty());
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
        assert_eq!(cpu, scalar, "CPU workers={workers}");
    }
}

// Run separately in release to avoid retaining multiple datacenter images at once.
fn assert_datacenter_shape(
    name: &str,
    world: usize,
    ep: u32,
    moe_visits: usize,
    all_to_all_bytes: u64,
    experts: u64,
    shard_elements: (u64, u64),
) {
    let (validated, _) =
        compile_config_validated(fixture(name), RouteWorkers::serial(), Backend::Scalar).unwrap();
    let image = validated.into_image();
    assert_eq!(image.host_states.len(), world);
    let ops = operations_at_rank_zero(&image);
    let metadata_bytes = 8 * experts * u64::from(2 * ep);
    use CollectiveAlgorithm::{AllGather, AllToAll, ReduceScatter};
    assert_eq!(
        ops.get(&(AllGather, 2 * ep, metadata_bytes)),
        Some(&moe_visits),
        "{name}: joint token-count gathers"
    );
    assert_eq!(
        ops.get(&(AllToAll, ep, all_to_all_bytes)),
        Some(&(4 * moe_visits)),
        "{name}: forward and backward EP exchanges"
    );
    let dp = u32::try_from(world / 2).unwrap();
    for (ranks, elements) in [(dp, shard_elements.0), (dp / ep, shard_elements.1)] {
        assert_eq!(
            ops.get(&(AllGather, ranks, 2 * elements)),
            Some(&2),
            "{name}: parameter gather"
        );
        assert_eq!(
            ops.get(&(ReduceScatter, ranks, 4 * elements)),
            Some(&1),
            "{name}: gradient reduce-scatter"
        );
    }
    if name == "inkling-datacenter.toml" {
        let fingerprint = image_fnv::fingerprint(&image);
        println!(
            "record=p19_inkling_image flows={} image_bytes={} fnv1a64={:#018x}",
            fingerprint.flows, fingerprint.debug_bytes, fingerprint.debug_fnv1a64
        );
        assert_eq!(
            fingerprint,
            image_fnv::ImageFingerprint {
                flows: 83_228_672,
                debug_bytes: 347_685_096_241,
                debug_fnv1a64: 0x570b_16a9_9bf6_c5c7,
            }
        );
    }
}

#[test]
#[ignore = "release gate: validate the complete 1024-rank Inkling image"]
fn datacenter_inkling_includes_all_shared_weight_visits_and_both_optimizer_buckets() {
    check_example_fabric("inkling-datacenter.toml");
    check_inkling_replica_ledger("inkling-datacenter.toml");
    let ordinary = (26_070_385_152 - 24_461_180_928 - 7_214_592) / 2 + 7_214_592;
    let expert = 24_461_180_928 / (2 * 32);
    assert_datacenter_shape(
        "inkling-datacenter.toml",
        1024,
        32,
        96,
        2 * 4096 * 2304 * 8 / 2,
        128,
        (ordinary, expert),
    );
}

#[test]
#[ignore = "release gate: validate the complete 1024-rank Qwen-like image"]
fn the_flagship_qwen_template_uses_its_checkpoint_ledger() {
    check_example_fabric("qwen3.toml");
    assert_datacenter_shape(
        "qwen3.toml",
        1024,
        32,
        96,
        67_108_864,
        128,
        (776_943_616, 452_984_832),
    );
}

#[test]
fn imbalanced_routing_pairs_each_visits_dispatch_with_its_transpose() {
    use days_executor::RoutingSkew;

    let mut config = read_fixture("inkling-mini.toml");
    let table = config["workload"]["template"].as_table_mut().unwrap();
    table.insert("expert_routing".into(), "imbalanced".into());
    table.insert(
        "imbalanced".into(),
        toml::toml! { seed = 11
        zipf = 1 }
        .into(),
    );
    let image = compile_variant(&config).expect("native imbalanced EP template");
    let mut visits = BTreeMap::new();
    for entry in image.seeded_all_to_alls {
        let m = entry.matrix;
        assert_eq!((m.seed, m.experts, m.topk, m.tokens), (11, 128, 8, 8));

        assert_eq!(m.skew, RoutingSkew::Zipf1);
        visits
            .entry((m.matrix, m.group))
            .or_insert_with(Vec::new)
            .push((m.bytes_per_copy, m.transpose));
    }
    assert_eq!(visits.len(), 48 * 2);
    for layer_visit in 0..48 {
        for ep_group in 0..2 {
            let activation = 2 * 2304;
            // Probability EP shares the activation dispatch's matrix and transpose;
            // combine exchanges only activations in each direction.
            assert_eq!(
                visits[&(layer_visit, ep_group)],
                [
                    (activation, false),
                    (2, false),
                    (activation, true),
                    (activation, false),
                    (2, true),
                    (activation, true),
                ]
            );
        }
    }
}

#[test]
fn layout_cross_server_tensor_parallelism_is_refused_for_uniform_moe_and_dense_layers() {
    let original = include_str!("../configs/workloads/inkling-mini.toml")
        .replace("gpus_per_server = 2", "gpus_per_server = 1");
    for text in [
        original.clone(),
        original.replace("kind = \"moe\"", "kind = \"dense\""),
    ] {
        let err = compile_text(&text)
            .map(drop)
            .expect_err("TP2 spans two servers");
        assert!(
            err.to_string().contains("UnsupportedCrossServerTemplateTp"),
            "{err}"
        );
    }
}

#[test]
fn layout_uniform_ep_cannot_split_one_copy_across_two_destinations() {
    let text = include_str!("../configs/workloads/inkling-mini.toml")
        .replace("sequence_length = 16", "sequence_length = 2")
        .replace("top_k = 8", "top_k = 1");
    let err = compile_text(&text)
        .map(drop)
        .expect_err("one routed copy cannot divide across EP2");
    assert!(
        err.to_string()
            .contains("UnsupportedFractionalUniformEpCopy"),
        "{err}"
    );

    // Two source copies give each peer one complete activation and BF16 probability.
    let image = compile_text(&text.replace("sequence_length = 2", "sequence_length = 4")).unwrap();
    let mut chunks = BTreeMap::new();
    for stage in image
        .host_states
        .iter()
        .flat_map(|host| host.stages.iter().flatten())
    {
        let StageRole::Collective(id) = stage.role else {
            continue;
        };
        if id.algorithm == CollectiveAlgorithm::AllToAll {
            *chunks.entry(id.chunk_bytes).or_insert(0) += 1;
        }
    }
    assert_eq!(chunks, BTreeMap::from([(2, 384), (4608, 768)]));
}

#[test]
fn layout_uniform_ep_forward_clamp_must_also_preserve_whole_activations() {
    // Two 1,200-byte copies divide across EP2. The forward clamp would send 2,048 B per peer.
    let text = include_str!("../configs/workloads/inkling-mini.toml")
        .replace("sequence_length = 16", "sequence_length = 4")
        .replace("top_k = 8", "top_k = 1")
        .replace("hidden = 2304", "hidden = 600");
    let err = compile_text(&text)
        .map(drop)
        .expect_err("clamped peer payload splits a copy");
    assert!(
        err.to_string()
            .contains("UnsupportedFractionalUniformEpCopy"),
        "{err}"
    );
}

#[test]
fn layout_sparse_seeded_probabilities_reach_a_validated_public_image() {
    let text = include_str!("../configs/workloads/inkling-mini.toml")
        .replace("gpus = 4\n", "gpus = 16\n")
        .replace("sequence_length = 16", "sequence_length = 6")
        .replace("top_k = 8", "top_k = 1")
        .replace("global_batch = 2", "global_batch = 8")
        .replace("ep = 2, pp = 1, dp = 2", "ep = 8, pp = 1, dp = 8")
        .replace("[workload.template]", "[workload.template]\nexpert_routing = \"imbalanced\"\nimbalanced = {seed = 7, zipf = 1}");
    let image = compile_text(&text).expect("three BF16 copies can route sparsely to eight peers");
    assert_eq!(image.flows.len(), 41_288);
    assert_eq!(image.seeded_all_to_alls.len(), 576);
    let probabilities = image
        .seeded_all_to_alls
        .iter()
        .filter(|entry| entry.matrix.bytes_per_copy == 2);
    assert_eq!(probabilities.count(), 192);
}

#[test]
fn seeded_ep_small_backward_activations_follow_each_routed_pair() {
    let image = compile_text(include_str!(
        "fixtures/template/seeded-small-activation.toml"
    ))
    .unwrap();
    // Each of the two TP groups routes one 4 B activation per source. Backward
    // dispatch and combine use opposite directions of the same routing matrix.
    let mut totals = BTreeMap::new();
    for entry in image
        .seeded_all_to_alls
        .iter()
        .filter(|e| e.matrix.bytes_per_copy == 4)
    {
        let mut pairs = vec![0; 8 * 8];
        for stage in image
            .host_states
            .iter()
            .flat_map(|host| host.stages.iter().flatten())
        {
            if let StageRole::Collective(id) = stage.role {
                if id.collective_id == entry.collective_id {
                    let dest = (id.rank + id.step) % id.group_size;
                    let index = (id.rank * id.group_size + dest) as usize;
                    assert_eq!(pairs[index], 0);
                    pairs[index] = id.chunk_bytes;
                    let (sends, bytes) = totals.entry(entry.matrix.transpose).or_insert((0, 0));
                    *sends += 1;
                    *bytes += id.chunk_bytes;
                }
            }
        }
        assert_eq!(pairs, entry.matrix.bytes(8).unwrap());
    }
    assert_eq!(
        totals,
        BTreeMap::from([(false, (13, 52)), (true, (13, 52))])
    );
}

#[test]
fn seeded_ep_keeps_the_remote_group_when_its_peer_routes_entirely_locally() {
    let image = compile_text(include_str!("fixtures/template/seeded-local-group.toml")).unwrap();
    assert_eq!(image.seeded_all_to_alls.len(), 6);
    for entry in &image.seeded_all_to_alls {
        assert_eq!(entry.matrix.group, 1);
        if entry.matrix.bytes_per_copy == 2 {
            let bytes = entry.matrix.bytes(4).unwrap();
            assert_eq!(bytes.iter().filter(|&&b| b != 0).count(), 4);
            assert_eq!(bytes.iter().sum::<u64>(), 8);
        }
    }
}
