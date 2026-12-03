//! P16 H3 (aicb): an AICB scenario lowers from SimAI's three inputs (design note §5; ruling A3).
//!
//! `tests/fixtures/aicb/b4-simai.toml` names SimAI's b4 trace, its `SimAI.conf` and its 128g
//! topology file; the adapter checks their sha256, plans the trace (SimAI fidelity), derives the
//! fabric from `SimAI.conf` and lowers the workload IR: one fused compute segment per DP16 group
//! (the forward and backward TP collectives are delay-only), then the group's reduce-scatter ring
//! on 16 servers, every message on the network.

#[path = "support/aicb.rs"]
mod aicb;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use aicb::stage_kinds;
use days::scenario::compile_config;
use days_executor::{CollectiveAlgorithm, FlowGeneratorKind, SimulationImage, StageRole};

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/aicb")
        .join(name)
}

fn lower(path: &Path) -> Result<SimulationImage, String> {
    compile_config(path).map_err(|error| error.to_string())
}

/// `(collective stages by algorithm, compute stages)`.
fn stages(image: &SimulationImage) -> (Vec<(CollectiveAlgorithm, usize)>, usize) {
    let mut collectives = std::collections::BTreeMap::<u8, (CollectiveAlgorithm, usize)>::new();
    let mut computes = 0;
    for host in &image.host_states {
        for stage in host.stages.iter().flatten() {
            match stage.role {
                StageRole::Collective(identity) => {
                    collectives
                        .entry(identity.algorithm as u8)
                        .or_insert((identity.algorithm, 0))
                        .1 += 1;
                }
                StageRole::Compute(_) => computes += 1,
            }
        }
    }
    (collectives.into_values().collect(), computes)
}

#[test]
fn b4_lowers_from_its_three_simai_inputs() {
    let image = lower(&fixture("b4-simai.toml")).unwrap_or_else(|error| panic!("{error}"));
    let (collectives, computes) = stages(&image);
    // 8 DP16 rings x 16 ranks x 15 steps; one fused segment per rank.
    assert_eq!(collectives, [(CollectiveAlgorithm::ReduceScatter, 1_920)]);
    assert_eq!(computes, 128);
    // Every RS message is in the lossless class and stays on its rail's ASW (rail-aligned DP).
    for flow in image.flows.iter().filter(|flow| !flow.route.is_empty()) {
        assert_eq!(flow.priority, 3);
        assert_eq!(flow.route.len(), 2, "same-ASW route");
    }
}

#[test]
fn the_reduced_dense_trace_crosses_the_spine() {
    let image =
        lower(&fixture("reduced-dense-simai.toml")).unwrap_or_else(|error| panic!("{error}"));
    let (collectives, computes) = stages(&image);
    // 8 DP4 rings (stride 8, one rank per server, two segments) x 4 ranks x 3 steps.
    assert_eq!(collectives, [(CollectiveAlgorithm::ReduceScatter, 96)]);
    assert_eq!(computes, 32);
    let spine = image
        .flows
        .iter()
        .filter(|flow| flow.route.len() == 4)
        .count();
    assert!(spine > 0, "DP rings that cross segments cross a PSW");
}

fn variant(name: &str, edit: impl Fn(String) -> String) -> Result<SimulationImage, String> {
    let text = edit(std::fs::read_to_string(fixture(name)).unwrap());
    let directory = tempfile::TempDir::new().expect("temp dir");
    for file in [
        "b4-gpt13b-w128-tp8-pp2-gbs8.txt",
        "smoke-moe-w128-tp2-ep32.txt",
        "SimAI.conf",
    ] {
        std::fs::copy(fixture(file), directory.path().join(file)).unwrap();
    }
    let path = directory.path().join(name);
    std::fs::write(&path, text).unwrap();
    lower(&path)
}

#[test]
fn an_aicb_scenario_is_refused_when_it_is_not_what_it_names() {
    for (edit, expected) in [
        (
            Box::new(|text: String| format!("{text}\n[switch]\ncapacity = 100\n"))
                as Box<dyn Fn(String) -> String>,
            "takes its `[switch]`",
        ),
        (
            Box::new(|text: String| text.replace("8268ee83", "0268ee83")),
            "not the declared",
        ),
        (
            Box::new(|text: String| text.replace("fidelity = \"simai\"", "fidelity = \"exact\"")),
            "unknown fidelity",
        ),
        (
            Box::new(|text: String| text.replace("send_lat_us = 3\n", "")),
            "required together",
        ),
        (
            Box::new(|text: String| text.replace("psws = 64", "psws = 32")),
            "psws = 32, but SimAI's",
        ),
        (
            Box::new(|text: String| {
                text.replace("gpus = 128", "gpus = 256")
                    .replace("topology = \"Spectrum-X_128g_8gps_100Gbps_A100\"\n", "")
            }),
            "all_gpus = 128 is not the fabric's 256 GPUs",
        ),
        (
            Box::new(|text: String| {
                text.replace(
                    "expert_routing = \"uniform\"",
                    "expert_routing = \"imbalanced\"",
                )
            }),
            "needs [workload.aicb.imbalanced]",
        ),
        (
            Box::new(|text: String| text.replace("pxn_enable = false", "pxn_enable = true")),
            "AS_PXN_ENABLE",
        ),
    ] {
        let error = variant("b4-simai.toml", edit).expect_err(expected);
        assert!(error.contains(expected), "`{error}` lacks `{expected}`");
    }
}

#[test]
fn the_reduced_moe_trace_lowers_across_group_families() {
    // All-to-alls on EP, the data queue's DP_EP and DP rings after them (host-matched `after`,
    // ruling C1). Counts from aicb_plan.py: 1,568 network and 2,208 notify messages; 11 fused
    // segments per rank.
    use CollectiveAlgorithm::*;
    let image = lower(&fixture("reduced-moe-simai.toml")).unwrap_or_else(|error| panic!("{error}"));
    let (network, notify, computes) = stage_kinds(&image);
    let total: usize = network.iter().map(|(_, count)| count).sum();
    assert_eq!(total, 1_568, "{network:?}");
    assert_eq!(notify, 2_208);
    assert_eq!(computes, 11 * 32);
    assert!(network.iter().any(|(algorithm, _)| *algorithm == AllToAll));
}

#[test]
fn the_smoke_lowers_across_group_families() {
    use CollectiveAlgorithm::*;
    let image = lower(&fixture("smoke-simai.toml")).unwrap_or_else(|error| panic!("{error}"));
    let (network, notify, computes) = stage_kinds(&image);
    assert_eq!(
        network,
        [
            (AllGather, 128),
            (ReduceScatter, 8_192),
            (AllToAll, 344_064)
        ]
    );
    assert_eq!(notify, 61_056);
    assert_eq!(computes, 99 * 128);
}

#[test]
fn the_megatron_arm_carries_pipeline_transfers() {
    // b4 faithful: per-stage DP8 rings (16 groups x 8 ranks x 7 steps) and 64 PP pairs in each
    // direction; three fused segments per stage (to the send, the receive and the fork).
    use CollectiveAlgorithm::*;
    let image = lower(&fixture("b4-megatron.toml")).unwrap_or_else(|error| panic!("{error}"));
    let (network, notify, computes) = stage_kinds(&image);
    assert_eq!(network, [(ReduceScatter, 896), (SendRecv, 128)]);
    assert_eq!(notify, 0);
    assert_eq!(computes, 3 * 128);
}

#[test]
fn the_reduced_dense_megatron_arm_carries_pipeline_transfers() {
    // Per-stage DP2 rings across the stage's two servers (2 stages x 8 groups x 2 ranks x 1
    // step) and 16 PP pairs in each direction; three fused segments per stage.
    use CollectiveAlgorithm::*;
    let image =
        lower(&fixture("reduced-dense-megatron.toml")).unwrap_or_else(|error| panic!("{error}"));
    let (network, notify, computes) = stage_kinds(&image);
    assert_eq!(network, [(ReduceScatter, 32), (SendRecv, 32)]);
    assert_eq!(notify, 0);
    assert_eq!(computes, 3 * 32);
}

#[test]
fn the_imbalanced_arm_lowers_seeded_all_to_alls() {
    let image =
        lower(&fixture("reduced-moe-imbalanced.toml")).unwrap_or_else(|error| panic!("{error}"));
    assert!(
        !image.seeded_all_to_alls.is_empty(),
        "seeded matrices reach the image"
    );
    // Seeded pairs with zero copies have no stage, so the network share differs from uniform's.
    let (network, _, _) = stage_kinds(&image);
    let total: usize = network.iter().map(|(_, count)| count).sum();
    assert!(total > 0);
    every_rank_sends(&image, 8);
}

#[test]
fn the_imbalanced_smoke_lowers_seeded_all_to_alls() {
    // The PFC arm's shape at 128 GPUs: 24 matrices on 4 EP groups, each as a dispatch, a combine
    // and their backward all-to-alls.
    let image = lower(&fixture("smoke-imbalanced.toml")).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(image.seeded_all_to_alls.len(), 24 * 4 * 4);
    every_rank_sends(&image, 32);
}

/// Every rank of every seeded all-to-all sends to another rank. A rank that sent nothing would
/// have no stage of the all-to-all, which the compute after it cannot follow at that host (an
/// open H1 validator item, found by the sendrecv-cert lane).
fn every_rank_sends(image: &SimulationImage, ranks: usize) {
    for seeded in &image.seeded_all_to_alls {
        let bytes = seeded.matrix.bytes(ranks as u64).expect("the matrix");
        for source in 0..ranks {
            assert!(
                bytes[source * ranks..(source + 1) * ranks]
                    .iter()
                    .any(|&pair| pair > 0),
                "{seeded:?}: rank {source} sends nothing"
            );
        }
    }
}

#[test]
fn the_manifest_records_what_the_run_was_made_from() {
    let (image, manifest) = days::scenario::compile_config_with_manifest(
        fixture("b4-simai.toml"),
        days::topos::route::RouteWorkers::serial(),
    )
    .unwrap_or_else(|error| panic!("{error}"));
    let manifest = manifest.expect("an AICB scenario has a manifest");
    assert_eq!(image, lower(&fixture("b4-simai.toml")).unwrap());
    let line = manifest.to_string();
    for field in [
        "record=days_workload adapter=aicb",
        "trace_sha256=8268ee8380f9105452428a283713a1e3451fe054635da212aaf9131c09c8a68f",
        "records=93 tp=8 ep=1 pp=2 ga=1 all_gpus=128 fidelity=simai expert_routing=uniform",
        "simai_conf_sha256=1fe56bee9c2a0e0f27fdbe816c2c51c9254b5d5a6c5e05adaac347a758e77fcf",
        "simai_topology=Spectrum-X_128g_8gps_100Gbps_A100",
        "simai_topology_sha256=db2114fe21ffb5092432407eac13bf91ba7cefcc7cfcd7471fd483b0bf7e2705",
        "send_lat_us=3 nvls_enable=true pxn_enable=false",
        "mtu_bytes=9000 window_bytes=72500 queue_capacity_packets=3729",
        "queue_capacity_bytes=33554432",
        "ecn_ramp_by_rate=100000000000:400000/1600000/0.2,400000000000:800000/3200000/0.2",
        "pfc_asw_xoff=3515844 pfc_asw_xon=3512772 pfc_psw_xoff=4115208 pfc_psw_xon=4112136",
        "headroom_by_rate=100000000000:30574,400000000000:75000",
        "collectives=91 operations=9 fused_segments=1 fused_single_server_ops=90",
        "fp_clamps=4 elided=2 hang_window_recorded=0 data_queue=fifo data_queue_order=grad_norm",
        "ecmp_ordinals=exact",
        "as-send-lat",
    ] {
        assert!(line.contains(field), "the manifest lacks `{field}`: {line}");
    }
    // An ordinary scenario has no manifest.
    let (_, none) = days::scenario::compile_config_with_manifest(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("configs/p16/rail_mini_roce.toml"),
        days::topos::route::RouteWorkers::serial(),
    )
    .unwrap();
    assert!(none.is_none());
}

/// One routed activation per source in these seed-7 fixtures. Forward copies
/// are clamped to 4096 B. Backward copies retain their BF16 width.
fn check_activation_sends(
    aicb: &SimulationImage,
    native: &SimulationImage,
    backward_bytes: u64,
    gpus_per_server: u64,
) {
    let activation_sends = |image: &SimulationImage| {
        let matrices: BTreeMap<_, _> = image
            .seeded_all_to_alls
            .iter()
            .map(|entry| (entry.collective_id, entry.matrix))
            .collect();
        let mut sends = BTreeMap::new();
        for host in &image.host_states {
            for (generator, stage) in host.generators_with_stages() {
                let Some(StageRole::Collective(id)) = stage.map(|s| s.role) else {
                    continue;
                };
                let Some(matrix) = matrices.get(&id.collective_id) else {
                    continue;
                };
                if matrix.bytes_per_copy != backward_bytes && matrix.bytes_per_copy != 4096 {
                    continue;
                }
                let flow = &image.flows[generator.flow.0 as usize];
                assert_eq!(id.chunk_bytes, matrix.bytes_per_copy);
                let same_server =
                    flow.source.0 / gpus_per_server == flow.target.0 / gpus_per_server;
                assert_eq!(same_server, gpus_per_server == 16);
                if same_server {
                    let FlowGeneratorKind::Constant(timer) = generator.kind else {
                        panic!("server-local EP sends use NVLink notify timers");
                    };
                    assert!(flow.route.is_empty());
                    assert_eq!(timer.packet_size_bytes, id.chunk_bytes);
                    // Both 25 ns hops serialize at 300 B/ns. All nonempty
                    // sends in this matrix row share the source port.
                    let n = id.group_size as usize;
                    let start = id.rank as usize * n;
                    let bytes = matrix.bytes(u64::from(id.group_size)).unwrap();
                    let peers = bytes[start..start + n].iter().filter(|&&b| b > 0).count() as u64;
                    let delay =
                        50 + (peers * id.chunk_bytes).div_ceil(300) + id.chunk_bytes.div_ceil(300);
                    assert_eq!(timer.interval_ns + timer.first_departure_ns, delay);
                }
                sends
                    .entry((matrix.bytes_per_copy, matrix.transpose))
                    .or_insert_with(Vec::new)
                    .push((matrix.group, flow.source, flow.target, id.chunk_bytes));
            }
        }
        for pairs in sends.values_mut() {
            pairs.sort_unstable();
        }
        sends
    };
    let native = activation_sends(native);
    let aicb = activation_sends(aicb);
    for width in [backward_bytes, 4096] {
        for transpose in [false, true] {
            let key = (width, transpose);
            assert_eq!(native[&key].len(), 29);
            assert_eq!(aicb.get(&key).map(Vec::len), Some(29), "{key:?}");
            assert_eq!(aicb[&key], native[&key]);
        }
    }
}

#[test]
fn sparse_seeded_aicb_and_native_send_the_same_activations() {
    let aicb = compile_config(fixture("sparse-moe-imbalanced.toml")).unwrap();
    let native = compile_config(fixture("../template/seeded-small-activation-w32.toml")).unwrap();
    check_activation_sends(&aicb, &native, 4, 2);
}

fn check_local_seeded_ep(
    hidden: u64,
    trace: &str,
    digest: &str,
    gather_bytes: u64,
    scatter_bytes: u64,
) {
    let dir = tempfile::tempdir().unwrap();
    let base = std::fs::read_to_string(fixture("sparse-moe-imbalanced.toml")).unwrap();
    let config = base
        .replace("gpus_per_server = 2", "gpus_per_server = 16")
        .replace("sparse-moe-w32-tp2-ep8.txt", trace)
        .replace(
            "b52a2a540c6de28939eaa1ae9967799bd7875ee67d4e76f235eb820bece808c3",
            digest,
        );
    for name in [trace, "SimAI.conf"] {
        std::fs::copy(fixture(name), dir.path().join(name)).unwrap();
    }
    let path = dir.path().join("aicb.toml");
    std::fs::write(&path, config).unwrap();
    let cli = assert_cmd::cargo::cargo_bin_cmd!("days")
        .arg(&path)
        .args(["--engine", "scalar"])
        .output()
        .unwrap();
    assert!(
        cli.status.success(),
        "{}",
        String::from_utf8_lossy(&cli.stderr)
    );
    let stdout = String::from_utf8(cli.stdout).unwrap();
    let scalar = stdout
        .lines()
        .find(|l| l.starts_with("record=days_scalar "))
        .unwrap();
    let expected_bytes = format!("received_bytes={}", gather_bytes + scatter_bytes);
    for field in [
        "pending_events=0",
        "received_packets=544",
        &expected_bytes,
        "dropped_packets=0",
    ] {
        assert!(scalar.split_whitespace().any(|f| f == field), "{scalar}");
    }

    let text =
        std::fs::read_to_string(fixture("../template/seeded-small-activation-w32.toml")).unwrap();
    let native_path = dir.path().join("native.toml");
    std::fs::write(
        &native_path,
        text.replace("gpus_per_server = 2", "gpus_per_server = 16")
            .replace("hidden = 2", &format!("hidden = {hidden}")),
    )
    .unwrap();
    let native = compile_config(native_path).unwrap();
    let aicb = compile_config(path).unwrap();
    check_activation_sends(&aicb, &native, 2 * hidden, 16);

    let mut network = BTreeMap::new();
    for host in &aicb.host_states {
        for (generator, stage) in host.generators_with_stages() {
            let Some(StageRole::Collective(id)) = stage.map(|s| s.role) else {
                continue;
            };
            let flow = &aicb.flows[generator.flow.0 as usize];
            if flow.source.0 / 16 != flow.target.0 / 16 {
                let (count, bytes) = network.entry(id.algorithm).or_insert((0, 0));
                *count += 1;
                *bytes += id.chunk_bytes;
            }
        }
    }
    assert_eq!(
        network,
        BTreeMap::from([
            (CollectiveAlgorithm::AllGather, (32, gather_bytes)),
            (CollectiveAlgorithm::ReduceScatter, (512, scatter_bytes)),
        ])
    );
}

#[test]
fn local_seeded_ep_below_the_uniform_floor() {
    check_local_seeded_ep(
        2,
        "sparse-moe-w32-tp2-ep8.txt",
        "b52a2a540c6de28939eaa1ae9967799bd7875ee67d4e76f235eb820bece808c3",
        8192,
        97024,
    );
}

#[test]
fn local_seeded_ep_at_the_uniform_floor() {
    check_local_seeded_ep(
        4,
        "sparse-moe-hidden4-w32-tp2-ep8.txt",
        "ebc8093e70ced67b70c9eba596d09eddd530f531857bac3bc1ef095d1ced44ac",
        32768,
        234976,
    );
}
