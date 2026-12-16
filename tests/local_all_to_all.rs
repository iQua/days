//! In a uniform all-to-all on one server, each of `n` ranks shares its NVLink port
//! across `n - 1` simultaneous sends. AICB, Chakra and workload templates must give
//! the fused exchange the same delay as explicit notifications to each peer.

#[path = "support/aicb.rs"]
mod aicb_support;
#[path = "support/workload_template.rs"]
mod fixture;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use days::scenario::workload::{OperationKind, Transport};
use days::scenario::{compile_config, compile_config_with_workload};
use days::topos::config::{NvlinkDelayModel, SpectrumXConfig};
use days::topos::rail::{RailTopology, ServerLocality};
use days::topos::route::RouteWorkers;
use days::workload::aicb::{
    self, Algorithm, Column, ExpertRouting, Fidelity, GroupKind, ImbalanceParams, PlanOptions,
    PropagationBounds, SegmentEnd,
};
use days::workload::chakra::{
    self, Attribute, AttributeValue, Metadata, Node, Trace as ChakraTrace,
};
use days_executor::{
    CollectiveAlgorithm, FlowGeneratorKind, ObservationMode, SimulationImage, StageRole,
    run_scalar_with_observations,
};

const MTU: u64 = 9_000;
const REDUCED_TRACE: &str = include_str!("fixtures/aicb/reduced-moe-w32-tp2-ep8.txt");
const SIMAI_CONF: &str = include_str!("fixtures/aicb/SimAI.conf");
const REDUCED_TOML: &str = include_str!("fixtures/aicb/reduced-moe-simai.toml");
const EP4_TRACE_SHA256: &str = "5d3413a7eae5cc5c32027330d1780f1f42f0898f7ed4e6e4944bfe6adc154188";
const EP2_TRACE_SHA256: &str = "68467594d66635633b74d051a871232b20c9ad2a649734320ea032382faefa1a";

const RAIL_FABRIC_32: &str = r#"
seed = 7
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 32
gpus_per_server = 8
nics_per_asw = 2
psws = 4
gpu_type = "A100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 400
discipline = "FIFO"
drop = "TailDrop"
"#;

fn locality_32() -> ServerLocality {
    let rail = RailTopology::new(&SpectrumXConfig {
        gpus: 32,
        gpus_per_server: 8,
        nics_per_asw: 2,
        psws: 4,
        gpu_type: "A100".to_owned(),
        nic_rate_bps: 100_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
        nvlink_delay_model: NvlinkDelayModel::Port,
    })
    .expect("32-GPU rail fabric");
    ServerLocality::new(rail.profile())
}

fn compile_text(name: &str, text: &str) -> SimulationImage {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join(name);
    fs::write(&path, text).expect("write scenario");
    compile_config(&path).unwrap_or_else(|err| panic!("{name}: {err}"))
}

fn explicit_all_to_all_scenario(ranks: &[u64], total_bytes: u64) -> String {
    let list = ranks
        .iter()
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let count = ranks.len();
    format!(
        "{RAIL_FABRIC_32}
[[collective]]
name = \"ep\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = {count}
sources = [{list}]

[collective.traffic]
initial_delay = 0.0
size = {total_bytes}
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = {MTU}, high = {MTU} }}

[collective.traffic.dcqcn]
max_rate_gbps = 100.0
pacing_interval_ns = 80

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = \"after_ep\"
hosts = [{list}]
duration_ns = 1000
after = \"ep\"
"
    )
}

/// Extract the uniform per-pair NVLink notify delay directly from the compiled
/// explicit AllToAll image on the same rail fabric.
fn explicit_notify_delay_ns(ranks: &[u64], total_bytes: u64) -> (SimulationImage, u64) {
    let image = compile_text(
        "explicit-a2a.toml",
        &explicit_all_to_all_scenario(ranks, total_bytes),
    );
    let n = ranks.len();
    let expected_chunk = total_bytes / n as u64;
    let notifies: Vec<_> = image
        .host_states
        .iter()
        .flat_map(|state| state.generators_with_stages())
        .filter_map(|(generator, stage)| match (generator.kind, stage?.role) {
            (FlowGeneratorKind::Constant(timer), StageRole::Collective(id)) => Some((
                id.algorithm,
                id.chunk_bytes,
                timer.interval_ns + timer.first_departure_ns,
            )),
            _ => None,
        })
        .collect();
    assert_eq!(
        notifies.len(),
        n * (n - 1),
        "n*(n-1) intra-server notify pairs"
    );
    let delay = notifies[0].2;
    for (algorithm, chunk_bytes, d) in notifies {
        assert_eq!(algorithm, CollectiveAlgorithm::AllToAll);
        assert_eq!(chunk_bytes, expected_chunk);
        assert_eq!(d, delay);
    }
    (image, delay)
}

fn first_compute_durations(image: &SimulationImage) -> Vec<u64> {
    image
        .host_states
        .iter()
        .map(|host| {
            let roots: Vec<_> = host
                .stages
                .iter()
                .flatten()
                .filter(|stage| {
                    stage.dependencies.local.count() == 0 && stage.dependencies.inbound.count() == 0
                })
                .filter_map(|stage| match stage.role {
                    StageRole::Compute(c) => Some(c.duration_ns),
                    StageRole::Collective(_) => None,
                })
                .collect();
            assert_eq!(roots.len(), 1, "one initial fused compute stage per rank");
            roots[0]
        })
        .collect()
}

fn stage_aicb_ep(ep: u32, sha256: &str) -> (tempfile::TempDir, std::path::PathBuf, String) {
    let dir = tempfile::tempdir().expect("temp dir");
    let trace_name = format!("ep{ep}.txt");
    let trace_text = REDUCED_TRACE.replacen("ep: 8", &format!("ep: {ep}"), 1);
    assert_ne!(trace_text, REDUCED_TRACE);
    fs::write(dir.path().join(&trace_name), trace_text).expect("write trace");
    fs::write(dir.path().join("SimAI.conf"), SIMAI_CONF).expect("write SimAI.conf");
    let toml_text = REDUCED_TOML
        .replace("reduced-moe-w32-tp2-ep8.txt", &trace_name)
        .replace(
            "af3236ebcfffa1003747385a40aef9c7df03fae94f9d29fb2ab8aefd4498047b",
            sha256,
        )
        .replace("fidelity = \"simai\"", "fidelity = \"megatron\"");
    let path = dir.path().join(format!("ep{ep}.toml"));
    fs::write(&path, &toml_text).expect("write scenario");
    (dir, path, toml_text)
}

/// Independently sum the first AICB fused segment (up to the first cross-server
/// WG fork) using explicit ring delays and the provided local all-to-all delay.
fn expected_aicb_first_segment_ns(
    trace: &aicb::Trace,
    locality: &ServerLocality,
    ep_all_to_all_ns: u64,
) -> (u64, usize) {
    let ring = |steps, bytes, n, c| {
        locality
            .single_server_collective_delay_ns(steps, bytes / n / c, c, MTU)
            .expect("local ring delay")
    };
    let mut total = 0_u64;
    let mut ep_count = 0_usize;
    let charge = |total: &mut u64, ep_count: &mut usize, record: &aicb::Record, col: Column| {
        let entry = record.column(col);
        *total += entry.compute_ns;
        if let Some(comm) = entry.comm {
            let bytes = if col == Column::Forward && entry.size_bytes > 0 {
                entry.size_bytes.max(4_096)
            } else {
                entry.size_bytes
            };
            match (comm.group, comm.algorithm) {
                (GroupKind::Tp, Algorithm::AllGather | Algorithm::ReduceScatter) => {
                    *total += ring(1, bytes, 2, 2);
                }
                (GroupKind::Tp, Algorithm::AllReduce) => {
                    *total += ring(2, bytes, 2, 2);
                }
                (GroupKind::Ep, Algorithm::AllToAll) => {
                    *total += ep_all_to_all_ns;
                    *ep_count += 1;
                }
                other => panic!("unexpected local collective in reduced EP fixture: {other:?}"),
            }
            *total += record.process_time_ns;
        }
        *total += 1;
    };
    for record in &trace.records {
        charge(&mut total, &mut ep_count, record, Column::Forward);
    }
    for record in trace.records.iter().rev() {
        charge(&mut total, &mut ep_count, record, Column::InputGradient);
        let wg = record.column(Column::WeightGradient);
        total += wg.compute_ns;
        if wg.comm.is_some() {
            // The first WG collective in reverse order (`moe_grad_norm2` on DP_EP)
            // crosses servers and ends the first fused segment.
            break;
        }
        total += 1;
    }
    (total, ep_count)
}

/// Independently sum the first template fused segment (forward + backward before
/// `dense_grad_rs`) using explicit ring delays and the explicit-notify delays for
/// uniform local EP exchanges.
fn expected_template_first_segment_ns(
    ep: u64,
    locality: &ServerLocality,
    dispatch_ns: u64,
    prob_ep_ns: u64,
) -> u64 {
    let ring = |steps, bytes, n, c| {
        locality
            .single_server_collective_delay_ns(steps, bytes / n / c, c, MTU)
            .expect("local ring delay")
    };
    let tp2_act = ring(1, 32_768, 2, 2);
    let tp2_exp = ring(1, 65_536, 2, 2);
    let tp2_prob = ring(1, 512, 2, 2);
    let tp2_embed = ring(2, 262_144, 2, 2);
    let tp2_ce = ring(2, 512, 2, 2);
    let joint = 2 * ep;
    let joint_count = ring(joint - 1, 8 * 16 * joint, joint, joint);

    let mut total = 0_u64;
    // Forward: embedding, 2 MoE layers, final_column, embedding_norm, 3 CE.
    total += 2; // embedding: compute 1 + issue 1
    for _ in 0..2 {
        total += 1 + tp2_act + 100 + 1; // attention_column
        total += 1 + tp2_act + 100 + 1; // attention_row
        total += 1 + joint_count + 100 + 1; // token_counts
        total += 1 + dispatch_ns + 100 + 1; // dispatch
        total += prob_ep_ns + 100 + 1; // router_probs_ep
        total += 1 + tp2_exp + 100 + 1; // expert_column
        total += tp2_prob + 100 + 1; // router_probs_tp
        total += 1 + tp2_exp + 100 + 1; // expert_row
        total += 1 + dispatch_ns + 100 + 1; // combine
    }
    total += 1 + tp2_act + 100 + 1; // final_column
    total += 1 + tp2_embed + 100 + 1; // embedding_norm
    total += 3 * (tp2_ce + 100 + 1); // 3 cross_entropy

    // Backward: reverse of loss, 2 MoE layers, embedding (each non-prob record adds wg + issue).
    total += 3 * 2; // 3 CE: compute 0 + issue 1 + wg 0 + issue 1
    total += 4; // embedding_norm: 1 + 1 + 1 + 1
    total += 4; // final_column: 1 + 1 + 1 + 1
    for _ in 0..2 {
        total += 1 + dispatch_ns + 100 + 1 + 1 + 1; // combine
        total += 1 + tp2_exp + 100 + 1 + 1 + 1; // expert_row
        total += tp2_prob + 100 + 1; // router_probs_tp (no wg tick)
        total += 1 + tp2_exp + 100 + 1 + 1 + 1; // expert_column
        total += prob_ep_ns + 100 + 1; // router_probs_ep (no wg tick)
        total += 1 + dispatch_ns + 100 + 1 + 1 + 1; // dispatch
        total += 4; // token_counts
        total += 4; // attention_row
        total += 4; // attention_column
    }
    total += 4; // embedding
    total
}

fn synthetic_aicb_first_segment(header: &str, records: &[&str]) -> (aicb::Plan, u64) {
    let mut text = format!("{header}\n{}\n", records.len());
    for row in records {
        text.push_str(row);
        text.push('\n');
    }
    let trace = aicb::parse_trace(&text).expect("parse synthetic trace");
    let groups = aicb::form_groups(&trace.header, Fidelity::Megatron, 8).expect("groups");
    let options = PlanOptions {
        fidelity: Fidelity::Megatron,
        expert_routing: ExpertRouting::Uniform,
        mtu_bytes: MTU,
        gpu_type: "A100".to_owned(),
        simai_env: None,
    };
    let bounds = PropagationBounds {
        link_delay_ns: 500,
        nic_rate_bps: 100_000_000_000,
        nvlink_delay_ns: 25,
    };
    let plan = aicb::plan_schedule(&trace, &groups, &options, &bounds).expect("plan");
    let locality = locality_32();
    let transport = Transport {
        flow_type: "RoCE".into(),
        priority: 3,
        traffic: String::new(),
    };
    let workload = aicb::lower_plan(
        &plan,
        &groups,
        ExpertRouting::Uniform,
        &locality,
        MTU,
        transport,
    )
    .expect("lower");
    let OperationKind::Compute { duration_ns } = workload.operations[0].kind else {
        panic!("expected initial fused compute segment");
    };
    (plan, duration_ns)
}

#[test]
fn ep4_explicit_notify_and_fused_delay_release_successors_identically() {
    let ranks = [0, 2, 4, 6];
    let (notify_image, delay_ns) = explicit_notify_delay_ns(&ranks, 32_768);
    assert_eq!(delay_ns, 160, "50 + ceil(24576/300) + ceil(8192/300) = 160");

    let fused_scenario = format!(
        "{RAIL_FABRIC_32}
[[compute]]
name = \"ep\"
hosts = [0, 2, 4, 6]
duration_ns = {delay_ns}

[[compute]]
name = \"after_ep\"
hosts = [0, 2, 4, 6]
duration_ns = 1000
after = \"ep\"
"
    );
    let fused_image = compile_text("ep4-fused-witness.toml", &fused_scenario);
    for (label, image) in [
        ("explicit-notifies", &notify_image),
        ("fused", &fused_image),
    ] {
        for horizon in [delay_ns, delay_ns + 1] {
            let result =
                run_scalar_with_observations(image, Some(horizon), ObservationMode::Full).unwrap();
            let active_successors = result
                .host_states
                .iter()
                .flat_map(|host| host.stages.iter().flatten())
                .filter(|stage| {
                    matches!(stage.role, StageRole::Compute(c) if c.duration_ns == 1_000)
                        && stage.activated
                })
                .count();
            assert_eq!(
                active_successors,
                if horizon == delay_ns { 0 } else { 4 },
                "{label} at exclusive horizon {horizon}"
            );
            if horizon == delay_ns + 1 {
                let pending: Vec<_> = result
                    .pending_events
                    .iter()
                    .map(|e| e.key.time_ns)
                    .collect();
                assert_eq!(pending, [1_160; 4], "{label}");
            }
        }
    }
}

#[test]
fn ep4_template_fuses_uniform_local_all_to_all_at_notify_delay() {
    let (_, dispatch_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 32_768);
    let (_, prob_ep_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 256);
    assert_eq!(dispatch_ns, 160);
    assert_eq!(prob_ep_ns, 52);

    let expected = expected_template_first_segment_ns(4, &locality_32(), dispatch_ns, prob_ep_ns);
    let template = fixture::moe_template("reduced").replace("ep = 8", "ep = 4");
    let scenario = fixture::scenario("reduced-moe-simai.toml", &template);
    let image = compile_text("template-ep4.toml", &scenario);
    let durations = first_compute_durations(&image);
    assert_eq!(durations.len(), 32);
    assert_eq!(
        durations,
        vec![expected; 32],
        "each 8,192 B EP4 dispatch/combine must contribute 160 ns (delta {} ns vs expected)",
        expected as i64 - durations[0] as i64
    );
}

#[cfg(feature = "test")]
#[test]
fn ep4_template_inspection_preserves_channel_metadata_and_message_bytes() {
    let (_, dispatch_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 32_768);
    let (_, prob_ep_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 256);
    let expected = expected_template_first_segment_ns(4, &locality_32(), dispatch_ns, prob_ep_ns);

    let template = fixture::moe_template("reduced").replace("ep = 8", "ep = 4");
    let scenario = fixture::scenario("reduced-moe-simai.toml", &template);
    let prepared = fixture::inspect(&scenario);
    let OperationKind::Compute { duration_ns } = prepared.workload.operations[0].kind else {
        panic!("expected initial fused compute segment");
    };
    assert_eq!(duration_ns, expected);

    let ep_rows: Vec<_> = prepared
        .rows
        .iter()
        .filter(|row| {
            row.group == [0, 2, 4, 6] && matches!(row.label.as_str(), "dispatch" | "combine")
        })
        .collect();
    assert_eq!(ep_rows.len(), 8, "2 layers x (dispatch + combine) x 2 dirs");
    for row in ep_rows {
        assert_eq!(row.algorithm, days::scenario::workload::Algorithm::AllToAll);
        assert_eq!(row.channels, 1, "bulk_shape metadata keeps one channel");
        assert_eq!(row.effective_bytes, 32_768);
        assert_eq!(row.message_bytes, 8_192);
    }
}

fn total_compute_durations(image: &SimulationImage) -> Vec<u64> {
    image
        .host_states
        .iter()
        .map(|host| {
            host.stages
                .iter()
                .flatten()
                .filter_map(|stage| match stage.role {
                    StageRole::Compute(c) => Some(c.duration_ns),
                    StageRole::Collective(_) => None,
                })
                .sum()
        })
        .collect()
}

fn with_overlap_schedule(template: &str) -> String {
    template.replacen(
        "[workload.template]\n",
        "[workload.template]\nschedule = \"overlap\"\n",
        1,
    )
}

#[test]
fn ep4_template_overlap_fuses_uniform_local_all_to_all_at_notify_delay() {
    let (_, dispatch_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 32_768);
    let (_, prob_ep_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 256);
    assert_eq!(dispatch_ns, 160);
    assert_eq!(prob_ep_ns, 52);

    // GA1: early `expert_grad_rs` splits off the trailing 4 ns embedding backward from the
    // initial fused compute segment, so all 8 local EP4 exchanges sit in segment 0 (`expected - 4`).
    let expected_serial =
        expected_template_first_segment_ns(4, &locality_32(), dispatch_ns, prob_ep_ns);
    let expected_overlap_ga1 = expected_serial - 4;
    let serial_tpl = fixture::moe_template("reduced").replace("ep = 8", "ep = 4");
    let overlap_tpl = with_overlap_schedule(&serial_tpl);
    let serial_img = compile_text(
        "template-ep4-serial-ga1.toml",
        &fixture::scenario("reduced-moe-simai.toml", &serial_tpl),
    );
    let overlap_img = compile_text(
        "template-ep4-overlap-ga1.toml",
        &fixture::scenario("reduced-moe-simai.toml", &overlap_tpl),
    );
    let durations = first_compute_durations(&overlap_img);
    assert_eq!(durations.len(), 32);
    assert_eq!(
        durations,
        vec![expected_overlap_ga1; 32],
        "overlap GA1: each 8,192 B EP4 dispatch/combine must contribute 160 ns, not 106 ns (delta {} ns vs expected)",
        expected_overlap_ga1 as i64 - durations[0] as i64
    );
    assert_eq!(
        total_compute_durations(&overlap_img),
        total_compute_durations(&serial_img),
        "overlap GA1 must conserve total per-host fused compute duration against serial"
    );

    // GA2: both microbatches' local EP4 exchanges (16 total) fuse before early `expert_grad_rs`.
    let expected_overlap_ga2 = 2 * expected_serial - 4;
    let serial_ga2_tpl = serial_tpl.replace("global_batch = 16", "global_batch = 32");
    let overlap_ga2_tpl = with_overlap_schedule(&serial_ga2_tpl);
    let serial_ga2_img = compile_text(
        "template-ep4-serial-ga2.toml",
        &fixture::scenario("reduced-moe-simai.toml", &serial_ga2_tpl),
    );
    let overlap_ga2_img = compile_text(
        "template-ep4-overlap-ga2.toml",
        &fixture::scenario("reduced-moe-simai.toml", &overlap_ga2_tpl),
    );
    let durations_ga2 = first_compute_durations(&overlap_ga2_img);
    assert_eq!(
        durations_ga2,
        vec![expected_overlap_ga2; 32],
        "overlap GA2: each 8,192 B EP4 dispatch/combine must contribute 160 ns (delta {} ns vs expected)",
        expected_overlap_ga2 as i64 - durations_ga2[0] as i64
    );
    assert_eq!(
        total_compute_durations(&overlap_ga2_img),
        total_compute_durations(&serial_ga2_img),
        "overlap GA2 must conserve total per-host fused compute duration against serial"
    );

    // Controls under `schedule = "overlap"`: EP2 keeps concurrency n - 1 = 1, and local TP4 rings
    // keep channel concurrency 4.
    let (_, ep2_32k_ns) = explicit_notify_delay_ns(&[0, 2], 32_768);
    let (_, ep2_prob_ns) = explicit_notify_delay_ns(&[0, 2], 256);
    let expected_ep2_overlap =
        expected_template_first_segment_ns(2, &locality_32(), ep2_32k_ns, ep2_prob_ns) - 4;
    let ep2_overlap_tpl =
        with_overlap_schedule(&fixture::moe_template("reduced").replace("ep = 8", "ep = 2"));
    let ep2_overlap_img = compile_text(
        "template-ep2-overlap.toml",
        &fixture::scenario("reduced-moe-simai.toml", &ep2_overlap_tpl),
    );
    assert_eq!(
        first_compute_durations(&ep2_overlap_img),
        vec![expected_ep2_overlap; 32],
        "overlap EP2 control keeps single-peer concurrency 1"
    );

    let locality = locality_32();
    let step_c4 = locality.nvlink_message_delay_ns(2_048, 4, MTU).unwrap();
    let act_tp4 = 3 * step_c4;
    let embed_tp4 = locality
        .single_server_collective_delay_ns(6, 262_144 / 4 / 4, 4, MTU)
        .unwrap();
    let ce_tp4 = locality
        .single_server_collective_delay_ns(6, 512 / 4 / 4, 4, MTU)
        .unwrap();
    let expected_tp4 = 2
        + 4 * (1 + act_tp4 + 100 + 1)
        + (1 + act_tp4 + 100 + 1)
        + (1 + embed_tp4 + 100 + 1)
        + 3 * (ce_tp4 + 100 + 1)
        + 3 * 2
        + 4
        + 4
        + 4 * 4
        + 4;
    let tp4_overlap_tpl = with_overlap_schedule(
        &fixture::dense_template("reduced")
            .replace("count = 2", "count = 1")
            .replace(
                "tp = 8, ep = 1, pp = 1, dp = 4",
                "tp = 4, ep = 1, pp = 1, dp = 8",
            )
            .replace("global_batch = 4", "global_batch = 8")
            .replace("hidden = 256", "hidden = 128"),
    );
    let tp4_overlap_img = compile_text(
        "template-tp4-overlap-ring.toml",
        &fixture::scenario("reduced-dense-megatron.toml", &tp4_overlap_tpl),
    );
    assert_eq!(
        first_compute_durations(&tp4_overlap_img),
        vec![expected_tp4; 32],
        "overlap local TP4 ring control keeps port concurrency 4"
    );
}

#[cfg(feature = "test")]
#[test]
fn ep4_template_overlap_inspection_preserves_channel_metadata_and_message_bytes() {
    let (_, dispatch_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 32_768);
    let (_, prob_ep_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 256);
    let expected_overlap =
        expected_template_first_segment_ns(4, &locality_32(), dispatch_ns, prob_ep_ns) - 4;

    let template =
        with_overlap_schedule(&fixture::moe_template("reduced").replace("ep = 8", "ep = 4"));
    let scenario = fixture::scenario("reduced-moe-simai.toml", &template);
    let prepared = fixture::inspect(&scenario);
    let OperationKind::Compute { duration_ns } = prepared.workload.operations[0].kind else {
        panic!("expected initial fused compute segment");
    };
    assert_eq!(
        duration_ns,
        expected_overlap,
        "overlap inspection segment under-timed by {} ns",
        expected_overlap as i64 - duration_ns as i64
    );

    let ep_rows: Vec<_> = prepared
        .rows
        .iter()
        .filter(|row| {
            row.group == [0, 2, 4, 6] && matches!(row.label.as_str(), "dispatch" | "combine")
        })
        .collect();
    assert_eq!(ep_rows.len(), 8, "2 layers x (dispatch + combine) x 2 dirs");
    for row in ep_rows {
        assert_eq!(row.algorithm, days::scenario::workload::Algorithm::AllToAll);
        assert_eq!(row.channels, 1, "bulk_shape metadata keeps one channel");
        assert_eq!(row.effective_bytes, 32_768);
        assert_eq!(row.message_bytes, 8_192);
        assert_eq!(row.stream, 0, "local fused EP4 rows stay on stream 0");
    }
}

#[test]
fn ep4_aicb_fuses_uniform_local_all_to_all_at_notify_delay() {
    let (_, dispatch_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 32_768);
    assert_eq!(dispatch_ns, 160);

    // 1. Full reduced MoE trace with EP4 (all EP groups local on 8-GPU servers),
    //    ending its first fused segment at the cross-server `moe_grad_norm2` WG fork.
    let (_dir, path, toml_text) = stage_aicb_ep(4, EP4_TRACE_SHA256);
    let prepared = aicb::prepare(&path, &toml_text).expect("prepare EP4 AICB");
    let trace_text = REDUCED_TRACE.replacen("ep: 8", "ep: 4", 1);
    let trace = aicb::parse_trace(&trace_text).expect("parse EP4 trace");
    let groups = aicb::form_groups(&trace.header, Fidelity::Megatron, 8).expect("groups");
    let plan = aicb::plan_schedule(
        &trace,
        &groups,
        &PlanOptions {
            fidelity: Fidelity::Megatron,
            expert_routing: ExpertRouting::Uniform,
            mtu_bytes: MTU,
            gpu_type: "A100".to_owned(),
            simai_env: None,
        },
        &PropagationBounds {
            link_delay_ns: 500,
            nic_rate_bps: 100_000_000_000,
            nvlink_delay_ns: 25,
        },
    )
    .expect("plan EP4");
    let a2a_ops: Vec<_> = plan
        .ops
        .iter()
        .filter(|op| op.algorithm == Algorithm::AllToAll)
        .collect();
    assert_eq!(a2a_ops.len(), 8);
    for op in a2a_ops {
        assert_eq!((op.group_size, op.servers), (4, 1));
        assert_eq!((op.steps, op.channels, op.message_bytes), (1, 1, 8_192));
    }
    assert!(
        matches!(plan.stages[0].segments[0].end, SegmentEnd::Fork(_)),
        "local EP4 segment must end at an observable cross-server boundary"
    );

    let (expected, ep_count) = expected_aicb_first_segment_ns(&trace, &locality_32(), dispatch_ns);
    assert_eq!(ep_count, 8);
    let OperationKind::Compute { duration_ns } = prepared.workload.operations[0].kind else {
        panic!("expected initial fused compute segment");
    };
    assert_eq!(
        duration_ns,
        expected,
        "AICB EP4 fused segment under-timed by {} ns across 8 exchanges",
        expected as i64 - duration_ns as i64
    );
    let image = compile_config(&path).expect("compile EP4 AICB");
    assert_eq!(first_compute_durations(&image), vec![expected; 32]);
}

#[test]
fn ep4_aicb_isolated_exchange_contributes_notify_delay() {
    let (_, dispatch_ns) = explicit_notify_delay_ns(&[0, 2, 4, 6], 32_768);
    assert_eq!(dispatch_ns, 160);

    // Isolated single 8,192 B EP4 exchange before a cross-server DP WG fork.
    let header = "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 4 pp: 1 \
                  vpp: 1 ga: 1 all_gpus: 32 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0";
    let dp_fork = "dp_fork\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tREDUCESCATTER\t262144\t100";
    let without = "ep_row\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tNONE\t0\t100";
    let with_ep = "ep_row\t-1\t1\tALLTOALL_EP\t32768\t1\tNONE\t0\t1\tNONE\t0\t100";
    let (_, base_ns) = synthetic_aicb_first_segment(header, &[dp_fork, without]);
    let (iso_plan, ep_ns) = synthetic_aicb_first_segment(header, &[dp_fork, with_ep]);
    assert!(matches!(
        iso_plan.stages[0].segments[0].end,
        SegmentEnd::Fork(_)
    ));
    let ep_op = iso_plan
        .ops
        .iter()
        .find(|op| op.algorithm == Algorithm::AllToAll)
        .expect("isolated EP4 op");
    assert_eq!(
        (
            ep_op.group_size,
            ep_op.servers,
            ep_op.channels,
            ep_op.steps,
            ep_op.message_bytes
        ),
        (4, 1, 1, 1, 8_192)
    );
    assert_eq!(
        ep_ns - base_ns - 100,
        dispatch_ns,
        "one isolated 8,192 B EP4 exchange must add 160 ns plus 100 ns process_time"
    );
}

#[test]
fn ep2_control_keeps_single_peer_delay_across_all_three_adapters() {
    // 32,768 B over EP2 = 16,384 B/peer, concurrency n - 1 = 1 -> 135 ns.
    let (_, ep2_32k_ns) = explicit_notify_delay_ns(&[0, 2], 32_768);
    let (_, ep2_prob_ns) = explicit_notify_delay_ns(&[0, 2], 256);
    assert_eq!(ep2_32k_ns, 135);
    assert_eq!(ep2_prob_ns, 52);

    // Template EP2.
    let expected_tpl =
        expected_template_first_segment_ns(2, &locality_32(), ep2_32k_ns, ep2_prob_ns);
    let template = fixture::moe_template("reduced").replace("ep = 8", "ep = 2");
    let image = compile_text(
        "template-ep2.toml",
        &fixture::scenario("reduced-moe-simai.toml", &template),
    );
    assert_eq!(first_compute_durations(&image), vec![expected_tpl; 32]);

    // AICB EP2 (full reduced trace + isolated 16,384 B -> 8,192 B/peer = 106 ns).
    let (_dir, path, toml_text) = stage_aicb_ep(2, EP2_TRACE_SHA256);
    let prepared = aicb::prepare(&path, &toml_text).expect("prepare EP2 AICB");
    let trace = aicb::parse_trace(&REDUCED_TRACE.replacen("ep: 8", "ep: 2", 1)).unwrap();
    let (expected_aicb, ep_count) =
        expected_aicb_first_segment_ns(&trace, &locality_32(), ep2_32k_ns);
    assert_eq!(ep_count, 8);
    assert_eq!(
        prepared.workload.operations[0].kind,
        OperationKind::Compute {
            duration_ns: expected_aicb,
        }
    );

    let (_, ep2_16k_ns) = explicit_notify_delay_ns(&[0, 2], 16_384);
    assert_eq!(ep2_16k_ns, 106);
    let header = "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 2 pp: 1 \
                  vpp: 1 ga: 1 all_gpus: 32 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0";
    let dp_fork = "dp_fork\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tREDUCESCATTER\t262144\t100";
    let without = "ep_row\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tNONE\t0\t100";
    let with_ep = "ep_row\t-1\t1\tALLTOALL_EP\t16384\t1\tNONE\t0\t1\tNONE\t0\t100";
    let (_, base_ns) = synthetic_aicb_first_segment(header, &[dp_fork, without]);
    let (_, ep_ns) = synthetic_aicb_first_segment(header, &[dp_fork, with_ep]);
    assert_eq!(ep_ns - base_ns - 100, ep2_16k_ns);

    // Chakra EP2: compute(1 us) -> AllToAll(16,384 B) -> compute(2 us).
    let chakra_ep2 = chakra_local_chain(2, 6, 16_384);
    assert_eq!(
        chakra_ep2,
        1_000 + ep2_16k_ns + 2_000,
        "EP2 Chakra keeps single-peer concurrency 1"
    );
}

#[test]
fn seeded_ep36_control_bypasses_fusion_and_keeps_pinned_scalar_result() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/aicb/sparse-moe-w144-ep36-pp2.toml");
    let text = fs::read_to_string(&path).expect("read EP36 fixture");
    let prepared = aicb::prepare(&path, &text).expect("prepare EP36");
    assert!(
        prepared.workload.operations.iter().any(|op| {
            matches!(
                &op.kind,
                OperationKind::Collective(c)
                    if c.algorithm == days::scenario::workload::Algorithm::AllToAll
                        && c.seeded.is_some()
            )
        }),
        "seeded local EP36 must stay unfused as explicit seeded collectives"
    );
    let image = compile_config(&path).expect("compile EP36");
    let (_, notifies, _) = aicb_support::stage_kinds(&image);
    assert!(
        notifies > 0,
        "seeded local EP36 emits per-pair NVLink notifies"
    );
    let result = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert!(result.pending_events.is_empty());
    assert_eq!(aicb_support::unfinished(&result), 0);
    assert_eq!(result.summary.received_packets, 144);
    assert_eq!(result.summary.received_bytes, 5_184);
    assert_eq!(result.summary.dropped_packets, 0);

    // Local seeded EP4 template also bypasses fusion and emits per-pair notifies.
    let seeded_template = fixture::moe_template("reduced")
        .replace("ep = 8", "ep = 4")
        .replace(
            "[workload.template]",
            "[workload.template]\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 11, zipf = 1 }",
        );
    let image = compile_text(
        "template-seeded-ep4.toml",
        &fixture::scenario("reduced-moe-imbalanced.toml", &seeded_template),
    );
    assert!(
        !image.seeded_all_to_alls.is_empty(),
        "seeded local EP4 template bypasses fusion"
    );
    let (_, seeded_notifies, _) = aicb_support::stage_kinds(&image);
    assert!(seeded_notifies > 0);
}

#[test]
fn mixed_group_ep8_control_stays_unfused_with_intra_server_notifies() {
    let locality = locality_32();
    let expected_intra_ns = locality
        .nvlink_message_delay_ns(4_096, 3, MTU)
        .expect("3 intra-server peers on EP8 across 2 servers");
    assert_eq!(expected_intra_ns, 105);

    let aicb_image = aicb_support::lower("reduced-moe-simai.toml");
    let template_image = compile_text(
        "template-ep8.toml",
        &fixture::scenario("reduced-moe-simai.toml", &fixture::moe_template("reduced")),
    );

    for (label, image) in [("aicb-ep8", &aicb_image), ("template-ep8", &template_image)] {
        let mut network_a2a = 0_usize;
        let mut intra_a2a_4k = 0_usize;
        for host in &image.host_states {
            for (generator, stage) in host.generators_with_stages() {
                let Some(StageRole::Collective(id)) = stage.map(|s| s.role) else {
                    continue;
                };
                if id.algorithm != CollectiveAlgorithm::AllToAll {
                    continue;
                }
                let flow = &image.flows[generator.flow.0 as usize];
                if flow.route.is_empty() {
                    let FlowGeneratorKind::Constant(timer) = generator.kind else {
                        panic!("{label}: intra-server AllToAll must use a notify timer");
                    };
                    if id.chunk_bytes == 4_096 {
                        assert_eq!(
                            timer.interval_ns + timer.first_departure_ns,
                            expected_intra_ns,
                            "{label}: mixed EP8 intra-server notify delay"
                        );
                        intra_a2a_4k += 1;
                    }
                } else {
                    network_a2a += 1;
                }
            }
        }
        assert!(network_a2a > 0, "{label}: cross-server EP8 network stages");
        assert!(intra_a2a_4k > 0, "{label}: intra-server EP8 notify stages");
    }
}

fn chakra_local_chain(ranks: u32, comm_type: i64, comm_size: i64) -> u64 {
    let rail = RailTopology::new(&SpectrumXConfig {
        gpus: u64::from(ranks),
        gpus_per_server: u64::from(ranks),
        nics_per_asw: 2,
        psws: 2,
        gpu_type: "A100".to_owned(),
        nic_rate_bps: 100_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
        nvlink_delay_model: NvlinkDelayModel::Port,
    })
    .expect("single-server rail");
    let locality = ServerLocality::new(rail.profile());
    let traces: Vec<_> = (0..ranks)
        .map(|rank| {
            let base = u64::from(rank) * 10;
            ChakraTrace {
                metadata: Metadata {
                    version: String::new(),
                    attributes: Vec::new(),
                },
                nodes: vec![
                    Node {
                        id: base,
                        name: "c0".into(),
                        node_type: 4,
                        data_deps: Vec::new(),
                        ctrl_deps: Vec::new(),
                        start_time_micros: 0,
                        duration_micros: 1,
                        attributes: Vec::new(),
                    },
                    Node {
                        id: base + 1,
                        name: "coll".into(),
                        node_type: 7,
                        data_deps: vec![base],
                        ctrl_deps: Vec::new(),
                        start_time_micros: 0,
                        duration_micros: 0,
                        attributes: vec![
                            Attribute {
                                name: "comm_type".into(),
                                value: Some(AttributeValue::Int64(comm_type)),
                            },
                            Attribute {
                                name: "pg_name".into(),
                                value: Some(AttributeValue::String("0".into())),
                            },
                            Attribute {
                                name: "comm_size".into(),
                                value: Some(AttributeValue::Int64(comm_size)),
                            },
                        ],
                    },
                    Node {
                        id: base + 2,
                        name: "c1".into(),
                        node_type: 4,
                        data_deps: vec![base + 1],
                        ctrl_deps: Vec::new(),
                        start_time_micros: 0,
                        duration_micros: 2,
                        attributes: Vec::new(),
                    },
                ],
            }
        })
        .collect();
    let workload = chakra::lower(
        &traces,
        &BTreeMap::new(),
        &locality,
        MTU,
        Transport {
            flow_type: "RoCE".into(),
            priority: 3,
            traffic: String::new(),
        },
    )
    .expect("lower local Chakra chain");
    assert_eq!(workload.operations.len(), 1);
    let OperationKind::Compute { duration_ns } = workload.operations[0].kind else {
        panic!("expected fused compute operation");
    };
    duration_ns
}

#[test]
fn local_ring_control_keeps_channel_port_concurrency_across_all_three_adapters() {
    let locality = locality_32();
    // 4-rank local ring of 32,768 B -> 4 channels, 2,048 B/msg.
    // Port concurrency 4 gives 85 ns/step; concurrency 3 would give 78 ns/step.
    let step_c4 = locality.nvlink_message_delay_ns(2_048, 4, MTU).unwrap();
    let step_c3 = locality.nvlink_message_delay_ns(2_048, 3, MTU).unwrap();
    assert_eq!((step_c4, step_c3), (85, 78));

    // 1. AICB local TP4 rings (AG, RS, AR) before a cross-server DP8 WG fork.
    let header = "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 4 ep: 1 pp: 1 \
                  vpp: 1 ga: 1 all_gpus: 32 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0";
    let dp_fork = "dp_fork\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tREDUCESCATTER\t262144\t100";
    let without = "tp_row\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tNONE\t0\t100";
    let (_, base_ns) = synthetic_aicb_first_segment(header, &[dp_fork, without]);
    for (op, steps) in [("ALLGATHER", 3_u64), ("REDUCESCATTER", 3), ("ALLREDUCE", 6)] {
        let with_ring = format!("tp_row\t-1\t1\t{op}\t32768\t1\tNONE\t0\t1\tNONE\t0\t100");
        let (_, ring_ns) = synthetic_aicb_first_segment(header, &[dp_fork, &with_ring]);
        assert_eq!(
            ring_ns - base_ns - 100,
            steps * step_c4,
            "AICB local TP4 {op} must charge port concurrency 4"
        );
    }

    // 2. Chakra 4-rank local rings (AR=0, AG=2 [comm_size per rank], RS=7).
    for (comm_type, comm_size, steps) in [(0, 32_768, 6_u64), (2, 8_192, 3), (7, 32_768, 3)] {
        assert_eq!(
            chakra_local_chain(4, comm_type, comm_size),
            1_000 + steps * step_c4 + 2_000,
            "Chakra local 4-rank ring comm_type={comm_type} must charge port concurrency 4"
        );
    }

    // 3. Template local TP4 dense rings (1 layer, TP4, EP1, DP8 on 32 GPUs, 8/server).
    let tpl_tp4 = fixture::dense_template("reduced")
        .replace("count = 2", "count = 1")
        .replace(
            "tp = 8, ep = 1, pp = 1, dp = 4",
            "tp = 4, ep = 1, pp = 1, dp = 8",
        )
        .replace("global_batch = 4", "global_batch = 8")
        .replace("hidden = 256", "hidden = 128");
    let image = compile_text(
        "template-tp4-ring.toml",
        &fixture::scenario("reduced-dense-megatron.toml", &tpl_tp4),
    );
    let act_tp4 = 3 * step_c4; // 32,768 B over TP4, 4 channels, 3 steps
    let embed_tp4 = locality
        .single_server_collective_delay_ns(6, 262_144 / 4 / 4, 4, MTU)
        .unwrap();
    let ce_tp4 = locality
        .single_server_collective_delay_ns(6, 512 / 4 / 4, 4, MTU)
        .unwrap();
    let expected_tpl = 2 // embedding fwd
        + 4 * (1 + act_tp4 + 100 + 1) // 1 dense layer: attn_col, attn_row, mlp_col, mlp_row
        + (1 + act_tp4 + 100 + 1) // final_column
        + (1 + embed_tp4 + 100 + 1) // embedding_norm
        + 3 * (ce_tp4 + 100 + 1) // 3 CE
        + 3 * 2 + 4 + 4 + 4 * 4 + 4; // backward ticks (3 CE, embed_norm, final_col, 4 dense, embed)
    assert_eq!(
        first_compute_durations(&image),
        vec![expected_tpl; 32],
        "template local TP4 rings must charge port concurrency 4"
    );
}

#[test]
fn chakra_mixed_local_all_to_all_fuses_equal_delays_and_refuses_unequal_delays() {
    let lower_for_rate = |nvlink_rate_bps: u64| {
        let rail = RailTopology::new(&SpectrumXConfig {
            gpus: 8,
            gpus_per_server: 8,
            nics_per_asw: 2,
            psws: 2,
            gpu_type: "A100".to_owned(),
            nic_rate_bps: 100_000_000_000,
            uplink_rate_bps: 400_000_000_000,
            nvlink_rate_bps,
            link_delay_ns: 500,
            nvlink_delay_ns: 25,
            nvlink_delay_model: NvlinkDelayModel::Port,
        })
        .expect("8-GPU single-server rail");
        let locality = ServerLocality::new(rail.profile());
        let traces: Vec<_> = (0_u64..8)
            .map(|rank| {
                let base = rank * 10;
                let pg = if rank < 3 { "1" } else { "2" };
                ChakraTrace {
                    metadata: Metadata {
                        version: String::new(),
                        attributes: Vec::new(),
                    },
                    nodes: vec![
                        Node {
                            id: base,
                            name: "c0".into(),
                            node_type: 4,
                            data_deps: Vec::new(),
                            ctrl_deps: Vec::new(),
                            start_time_micros: 0,
                            duration_micros: 1,
                            attributes: Vec::new(),
                        },
                        Node {
                            id: base + 1,
                            name: "a2a".into(),
                            node_type: 7,
                            data_deps: vec![base],
                            ctrl_deps: Vec::new(),
                            start_time_micros: 0,
                            duration_micros: 0,
                            attributes: vec![
                                Attribute {
                                    name: "comm_type".into(),
                                    value: Some(AttributeValue::Int64(6)),
                                },
                                Attribute {
                                    name: "pg_name".into(),
                                    value: Some(AttributeValue::String(pg.into())),
                                },
                                Attribute {
                                    name: "comm_size".into(),
                                    value: Some(AttributeValue::Int64(5)),
                                },
                            ],
                        },
                        Node {
                            id: base + 2,
                            name: "c1".into(),
                            node_type: 4,
                            data_deps: vec![base + 1],
                            ctrl_deps: Vec::new(),
                            start_time_micros: 0,
                            duration_micros: 2,
                            attributes: Vec::new(),
                        },
                    ],
                }
            })
            .collect();
        let groups = BTreeMap::from([(1, vec![0, 1, 2]), (2, vec![3, 4, 5, 6, 7])]);
        let transport = Transport {
            flow_type: "RoCE".into(),
            priority: 3,
            traffic: format!(
                "initial_delay = 0.0\n\
                 arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}\n\
                 pkt_size_dist = {{ type = \"DiscreteUniform\", low = {MTU}, high = {MTU} }}\n\
                 [dcqcn]\n\
                 max_rate_gbps = 100.0\n\
                 pacing_interval_ns = 80\n\
                 [roce]\n\
                 retransmit_timeout_ns = 1000000\n"
            ),
        };
        chakra::lower(&traces, &groups, &locality, MTU, transport)
    };

    // At 2.4 Tb/s both exchanges take 52 ns -> single fused 3,052 ns compute per rank.
    let fast_workload = lower_for_rate(2_400_000_000_000).expect("equal-delay local split fuses");
    let fabric = RAIL_FABRIC_32
        .replace("gpus = 32", "gpus = 8")
        .replace("psws = 4", "psws = 2");
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("chakra-mixed.toml");
    fs::write(&path, fabric).expect("write fabric");
    let fast = compile_config_with_workload(&path, &fast_workload, RouteWorkers::serial())
        .expect("compile mixed Chakra image");
    assert_eq!(first_compute_durations(&fast), vec![3_052; 8]);
    let (net, notifies, computes) = aicb_support::stage_kinds(&fast);
    assert!(net.is_empty());
    assert_eq!((notifies, computes), (0, 8));

    // At 8 Gb/s delays differ (53 vs 55 ns) -> named refusal naming sizes and delays.
    let error = lower_for_rate(8_000_000_000)
        .expect_err("unequal local all-to-all delays must be refused by name")
        .to_string();
    assert!(
        error.starts_with("UnsupportedChakraUnequalLocalAllToAll:")
            && error.contains("3 ranks")
            && error.contains("53 ns")
            && error.contains("5 ranks")
            && error.contains("55 ns"),
        "{error}"
    );
}

#[test]
fn aicb_matrix_bearing_local_dp_ep_all_to_all_preserves_existing_timing() {
    let text = "\
HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 1 pp: 1 vpp: 1 ga: 1 all_gpus: 8 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0
3
dp_fork\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tREDUCESCATTER\t262144\t100
dispatch\t-1\t1\tALLTOALL_DP_EP\t32768\t1\tNONE\t0\t1\tNONE\t0\t100
combine\t-1\t1\tALLTOALL_DP_EP\t32768\t1\tNONE\t0\t1\tNONE\t0\t100
";
    let trace = aicb::parse_trace(text).expect("parse DP_EP trace");
    let groups = aicb::form_groups(&trace.header, Fidelity::Megatron, 8).expect("groups");
    let routing = ExpertRouting::Imbalanced(ImbalanceParams {
        seed: 7,
        experts: 4,
        topk: 1,
        tokens_per_rank: 1,
        zipf: 0,
    });
    let options = PlanOptions {
        fidelity: Fidelity::Megatron,
        expert_routing: routing,
        mtu_bytes: MTU,
        gpu_type: "A100".to_owned(),
        simai_env: None,
    };
    let bounds = PropagationBounds {
        link_delay_ns: 500,
        nic_rate_bps: 400_000_000_000,
        nvlink_delay_ns: 25,
    };
    let plan = aicb::plan_schedule(&trace, &groups, &options, &bounds).expect("plan");
    let local_ops = &plan.stages[0].segments[0].single_server_ops;
    assert_eq!(local_ops.len(), 2);
    for &id in local_ops {
        let op = plan.ops[id];
        assert_eq!(
            (
                op.group,
                op.algorithm,
                op.group_size,
                op.servers,
                op.channels,
                op.message_bytes
            ),
            (GroupKind::DpEp, Algorithm::AllToAll, 4, 1, 1, 8_192)
        );
        assert_eq!(op.matrix.expect("attached matrix").bytes_per_copy, 32_768);
    }
    let rail = RailTopology::new(&SpectrumXConfig {
        gpus: 8,
        gpus_per_server: 8,
        nics_per_asw: 2,
        psws: 2,
        gpu_type: "A100".to_owned(),
        nic_rate_bps: 400_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
        nvlink_delay_model: NvlinkDelayModel::Port,
    })
    .expect("8-GPU rail");
    let workload = aicb::lower_plan(
        &plan,
        &groups,
        routing,
        &ServerLocality::new(rail.profile()),
        MTU,
        Transport {
            flow_type: "RoCE".into(),
            priority: 3,
            traffic: String::new(),
        },
    )
    .expect("lower");
    assert_eq!(
        workload.operations[0].kind,
        OperationKind::Compute { duration_ns: 429 },
        "matrix-bearing DP_EP all-to-all must keep its existing 429 ns fused segment (not uniform n-1)"
    );
}
