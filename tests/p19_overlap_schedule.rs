//! P19 PP1 overlap schedule: config selection, refusals, causality, partial order,
//! byte/operation ledgers, fork independence, positive-time overlap, width bounds,
//! step-time comparison (prediction written before measurement), and target-model coverage.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use days::scenario::{CompileError, compile_config, compile_config_validated};
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, CollectiveAlgorithm, CpuConfig, GeneratorStatus, MechanismTransitionRecord,
    ObservationMode, SimulationImage, StageOperation, StageRole, run_cpu_with_observations,
    run_scalar_with_observations,
};

fn compile_text(text: &str) -> Result<SimulationImage, CompileError> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("overlap.toml");
    fs::write(&path, text).unwrap();
    compile_config(path)
}

fn compile_text_validated(text: &str, backend: Backend) -> SimulationImage {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("overlap.toml");
    fs::write(&path, text).unwrap();
    compile_config_validated(path, RouteWorkers::serial(), backend)
        .unwrap_or_else(|err| panic!("validation failed on {backend:?}: {err}"))
        .0
        .into_image()
}

fn with_schedule(text: &str, schedule: Option<&str>) -> String {
    match schedule {
        Some(value) => text.replacen(
            "[workload.template]\n",
            &format!("[workload.template]\nschedule = \"{value}\"\n"),
            1,
        ),
        None => text.to_owned(),
    }
}

fn repo_fixture(rel: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel);
    fs::read_to_string(path).unwrap()
}

/// The approved small PP1 RoCE step-time fixture (p19-overlap.md acceptance item 3):
/// 8 ranks on 4 servers (2 GPUs/server), TP2/EP2/DP4 (expert_dp = 2), GA2,
/// 1 dense layer followed by 2 MoE layers, uniform routing, small integral parameter
/// buckets, fixed 20,000 ns per ordinary model record.
///
/// Prediction (written before measurement):
/// `schedule = "overlap"` achieves a strictly shorter simulated step time than
/// `schedule = "serial"` because the second forward supplies independent compute during
/// EP transfers in the paired `(B0, F1)` window and the final dense + embedding backward
/// hides early `expert_grad_rs` on Stream 2.
fn step_time_fixture(schedule: Option<&str>) -> String {
    let schedule_line = schedule
        .map(|s| format!("schedule = \"{s}\"\n"))
        .unwrap_or_default();
    format!(
        r#"seed = 7
duration = 2.0

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 2
nics_per_asw = 2
psws = 2
gpu_type = "H100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 3729
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 33_554_432
ecn_by_rate = [
    {{ rate_bps = 100000000000, kmin_bytes = 400_000, kmax_bytes = 1_600_000, pmax = 0.2 }},
    {{ rate_bps = 400000000000, kmin_bytes = 800_000, kmax_bytes = 3_200_000, pmax = 0.2 }},
]

[link]
mode = "Pfc"

[link.pfc]
host_links = true
by_tier = [
    {{ tier = "asw", xoff = [0, 0, 0, 4168818, 0, 0, 0, 0], xon = [0, 0, 0, 4165746, 0, 0, 0, 0] }},
    {{ tier = "psw", xoff = [0, 0, 0, 4154756, 0, 0, 0, 0], xon = [0, 0, 0, 4151684, 0, 0, 0, 0] }},
]
headroom_by_rate = [
    {{ rate_bps = 100000000000, bytes = 30574 }},
    {{ rate_bps = 400000000000, bytes = 75000 }},
]

[workload.template]
kind = "moe_training"
{schedule_line}layers = [
  {{ first = 0, count = 1, kind = "dense" }},
  {{ first = 1, count = 2, kind = "moe" }},
]
distinct_parameters = 2_097_152
routed_expert_parameters = 1_048_576
tp_replicas = {{ sum = 4096, average = 0, other = 0 }}
hidden = 1024
vocab = 1024
experts = 4
top_k = 2
sequence_length = 128
micro_batch = 1
global_batch = 8
activation_bytes = 2
parameter_bytes = 2
gradient_bytes = 4
compute_ns = 20_000
optimizer = {{ profile = "megatron_distributed_optimizer", model_dtype = "bf16", loss_scaling = "none", clip_grad = 1.0, step = "steady", check_success = true, report_grad_norm = true, log_zeros = false }}
loss = {{ cross_entropy = "unfused", per_token_normalization = false }}
parallelism = {{ tp = 2, ep = 2, pp = 1, dp = 4 }}

[workload.template.transport]
flow_type = "RoCE"
priority = 3

[workload.template.transport.traffic]
initial_delay = 0.0
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 9000, high = 9000 }}

[workload.template.transport.traffic.dcqcn]
max_rate_gbps = 100.0
pacing_interval_ns = 720

[workload.template.transport.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 3
ack_size_bytes = 60
window_bytes = 72500
variable_window = true
"#
    )
}

fn all_stages_finished(result: &days_executor::RunResult) -> bool {
    result.host_states.iter().all(|host| {
        host.generators_with_stages().all(|(generator, stage)| {
            stage.is_none() || generator.next_emission.status == GeneratorStatus::Finished
        })
    })
}

/// Exact step completion time measured from time 0 through the last event completing all
/// stages and draining pending work, verified with Scalar's exclusive horizon just before
/// and just after that timestamp.
fn exact_step_time_ns(image: &SimulationImage) -> (u64, days_executor::RunResult) {
    let full = run_scalar_with_observations(image, None, ObservationMode::Full)
        .expect("Scalar full run succeeds");
    assert!(full.pending_events.is_empty(), "pending events remain");
    assert!(all_stages_finished(&full), "unfinished stages remain");
    assert_eq!(full.summary.dropped_packets, 0, "unexpected packet drops");

    let mut last_event_ns = 0_u64;
    for dep in &full.departures {
        last_event_ns = last_event_ns.max(dep.time_ns);
    }
    for arr in &full.arrivals {
        last_event_ns = last_event_ns.max(arr.time_ns);
    }
    if let Some(diag) = &full.diagnostics {
        for rec in &diag.mechanism_transitions {
            last_event_ns = last_event_ns.max(rec.key().time_ns);
        }
    }
    assert!(last_event_ns > 0, "expected positive step completion time");

    // Exclusive horizon at `last_event_ns` stops strictly before the final event.
    let before = run_scalar_with_observations(image, Some(last_event_ns), ObservationMode::Summary)
        .expect("Scalar before-horizon run");
    assert!(
        !all_stages_finished(&before) || !before.pending_events.is_empty(),
        "step already complete strictly before {last_event_ns} ns"
    );

    // Exclusive horizon at `last_event_ns + 1` includes the final event.
    let after =
        run_scalar_with_observations(image, Some(last_event_ns + 1), ObservationMode::Summary)
            .expect("Scalar after-horizon run");
    assert!(
        all_stages_finished(&after) && after.pending_events.is_empty(),
        "step not complete through {last_event_ns} ns"
    );

    (last_event_ns, full)
}

fn total_payload_bytes(image: &SimulationImage) -> u64 {
    image
        .host_states
        .iter()
        .flat_map(|h| h.stages.iter().flatten())
        .filter_map(|stage| match stage.role {
            StageRole::Collective(id) => Some(id.chunk_bytes),
            StageRole::Compute(_) => None,
        })
        .sum()
}

fn total_compute_ns_per_host(image: &SimulationImage) -> Vec<u64> {
    image
        .host_states
        .iter()
        .map(|h| {
            h.stages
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

fn stream_of_op(image: &SimulationImage, op: StageOperation) -> u32 {
    image
        .stage_streams
        .binary_search_by_key(&op, |entry| entry.operation)
        .map_or(0, |idx| image.stage_streams[idx].stream)
}

#[test]
fn explicit_serial_matches_omission_and_invalid_schedules_are_refused() {
    let omitted = compile_text(&step_time_fixture(None)).expect("omitted schedule");
    let explicit = compile_text(&step_time_fixture(Some("serial"))).expect("explicit serial");
    assert!(omitted == explicit, "explicit serial changed the image");

    let unknown = compile_text(&step_time_fixture(Some("dualpipe")))
        .map(drop)
        .expect_err("unknown schedule must be refused")
        .to_string();
    assert!(
        unknown.contains("dualpipe") && unknown.contains("serial") && unknown.contains("overlap"),
        "{unknown}"
    );

    // PP > 1 with overlap stays a configuration error with a named refusal (ruling 1).
    let pp2_overlap = step_time_fixture(Some("overlap"))
        .replace("gpus = 8\n", "gpus = 16\n")
        .replace("pp = 1", "pp = 2");
    let err = compile_text(&pp2_overlap)
        .map(drop)
        .expect_err("overlap with PP > 1 must be refused")
        .to_string();
    assert!(
        err.contains("UnsupportedOverlapPipelineParallelism")
            && err.contains("pp")
            && err.contains("overlap"),
        "{err}"
    );

    // Serial with PP > 1 keeps its existing refusal.
    let pp2_serial = step_time_fixture(Some("serial")).replace("pp = 1", "pp = 2");
    let err_serial = compile_text(&pp2_serial)
        .map(drop)
        .expect_err("serial with PP > 1 must be refused")
        .to_string();
    assert!(err_serial.contains("parallelism.pp"), "{err_serial}");
}

#[test]
fn overlap_step_time_is_strictly_shorter_than_serial_and_witnesses_intersections() {
    let serial_img = compile_text_validated(&step_time_fixture(Some("serial")), Backend::Scalar);
    let overlap_img = compile_text_validated(&step_time_fixture(Some("overlap")), Backend::Scalar);

    // Exact byte and compute conservation across the whole step.
    assert_eq!(
        total_payload_bytes(&overlap_img),
        total_payload_bytes(&serial_img),
        "overlap changed total wire payload bytes"
    );
    assert_eq!(
        total_compute_ns_per_host(&overlap_img),
        total_compute_ns_per_host(&serial_img),
        "overlap changed per-host total compute duration"
    );

    // Overlap must use Streams 1 (model comms) and 2 (DP/optimizer comms).
    let streams: BTreeSet<u32> = overlap_img.stage_streams.iter().map(|s| s.stream).collect();
    assert_eq!(streams, BTreeSet::from([1, 2]), "expected streams 1 and 2");

    let (serial_ns, _serial_full) = exact_step_time_ns(&serial_img);
    let (overlap_ns, overlap_full) = exact_step_time_ns(&overlap_img);

    println!(
        "record=step_time serial_ns={serial_ns} overlap_ns={overlap_ns} diff_ns={} ratio={:.6} payload_bytes={}",
        serial_ns.saturating_sub(overlap_ns),
        overlap_ns as f64 / serial_ns as f64,
        total_payload_bytes(&overlap_img),
    );
    assert!(
        overlap_ns < serial_ns,
        "predicted strictly shorter overlap step time, got overlap={overlap_ns} ns vs serial={serial_ns} ns"
    );

    // Extract active intervals [start, end] per stage on host 0 and witness positive-time
    // intersections for both (a) Stream-0 compute with Stream-1 MoE communication and
    // (b) Stream-0 backward compute with Stream-2 early expert_grad_rs.
    let host0_stages: BTreeMap<days_executor::FlowId, (StageRole, u32, bool)> = overlap_img
        .host_states[0]
        .generators_with_stages()
        .filter_map(|(gen, st)| {
            let stage = st?;
            let op = match stage.role {
                StageRole::Collective(id) => StageOperation::Collective(id.collective_id),
                StageRole::Compute(c) => StageOperation::Compute(c.compute_id),
            };
            Some((
                gen.flow,
                (stage.role, stream_of_op(&overlap_img, op), stage.activated),
            ))
        })
        .collect();

    let mut starts: BTreeMap<days_executor::FlowId, u64> = BTreeMap::new();
    let mut ends: BTreeMap<days_executor::FlowId, u64> = BTreeMap::new();
    for (&flow, &(role, _, initially_active)) in &host0_stages {
        if initially_active {
            starts.insert(flow, 0);
            if let StageRole::Compute(c) = role {
                ends.insert(flow, c.duration_ns);
            }
        }
    }
    let diag = overlap_full
        .diagnostics
        .as_ref()
        .expect("Full mode retains diagnostics");
    for rec in &diag.mechanism_transitions {
        if let MechanismTransitionRecord::Collective(c) = rec {
            if c.activated && host0_stages.contains_key(&c.flow) {
                starts.entry(c.flow).or_insert(c.key.time_ns);
                if c.algorithm.is_none() && c.duration_ns > 0 {
                    ends.insert(c.flow, c.key.time_ns + c.duration_ns);
                }
            }
            if host0_stages.contains_key(&c.cause_flow) && c.cause_delay_ns > 0 {
                let entry = ends.entry(c.cause_flow).or_insert(0);
                *entry = (*entry).max(c.key.time_ns);
            }
        }
    }
    let payload_flow: BTreeMap<_, _> = overlap_full
        .observed_packets
        .iter()
        .map(|pkt| (pkt.id, pkt.flow))
        .collect();
    for dep in &overlap_full.departures {
        if let Some(&flow) = payload_flow.get(&dep.payload) {
            if host0_stages.contains_key(&flow) {
                let entry = ends.entry(flow).or_insert(0);
                *entry = (*entry).max(dep.time_ns);
            }
        }
    }
    for arr in &overlap_full.arrivals {
        if let Some(&flow) = payload_flow.get(&arr.payload) {
            if host0_stages.contains_key(&flow) {
                let entry = ends.entry(flow).or_insert(0);
                *entry = (*entry).max(arr.time_ns);
            }
        }
    }

    let mut s0_intervals = Vec::new();
    let mut s1_intervals = Vec::new();
    let mut s2_rs_intervals = Vec::new();
    for (&flow, &(role, stream, _)) in &host0_stages {
        let (Some(&s), Some(&e)) = (starts.get(&flow), ends.get(&flow)) else {
            continue;
        };
        if e <= s {
            continue;
        }
        match (stream, role) {
            (0, StageRole::Compute(_)) => s0_intervals.push((s, e, flow)),
            (1, StageRole::Collective(_)) => s1_intervals.push((s, e, flow)),
            (2, StageRole::Collective(id))
                if id.algorithm == CollectiveAlgorithm::ReduceScatter && id.group_size == 2 =>
            {
                s2_rs_intervals.push((s, e, flow));
            }
            _ => {}
        }
    }

    let s0_s1_overlap = s0_intervals
        .iter()
        .flat_map(|&(a0, a1, fa)| {
            s1_intervals.iter().filter_map(move |&(b0, b1, fb)| {
                let lo = a0.max(b0);
                let hi = a1.min(b1);
                (hi > lo).then(|| (lo, hi, hi - lo, fa, fb))
            })
        })
        .collect::<Vec<_>>();
    assert!(
        !s0_s1_overlap.is_empty(),
        "expected positive-time intersection between Stream-0 compute and Stream-1 MoE comm"
    );

    let s0_s2_overlap = s0_intervals
        .iter()
        .flat_map(|&(a0, a1, fa)| {
            s2_rs_intervals.iter().filter_map(move |&(b0, b1, fb)| {
                let lo = a0.max(b0);
                let hi = a1.min(b1);
                (hi > lo).then(|| (lo, hi, hi - lo, fa, fb))
            })
        })
        .collect::<Vec<_>>();
    assert!(
        !s0_s2_overlap.is_empty(),
        "expected positive-time intersection between Stream-0 backward compute and Stream-2 early expert_grad_rs"
    );
    println!(
        "record=overlap_witnesses s0_s1_pairs={} s0_s1_max_ns={} s0_s2_pairs={} s0_s2_max_ns={}",
        s0_s1_overlap.len(),
        s0_s1_overlap.iter().map(|x| x.2).max().unwrap_or(0),
        s0_s2_overlap.len(),
        s0_s2_overlap.iter().map(|x| x.2).max().unwrap_or(0),
    );
}

#[cfg(feature = "test")]
#[test]
fn overlap_tp_gradient_reduction_waits_for_ordinary_dp_rs_per_rank() {
    use days::scenario::workload::OperationKind;
    use std::collections::VecDeque;

    let rank_reaches = |ops: &[days::scenario::workload::Operation],
                        groups: &[Vec<u64>],
                        rank: usize,
                        src: usize,
                        dst: usize|
     -> bool {
        let host = rank as u64;
        assert!(groups[ops[src].group].contains(&host));
        assert!(groups[ops[dst].group].contains(&host));
        let mut visited = vec![false; ops.len()];
        let mut q = VecDeque::new();
        visited[dst] = true;
        q.push_back(dst);
        while let Some(u) = q.pop_front() {
            if u == src {
                return true;
            }
            for &p in &ops[u].after {
                if groups[ops[p].group].contains(&host) && !visited[p] {
                    visited[p] = true;
                    q.push_back(p);
                }
            }
        }
        false
    };

    let direct_compute_gate = |ops: &[days::scenario::workload::Operation],
                               groups: &[Vec<u64>],
                               rank: usize,
                               op: usize| {
        let host = rank as u64;
        let gates: Vec<usize> = ops[op]
            .after
            .iter()
            .copied()
            .filter(|&p| {
                ops[p].stream == 0
                    && matches!(ops[p].kind, OperationKind::Compute { .. })
                    && groups[ops[p].group].contains(&host)
            })
            .collect();
        assert_eq!(
            gates.len(),
            1,
            "rank {rank} collective op {op} must have one direct Stream-0 compute gate, got {gates:?}"
        );
        gates[0]
    };

    // 1. Server-local TP (acceptance fixture, both TP SUM+AVG, seeded GA2, and GA1/EP1 control).
    // Native training templates require TP groups to fit within a server
    // (`UnsupportedCrossServerTemplateTp`), so TP SUM and TP AVG always fuse into the
    // Stream-0 compute segment immediately preceding `rerun_vote`.
    let ga2_local_tp = step_time_fixture(Some("overlap"));
    let ga2_tp_sum_avg = step_time_fixture(Some("overlap")).replace(
        "tp_replicas = { sum = 4096, average = 0, other = 0 }",
        "tp_replicas = { sum = 4096, average = 4096, other = 0 }",
    );
    let ga2_seeded = step_time_fixture(Some("overlap")).replace(
        "compute_ns = 20_000",
        "compute_ns = 20_000\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 7, zipf = 1 }",
    );
    let ga1_ep1_overlap = step_time_fixture(Some("overlap"))
        .replace("global_batch = 8", "global_batch = 4")
        .replace(
            "parallelism = { tp = 2, ep = 2, pp = 1, dp = 4 }",
            "parallelism = { tp = 2, ep = 1, pp = 1, dp = 4 }",
        )
        .replace(
            "routed_expert_parameters = 1_048_576",
            "routed_expert_parameters = 524_288",
        )
        .replace(
            "tp_replicas = { sum = 4096, average = 0, other = 0 }",
            "tp_replicas = { sum = 4096, average = 4096, other = 0 }",
        );

    for (label, text, expect_avg) in [
        ("ga2_local_tp", &ga2_local_tp, false),
        ("ga2_tp_sum_avg", &ga2_tp_sum_avg, true),
        ("ga2_seeded", &ga2_seeded, false),
        ("ga1_ep1", &ga1_ep1_overlap, true),
    ] {
        let insp = days::workload::template::inspect(text).expect("overlap inspect");
        let ops = &insp.workload.operations;
        let groups = &insp.workload.groups;
        let world = groups.iter().flatten().copied().max().unwrap_or(0) as usize + 1;
        let wire_rows: Vec<_> = insp.rows.iter().filter(|r| r.stream > 0).collect();
        let wire_ops: Vec<usize> = ops
            .iter()
            .enumerate()
            .filter_map(|(i, op)| matches!(op.kind, OperationKind::Collective(_)).then_some(i))
            .collect();
        assert_eq!(wire_rows.len(), wire_ops.len());
        assert!(
            insp.rows
                .iter()
                .any(|r| r.label == "tp_grad_sum" && r.stream == 0),
            "{label}: expected server-local tp_grad_sum on stream 0"
        );
        if expect_avg {
            assert!(
                insp.rows
                    .iter()
                    .any(|r| r.label == "tp_grad_avg" && r.stream == 0),
                "{label}: expected server-local tp_grad_avg on stream 0"
            );
        }
        for rank in 0..world {
            let dense_rs = wire_rows
                .iter()
                .zip(&wire_ops)
                .find_map(|(r, &id)| {
                    (r.label == "dense_grad_rs" && r.group.contains(&(rank as u32))).then_some(id)
                })
                .expect("dense_grad_rs op on rank");
            let rerun_vote = wire_rows
                .iter()
                .zip(&wire_ops)
                .find_map(|(r, &id)| {
                    (r.label == "rerun_vote" && r.group.contains(&(rank as u32))).then_some(id)
                })
                .expect("rerun_vote op on rank");
            let tp_segment = direct_compute_gate(ops, groups, rank, rerun_vote);
            assert!(
                ops[tp_segment].after.contains(&dense_rs),
                "{label}: rank {rank} TP reduction segment (op {tp_segment}, after={:?}) missing direct host-matched dense_grad_rs (op {dense_rs})",
                ops[tp_segment].after
            );
            assert!(
                rank_reaches(ops, groups, rank, dense_rs, tp_segment),
                "{label}: rank {rank} TP reduction segment (op {tp_segment}, after={:?}) does not wait for dense_grad_rs (op {dense_rs})",
                ops[tp_segment].after
            );
        }
    }

    // 2. GA1/EP1 control (neither paired MoE overlap nor early expert RS active): zero gain.
    let ga1_ep1_serial = ga1_ep1_overlap.replace("schedule = \"overlap\"", "schedule = \"serial\"");
    let serial_img = compile_text_validated(&ga1_ep1_serial, Backend::Scalar);
    let overlap_img = compile_text_validated(&ga1_ep1_overlap, Backend::Scalar);
    let (serial_ns, _) = exact_step_time_ns(&serial_img);
    let (overlap_ns, _) = exact_step_time_ns(&overlap_img);
    println!(
        "record=ga1_ep1_control serial_ns={serial_ns} overlap_ns={overlap_ns} diff_ns={}",
        serial_ns as i64 - overlap_ns as i64
    );
    assert_eq!(
        overlap_ns, serial_ns,
        "GA1/EP1 control with neither approved overlap opportunity must show zero step-time gain"
    );
}

#[test]
fn overlap_edge_matrix_validates_drains_and_matches_cpu_workers() {
    // 1. GA1, GA2, GA3
    // 2. Repeated weights (Inkling-style loop)
    // 3. Seeded EP imbalanced + sparse zero-send group (seed 32)
    // 4. EP1 (merged DP buckets)
    // 5. Singleton expert DP (dp == ep) and non-singleton expert DP (dp > ep)
    // 6. Zero compute inputs (constant 0 and ByKind zeros) + positive ByKind
    // 7. Single-server all-local (uniform and seeded)
    let base = step_time_fixture(Some("overlap"));
    let cases: Vec<(&str, String, bool)> = vec![
        ("ga1", base.replace("global_batch = 8", "global_batch = 4"), true),
        ("ga2", base.clone(), true),
        ("ga3", base.replace("global_batch = 8", "global_batch = 12"), true),
        (
            "repeated_weights_ga2",
            base.replace(
                "{ first = 1, count = 2, kind = \"moe\" },",
                "{ first = 1, count = 2, kind = \"moe\", repeat = 2 },",
            ),
            true,
        ),
        (
            "seeded_imbalanced_ga2",
            base.replace(
                "compute_ns = 20_000",
                "compute_ns = 20_000\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 7, zipf = 1 }",
            ),
            true,
        ),
        (
            "seeded_sparse_local_group",
            with_schedule(
                include_str!("fixtures/template/seeded-local-group.toml"),
                Some("overlap"),
            )
            .replace("distinct_parameters = 26_070_385_152", "distinct_parameters = 2_097_152")
            .replace("routed_expert_parameters = 24_461_180_928", "routed_expert_parameters = 1_048_576")
            .replace("tp_replicas = { sum = 7_214_592, average = 0, other = 0 }", "tp_replicas = { sum = 4096, average = 0, other = 0 }")
            .replace("vocab = 201024", "vocab = 1024")
            .replace("global_batch = 4", "global_batch = 8"),
            true,
        ),
        (
            "ep1_merged_dp_ga2",
            base.replace("parallelism = { tp = 2, ep = 2, pp = 1, dp = 4 }", "parallelism = { tp = 2, ep = 1, pp = 1, dp = 4 }")
                .replace("routed_expert_parameters = 1_048_576", "routed_expert_parameters = 524_288"),
            true,
        ),
        (
            "singleton_expert_dp_ga2",
            base.replace("gpus = 8\n", "gpus = 4\n")
                .replace("global_batch = 8", "global_batch = 4")
                .replace("parallelism = { tp = 2, ep = 2, pp = 1, dp = 4 }", "parallelism = { tp = 2, ep = 2, pp = 1, dp = 2 }"),
            true,
        ),
        (
            "zero_compute_constant",
            base.replace("compute_ns = 20_000", "compute_ns = 0"),
            true,
        ),
        (
            "zero_compute_by_kind",
            base.replace(
                "compute_ns = 20_000",
                "compute_ns = { dense = { fwd = 0, ig = 0, wg = 0 }, moe = { fwd = 0, ig = 0, wg = 0 } }",
            ),
            true,
        ),
        (
            "positive_compute_by_kind",
            base.replace(
                "compute_ns = 20_000",
                "compute_ns = { dense = { fwd = 40_000, ig = 30_000, wg = 50_000 }, moe = { fwd = 25_000, ig = 20_000, wg = 35_000 } }",
            ),
            true,
        ),
        (
            "single_server_uniform_local",
            base.replace("gpus = 8\n", "gpus = 4\n")
                .replace("gpus_per_server = 2", "gpus_per_server = 4")
                .replace("global_batch = 8", "global_batch = 4")
                .replace("parallelism = { tp = 2, ep = 2, pp = 1, dp = 4 }", "parallelism = { tp = 2, ep = 2, pp = 1, dp = 2 }"),
            true,
        ),
        (
            "single_server_seeded_local",
            base.replace("gpus = 8\n", "gpus = 4\n")
                .replace("gpus_per_server = 2", "gpus_per_server = 4")
                .replace("global_batch = 8", "global_batch = 4")
                .replace("parallelism = { tp = 2, ep = 2, pp = 1, dp = 4 }", "parallelism = { tp = 2, ep = 2, pp = 1, dp = 2 }")
                .replace(
                    "compute_ns = 20_000",
                    "compute_ns = 20_000\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 11, zipf = 1 }",
                ),
            true,
        ),
        (
            "single_server_seeded_zero_send_group",
            with_schedule(
                include_str!("fixtures/template/seeded-local-group.toml"),
                Some("overlap"),
            )
            .replace("gpus_per_server = 2", "gpus_per_server = 8")
            .replace("distinct_parameters = 26_070_385_152", "distinct_parameters = 2_097_152")
            .replace("routed_expert_parameters = 24_461_180_928", "routed_expert_parameters = 1_048_576")
            .replace("tp_replicas = { sum = 7_214_592, average = 0, other = 0 }", "tp_replicas = { sum = 4096, average = 0, other = 0 }")
            .replace("vocab = 201024", "vocab = 1024")
            .replace("global_batch = 4", "global_batch = 8"),
            true,
        ),
        (
            "pure_dense_ga2",
            base.replace(
                "layers = [\n  { first = 0, count = 1, kind = \"dense\" },\n  { first = 1, count = 2, kind = \"moe\" },\n]",
                "layers = [\n  { first = 0, count = 2, kind = \"dense\" },\n]",
            )
            .replace("routed_expert_parameters = 1_048_576", "routed_expert_parameters = 0"),
            true,
        ),
        (
            "inkling_mini_ga1",
            with_schedule(&repo_fixture("configs/p19/inkling-mini.toml"), Some("overlap")),
            false,
        ),
    ];

    for (name, text, run_cpu) in cases {
        let serial_text = text.replace("schedule = \"overlap\"", "schedule = \"serial\"");
        let serial_img = compile_text_validated(&serial_text, Backend::Scalar);
        let overlap_img = compile_text_validated(&text, Backend::Scalar);

        assert_eq!(
            total_payload_bytes(&overlap_img),
            total_payload_bytes(&serial_img),
            "{name}: total payload bytes differ between serial and overlap"
        );
        assert_eq!(
            total_compute_ns_per_host(&overlap_img),
            total_compute_ns_per_host(&serial_img),
            "{name}: total compute ns per host differ between serial and overlap"
        );

        if run_cpu {
            let scalar = run_scalar_with_observations(&overlap_img, None, ObservationMode::Summary)
                .unwrap_or_else(|e| panic!("{name}: Scalar failed: {e}"));
            assert!(
                all_stages_finished(&scalar) && scalar.pending_events.is_empty(),
                "{name}: Scalar did not drain completely"
            );
            for workers in [1, 2, 4] {
                let cpu = run_cpu_with_observations(
                    &overlap_img,
                    None,
                    CpuConfig {
                        workers,
                        ..Default::default()
                    },
                    ObservationMode::Summary,
                )
                .unwrap_or_else(|e| panic!("{name}: CPU({workers}) failed: {e}"));
                assert_eq!(
                    cpu.result, scalar,
                    "{name}: CPU({workers}) diverged from Scalar complete state"
                );
            }
        }
    }
}

#[cfg(feature = "test")]
fn check_overlap_causality(
    name: &str,
    overlap: &days::workload::template::Inspection,
    ga_count: usize,
) -> Result<(), String> {
    use days::scenario::workload::OperationKind;
    use std::collections::VecDeque;

    let ops = &overlap.workload.operations;
    let groups = &overlap.workload.groups;
    let n = ops.len();
    let req =
        |cond: bool, msg: String| -> Result<(), String> { if cond { Ok(()) } else { Err(msg) } };

    // 1. Validate global DAG acyclicity and valid predecessor indices.
    {
        let mut succs = vec![Vec::new(); n];
        let mut indeg = vec![0_usize; n];
        for (i, op) in ops.iter().enumerate() {
            for &p in &op.after {
                if p >= n {
                    return Err(format!("op {i} references out-of-range predecessor {p}"));
                }
                succs[p].push(i);
                indeg[i] += 1;
            }
        }
        let mut q = VecDeque::new();
        for (i, &d) in indeg.iter().enumerate() {
            if d == 0 {
                q.push_back(i);
            }
        }
        let mut seen = 0_usize;
        while let Some(u) = q.pop_front() {
            seen += 1;
            for &v in &succs[u] {
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    q.push_back(v);
                }
            }
        }
        req(
            seen == n,
            format!("{name}: workload operation DAG has a cycle"),
        )?;
    }

    // 2. Build PER-RANK host-local reachability (only edges whose source and target both run on `rank`).
    struct RankReach {
        to_local: Vec<Option<usize>>,
        reach: Vec<Vec<bool>>,
    }
    impl RankReach {
        fn reaches(&self, src: usize, dst: usize) -> bool {
            match (self.to_local[src], self.to_local[dst]) {
                (Some(u), Some(v)) => self.reach[u][v],
                _ => false,
            }
        }
    }

    let world = groups.iter().flatten().copied().max().unwrap_or(0) as usize + 1;
    let mut rank_reaches: Vec<RankReach> = Vec::with_capacity(world);
    for rank in 0..world {
        let host = rank as u64;
        let mut to_local = vec![None; n];
        let mut local_ops = Vec::new();
        for (idx, op) in ops.iter().enumerate() {
            if groups[op.group].contains(&host) {
                to_local[idx] = Some(local_ops.len());
                local_ops.push(idx);
            }
        }
        let k = local_ops.len();
        let mut succs = vec![Vec::new(); k];
        let mut indeg = vec![0_usize; k];
        for (local_i, &op_idx) in local_ops.iter().enumerate() {
            for &p in &ops[op_idx].after {
                if let Some(local_p) = to_local[p] {
                    succs[local_p].push(local_i);
                    indeg[local_i] += 1;
                }
            }
        }
        let mut q = VecDeque::new();
        for (i, &d) in indeg.iter().enumerate() {
            if d == 0 {
                q.push_back(i);
            }
        }
        let mut topo = Vec::with_capacity(k);
        while let Some(u) = q.pop_front() {
            topo.push(u);
            for &v in &succs[u] {
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    q.push_back(v);
                }
            }
        }
        req(
            topo.len() == k,
            format!("{name}: rank {rank} host-local DAG has a cycle"),
        )?;
        let mut reach = vec![vec![false; k]; k];
        for &u in topo.iter().rev() {
            reach[u][u] = true;
            for &v in &succs[u] {
                for w in 0..k {
                    if reach[v][w] {
                        reach[u][w] = true;
                    }
                }
            }
        }
        rank_reaches.push(RankReach { to_local, reach });
    }

    // Identify a collective's launching Stream-0 compute op INDEPENDENTLY of `ops[op].after`:
    // the immediately preceding Stream-0 compute op on `rank` in issue order.
    let preceding_compute = |rank: usize, op: usize| -> Result<usize, String> {
        let host = rank as u64;
        (0..op)
            .rev()
            .find(|&p| {
                ops[p].stream == 0
                    && matches!(ops[p].kind, OperationKind::Compute { .. })
                    && groups[ops[p].group].contains(&host)
            })
            .ok_or_else(|| {
                format!(
                    "{name}: rank {rank} collective op {op} has no preceding Stream-0 compute op"
                )
            })
    };

    // 3. Per-rank stream direct chain invariant & direct compute gate invariant.
    for rank in 0..world {
        let host = rank as u64;
        let mut last_on_stream: [Option<usize>; 3] = [None; 3];
        for (idx, op) in ops.iter().enumerate() {
            if !groups[op.group].contains(&host) {
                continue;
            }
            let s = op.stream as usize;
            req(s <= 2, format!("{name}: unexpected stream {s} on op {idx}"))?;
            if let Some(prev) = last_on_stream[s] {
                req(
                    op.after.contains(&prev),
                    format!(
                        "{name}: rank {rank} stream {s} op {idx} missing direct edge from previous stream-{s} op {prev} (after={:?})",
                        op.after
                    ),
                )?;
            }
            if matches!(op.kind, OperationKind::Collective(_)) {
                let gates: Vec<usize> = op
                    .after
                    .iter()
                    .copied()
                    .filter(|&p| {
                        ops[p].stream == 0
                            && matches!(ops[p].kind, OperationKind::Compute { .. })
                            && groups[ops[p].group].contains(&host)
                    })
                    .collect();
                req(
                    gates.len() == 1,
                    format!(
                        "{name}: rank {rank} collective op {idx} must have 1 direct Stream-0 compute gate, got {gates:?}"
                    ),
                )?;
            } else if let OperationKind::Compute { duration_ns } = op.kind {
                req(
                    duration_ns > 0,
                    format!("{name}: compute op {idx} has zero duration"),
                )?;
            }
            last_on_stream[s] = Some(idx);
        }
    }

    // 4. Independent PER-RANK partial-order reconstruction to actual consuming compute ops.
    let wire_rows: Vec<_> = overlap.rows.iter().filter(|r| r.stream > 0).collect();
    let wire_op_ids: Vec<usize> = ops
        .iter()
        .enumerate()
        .filter_map(|(idx, op)| matches!(op.kind, OperationKind::Collective(_)).then_some(idx))
        .collect();
    req(
        wire_rows.len() == wire_op_ids.len(),
        format!("{name}: wire row count disagrees with collective op count"),
    )?;

    for (rank, rr) in rank_reaches.iter().enumerate() {
        let host = rank as u64;
        let edge = |src: usize, dst: usize, why: &str| -> Result<(), String> {
            req(
                rr.reaches(src, dst),
                format!(
                    "{name}: rank {rank} missing host-local causal path {src} -> {dst} ({why})"
                ),
            )
        };

        let mut by_key: BTreeMap<(Option<usize>, &'static str, String), Vec<usize>> =
            BTreeMap::new();
        let mut update: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut wire_launching_computes = BTreeSet::new();
        for (row, &op_id) in wire_rows.iter().zip(&wire_op_ids) {
            if !row.group.contains(&(rank as u32)) {
                continue;
            }
            wire_launching_computes.insert(preceding_compute(rank, op_id)?);
            if row.phase == "update" {
                update.entry(row.label.clone()).or_default().push(op_id);
            } else {
                by_key
                    .entry((row.microbatch, row.phase, row.label.clone()))
                    .or_default()
                    .push(op_id);
            }
        }

        let dense_rs = update["dense_grad_rs"][0];
        let vote = update["rerun_vote"][0];
        let norm = update["grad_norm_sum"][0];
        let loss = update["loss_report"][0];
        // Identify each collective's launching compute independently of `after`.
        let final_bwd_tail = preceding_compute(rank, dense_rs)?;
        let vote_gate = preceding_compute(rank, vote)?;
        let norm_gate = preceding_compute(rank, norm)?;
        let loss_gate = preceding_compute(rank, loss)?;

        if name != "ep1_ga2" {
            let expert_rs = update["expert_grad_rs"][0];
            let expert_rs_gate = preceding_compute(rank, expert_rs)?;
            req(
                final_bwd_tail > expert_rs,
                format!(
                    "{name}: rank {rank} final local-backward tail {final_bwd_tail} must follow early expert_grad_rs {expert_rs}"
                ),
            )?;

            for m in 0..ga_count {
                let counts = &by_key[&(Some(m), "fwd", "token_counts".into())];
                let fwd_disp = &by_key[&(Some(m), "fwd", "dispatch".into())];
                let fwd_probs = &by_key[&(Some(m), "fwd", "router_probs_ep".into())];
                let fwd_comb = &by_key[&(Some(m), "fwd", "combine".into())];
                let bwd_comb = &by_key[&(Some(m), "ig", "combine".into())];
                let bwd_probs = &by_key[&(Some(m), "ig", "router_probs_ep".into())];
                let bwd_disp = &by_key[&(Some(m), "ig", "dispatch".into())];
                let visits = counts.len();
                req(visits > 0, format!("{name}: expected visits > 0"))?;

                // Forward visits: counts -> disp_gate -> disp -> probs_gate -> probs,
                // (disp, probs) -> expert_compute (comb_gate) -> comb -> next counts_gate.
                for v in 0..visits {
                    let disp_gate = preceding_compute(rank, fwd_disp[v])?;
                    let probs_gate = preceding_compute(rank, fwd_probs[v])?;
                    let expert_fwd = preceding_compute(rank, fwd_comb[v])?;
                    edge(counts[v], disp_gate, "fwd counts -> dispatch gate")?;
                    edge(disp_gate, fwd_disp[v], "fwd dispatch gate -> dispatch")?;
                    edge(fwd_disp[v], probs_gate, "fwd dispatch -> router_probs gate")?;
                    edge(
                        probs_gate,
                        fwd_probs[v],
                        "fwd router_probs gate -> router_probs",
                    )?;
                    edge(fwd_disp[v], expert_fwd, "fwd dispatch -> expert compute")?;
                    edge(
                        fwd_probs[v],
                        expert_fwd,
                        "fwd router_probs -> expert compute",
                    )?;
                    edge(expert_fwd, fwd_comb[v], "fwd expert compute -> combine")?;
                    if v + 1 < visits {
                        let next_counts_gate = preceding_compute(rank, counts[v + 1])?;
                        edge(
                            fwd_comb[v],
                            next_counts_gate,
                            "fwd combine -> next visit compute",
                        )?;
                    }
                }

                // Saved forward -> backward consuming compute for every visit.
                let bwd_first_gate = preceding_compute(rank, bwd_comb[0])?;
                edge(
                    fwd_comb[visits - 1],
                    bwd_first_gate,
                    "last fwd combine -> first bwd compute",
                )?;
                for (v, &bwd_c) in bwd_comb.iter().enumerate().take(visits) {
                    let fwd_v = visits - 1 - v;
                    let bwd_comb_gate = preceding_compute(rank, bwd_c)?;
                    let expert_fwd = preceding_compute(rank, fwd_comb[fwd_v])?;
                    edge(
                        fwd_comb[fwd_v],
                        bwd_comb_gate,
                        "saved fwd combine -> matching bwd compute",
                    )?;
                    edge(
                        expert_fwd,
                        bwd_comb_gate,
                        "saved fwd expert compute -> matching bwd compute",
                    )?;
                }

                // Backward visits: bwd_comb -> bwd_expert_compute (bwd_probs_gate) -> bwd_probs
                // -> bwd_disp_gate -> bwd_disp -> next bwd_comb_gate.
                for v in 0..visits {
                    let expert_bwd = preceding_compute(rank, bwd_probs[v])?;
                    let bwd_disp_gate = preceding_compute(rank, bwd_disp[v])?;
                    edge(bwd_comb[v], expert_bwd, "bwd combine -> bwd expert compute")?;
                    edge(
                        expert_bwd,
                        bwd_probs[v],
                        "bwd expert compute -> bwd router_probs",
                    )?;
                    edge(
                        bwd_probs[v],
                        bwd_disp_gate,
                        "bwd router_probs -> bwd dispatch gate",
                    )?;
                    edge(
                        bwd_disp_gate,
                        bwd_disp[v],
                        "bwd dispatch gate -> bwd dispatch",
                    )?;
                    if v + 1 < visits {
                        let next_bwd_gate = preceding_compute(rank, bwd_comb[v + 1])?;
                        edge(
                            bwd_disp[v],
                            next_bwd_gate,
                            "bwd dispatch -> next bwd compute",
                        )?;
                    }
                }

                // Final backward visit -> this pass's dense/embedding backward tail, identified
                // independently of any collective's declared `after` predecessors.
                let last_bwd_disp = bwd_disp[visits - 1];
                let pass_bwd_tail = if m + 1 < ga_count {
                    // Paired backward pass B(m) finishes its dense/embedding tail on Stream 0
                    // while F(m+1) still has wire boundaries remaining, emitting the unique
                    // non-wire-launching Stream-0 compute op between B(m)'s last dispatch and
                    // B(m+1)'s first backward collective.
                    let next_bwd_start = by_key[&(Some(m + 1), "ig", "combine".into())][0];
                    let tails: Vec<usize> = ((last_bwd_disp + 1)..next_bwd_start)
                        .filter(|&p| {
                            ops[p].stream == 0
                                && matches!(ops[p].kind, OperationKind::Compute { .. })
                                && groups[ops[p].group].contains(&host)
                                && !wire_launching_computes.contains(&p)
                        })
                        .collect();
                    req(
                        tails.len() == 1,
                        format!(
                            "{name}: rank {rank} microbatch {m} expected 1 paired dense/embedding backward tail in ({last_bwd_disp}..{next_bwd_start}), got {tails:?}"
                        ),
                    )?;
                    tails[0]
                } else {
                    // Final microbatch B(M-1) finishes its dense/embedding backward tail in
                    // the Stream-0 compute op immediately preceding ordinary `dense_grad_rs`.
                    final_bwd_tail
                };
                edge(
                    last_bwd_disp,
                    pass_bwd_tail,
                    "final backward dispatch -> pass dense/embedding backward tail",
                )?;
                edge(
                    pass_bwd_tail,
                    dense_rs,
                    "pass dense/embedding backward tail -> ordinary dense_grad_rs",
                )?;
                if m + 2 < ga_count {
                    let m2_counts_gate = preceding_compute(
                        rank,
                        by_key[&(Some(m + 2), "fwd", "token_counts".into())][0],
                    )?;
                    edge(
                        pass_bwd_tail,
                        m2_counts_gate,
                        "window drain pass backward tail -> microbatch m+2 fwd compute",
                    )?;
                }

                // Cross-microbatch and window-drain ordering to consuming compute.
                let first_counts_gate = preceding_compute(rank, counts[0])?;
                if m >= 1 {
                    let prev_fwd_comb = &by_key[&(Some(m - 1), "fwd", "combine".into())];
                    edge(
                        *prev_fwd_comb.last().unwrap(),
                        first_counts_gate,
                        "prev fwd combine -> next microbatch fwd compute",
                    )?;
                }
                if m >= 2 {
                    let prev2_bwd_disp = &by_key[&(Some(m - 2), "ig", "dispatch".into())];
                    edge(
                        *prev2_bwd_disp.last().unwrap(),
                        first_counts_gate,
                        "window drain prev2 bwd dispatch -> microbatch m fwd compute",
                    )?;
                }

                // Gradient-RS readiness: every backward MoE visit reaches both expert_grad_rs
                // and final local-backward tail preceding ordinary dense_grad_rs.
                for &d in bwd_disp {
                    edge(d, expert_rs_gate, "bwd dispatch -> expert_grad_rs gate")?;
                    edge(
                        d,
                        final_bwd_tail,
                        "bwd dispatch -> final local-backward tail",
                    )?;
                }
            }

            edge(
                expert_rs_gate,
                expert_rs,
                "expert_grad_rs gate -> expert_grad_rs",
            )?;
            edge(
                expert_rs,
                dense_rs,
                "Stream-2 expert_grad_rs -> dense_grad_rs",
            )?;
        }

        // Optimizer reductions & tail on every participating rank (including EP1):
        // final local-backward tail -> dense_grad_rs -> TP reduction segment (vote_gate)
        // -> rerun_vote -> ... -> loss_report.
        edge(
            final_bwd_tail,
            dense_rs,
            "final microbatch local-backward tail -> ordinary dense_grad_rs",
        )?;
        edge(
            dense_rs,
            vote_gate,
            "ordinary dense_grad_rs -> TP reduction compute segment",
        )?;
        edge(
            vote_gate,
            vote,
            "TP reduction compute segment -> rerun_vote",
        )?;
        edge(vote, norm_gate, "rerun_vote -> grad_norm_sum gate")?;
        edge(norm_gate, norm, "grad_norm_sum gate -> grad_norm_sum")?;

        let dense_ags = &update["dense_param_ag"];
        if name != "ep1_ga2" {
            let expert_ags = &update["expert_param_ag"];
            req(dense_ags.len() == 2, format!("{name}: dense_param_ag len"))?;
            req(
                expert_ags.len() == 2,
                format!("{name}: expert_param_ag len"),
            )?;
            let tail_seq = [
                norm,
                dense_ags[0],
                expert_ags[0],
                dense_ags[1],
                expert_ags[1],
                loss,
            ];
            for pair in tail_seq.windows(2) {
                let next_gate = preceding_compute(rank, pair[1])?;
                edge(
                    pair[0],
                    next_gate,
                    "optimizer tail -> next consuming compute gate",
                )?;
                edge(next_gate, pair[1], "optimizer tail gate -> collective")?;
            }
        } else {
            req(
                dense_ags.len() == 1,
                format!("{name}: ep1 dense_param_ag len"),
            )?;
            let dag_gate = preceding_compute(rank, dense_ags[0])?;
            edge(norm, dag_gate, "grad_norm_sum -> dense_param_ag gate")?;
            edge(
                dag_gate,
                dense_ags[0],
                "dense_param_ag gate -> dense_param_ag",
            )?;
            edge(
                dense_ags[0],
                loss_gate,
                "dense_param_ag -> loss_report gate",
            )?;
            edge(loss_gate, loss, "loss_report gate -> loss_report")?;
        }
    }

    // 5. Fork independence (per-rank host-local reachability) on Stream 1 and early Stream 2 RS.
    if matches!(
        name,
        "ga2" | "ga3" | "repeated_ga2" | "seeded_ga2" | "zero_compute"
    ) {
        let rr0 = &rank_reaches[0];
        let mut s1_fork_independent = 0_usize;
        let mut s2_rs_fork_independent = 0_usize;
        for (idx, op) in ops.iter().enumerate() {
            if !matches!(op.kind, OperationKind::Collective(_)) || !groups[op.group].contains(&0) {
                continue;
            }
            if let Some(next_comp) = ((idx + 1)..ops.len()).find(|&j| {
                ops[j].stream == 0
                    && matches!(ops[j].kind, OperationKind::Compute { .. })
                    && groups[ops[j].group].contains(&0)
            }) {
                if !rr0.reaches(idx, next_comp) {
                    if op.stream == 1 {
                        s1_fork_independent += 1;
                    } else if op.stream == 2 {
                        s2_rs_fork_independent += 1;
                    }
                }
            }
        }
        req(
            s1_fork_independent > 0,
            format!("{name}: no fork-independent Stream-1 model comm before next compute"),
        )?;
        req(
            s2_rs_fork_independent > 0,
            format!(
                "{name}: early expert_grad_rs on Stream 2 is not fork-independent from remaining backward compute"
            ),
        )?;
    }

    // 6. Required join (per-rank host-local reachability): every op reaches its rank's terminal op.
    let last_world_or_dp: Vec<usize> = (0..world)
        .filter_map(|r| {
            let host = r as u64;
            (0..ops.len())
                .rev()
                .find(|&i| groups[ops[i].group].contains(&host))
        })
        .collect();
    for (idx, op) in ops.iter().enumerate() {
        for &host in &groups[op.group] {
            let rank = host as usize;
            let terminal = last_world_or_dp[rank];
            req(
                rank_reaches[rank].reaches(idx, terminal),
                format!(
                    "{name}: op {idx} on host {host} does not join before terminal op {terminal} in host-local DAG"
                ),
            )?;
        }
    }
    Ok(())
}

#[cfg(feature = "test")]
#[test]
fn overlap_preserves_ledgers_and_satisfies_causal_partial_order_and_fork_independence() {
    use days::scenario::workload::OperationKind;

    type LedgerKey = (
        String,
        &'static str,
        Option<usize>,
        Option<usize>,
        &'static str,
        Option<String>,
        String,
        Vec<u32>,
        u64,
        u64,
        u64,
        u32,
    );

    let ledger = |inspection: &days::workload::template::Inspection| -> BTreeMap<LedgerKey, usize> {
        let mut counts = BTreeMap::new();
        for r in &inspection.rows {
            let key = (
                r.label.clone(),
                r.phase,
                r.microbatch,
                r.layer_id,
                r.dtype,
                r.reduction.clone(),
                format!("{:?}", r.algorithm),
                r.group.clone(),
                r.raw_bytes,
                r.effective_bytes,
                r.message_bytes,
                r.channels,
            );
            *counts.entry(key).or_default() += 1;
        }
        counts
    };

    let base = step_time_fixture(Some("overlap"));
    for (name, text) in [
        ("ga1", base.replace("global_batch = 8", "global_batch = 4")),
        ("ga2", base.clone()),
        ("ga3", base.replace("global_batch = 8", "global_batch = 12")),
        (
            "repeated_ga2",
            base.replace(
                "{ first = 1, count = 2, kind = \"moe\" },",
                "{ first = 1, count = 2, kind = \"moe\", repeat = 2 },",
            ),
        ),
        (
            "seeded_ga2",
            base.replace(
                "compute_ns = 20_000",
                "compute_ns = 20_000\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 7, zipf = 1 }",
            ),
        ),
        (
            "ep1_ga2",
            base.replace("parallelism = { tp = 2, ep = 2, pp = 1, dp = 4 }", "parallelism = { tp = 2, ep = 1, pp = 1, dp = 4 }")
                .replace("routed_expert_parameters = 1_048_576", "routed_expert_parameters = 524_288"),
        ),
        (
            "zero_compute",
            base.replace("compute_ns = 20_000", "compute_ns = 0"),
        ),
    ] {
        let serial_text = text.replace("schedule = \"overlap\"", "schedule = \"serial\"");
        let serial = days::workload::template::inspect(&serial_text).expect("serial inspect");
        let overlap = days::workload::template::inspect(&text).expect("overlap inspect");

        // 1. Exact multiset ledger equality per group, microbatch, visit and direction.
        assert_eq!(
            ledger(&overlap),
            ledger(&serial),
            "{name}: logical collective ledger differs"
        );

        // 2. Exact seeded matrix identity & transposes preserved.
        let seeded_of = |w: &days::scenario::workload::Workload| {
            let mut m = BTreeMap::new();
            for op in &w.operations {
                if let OperationKind::Collective(c) = &op.kind {
                    if let Some(s) = c.seeded {
                        *m.entry((s.matrix, s.group, s.transpose, s.bytes_per_copy))
                            .or_insert(0_usize) += 1;
                    }
                }
            }
            m
        };
        assert_eq!(
            seeded_of(&overlap.workload),
            seeded_of(&serial.workload),
            "{name}: seeded matrix multiset differs"
        );

        let ga_count = match name {
            "ga1" => 1_usize,
            "ga3" => 3_usize,
            _ => 2_usize,
        };
        check_overlap_causality(name, &overlap, ga_count)
            .unwrap_or_else(|e| panic!("{e}"));
    }
}

#[cfg(feature = "test")]
#[test]
fn causality_verifier_rejects_missing_probability_to_expert_compute_edge() {
    use days::scenario::workload::OperationKind;

    let mut overlap = days::workload::template::inspect(&step_time_fixture(Some("overlap")))
        .expect("ga2 inspect");
    check_overlap_causality("ga2", &overlap, 2).expect("unmutated ga2 must pass causality");

    let wire_rows: Vec<_> = overlap.rows.iter().filter(|r| r.stream > 0).collect();
    let wire_ops: Vec<usize> = overlap
        .workload
        .operations
        .iter()
        .enumerate()
        .filter_map(|(i, op)| matches!(op.kind, OperationKind::Collective(_)).then_some(i))
        .collect();
    let find_first = |phase: &str, label: &str| {
        wire_rows
            .iter()
            .zip(&wire_ops)
            .find_map(|(r, &id)| {
                (r.phase == phase && r.label == label && r.group.contains(&0)).then_some(id)
            })
            .unwrap()
    };
    let gate_of = |ops: &[days::scenario::workload::Operation], groups: &[Vec<u64>], op: usize| {
        ops[op]
            .after
            .iter()
            .copied()
            .find(|&p| {
                ops[p].stream == 0
                    && matches!(ops[p].kind, OperationKind::Compute { .. })
                    && groups[ops[p].group].contains(&0)
            })
            .unwrap()
    };

    // Exact reviewer M2 mutation: remove rank-0/2 probability op 9 from expert compute op 13.
    let prob_op = find_first("fwd", "router_probs_ep");
    let comb_op = find_first("fwd", "combine");
    let expert_compute = gate_of(
        &overlap.workload.operations,
        &overlap.workload.groups,
        comb_op,
    );
    assert_eq!(prob_op, 9, "expected reviewer's probability op 9");
    assert_eq!(
        expert_compute, 13,
        "expected reviewer's expert compute op 13"
    );
    assert_eq!(
        overlap.workload.groups[overlap.workload.operations[prob_op].group],
        vec![0, 2]
    );
    assert!(
        overlap.workload.operations[expert_compute]
            .after
            .contains(&prob_op)
    );

    let saved = overlap.workload.operations[expert_compute].after.clone();
    overlap.workload.operations[expert_compute]
        .after
        .retain(|&p| p != prob_op);
    assert!(
        check_overlap_causality("ga2", &overlap, 2).is_err(),
        "causality verifier passed after removing probability op {prob_op} from expert compute op {expert_compute}"
    );
    overlap.workload.operations[expert_compute].after = saved;

    // Also reject removing dense_grad_rs from the TP-reduction compute gate (H1 regression).
    let dense_rs = find_first("update", "dense_grad_rs");
    let vote = find_first("update", "rerun_vote");
    let tp_gate = gate_of(&overlap.workload.operations, &overlap.workload.groups, vote);
    let saved_tp = overlap.workload.operations[tp_gate].after.clone();
    overlap.workload.operations[tp_gate]
        .after
        .retain(|&p| p != dense_rs);
    assert!(
        check_overlap_causality("ga2", &overlap, 2).is_err(),
        "causality verifier passed after removing dense_grad_rs op {dense_rs} from TP gate op {tp_gate}"
    );
    overlap.workload.operations[tp_gate].after = saved_tp;

    // Also reject removing backward combine adjoint from backward expert compute.
    let bwd_comb = find_first("ig", "combine");
    let bwd_probs = find_first("ig", "router_probs_ep");
    let bwd_expert = gate_of(
        &overlap.workload.operations,
        &overlap.workload.groups,
        bwd_probs,
    );
    let saved_bwd = overlap.workload.operations[bwd_expert].after.clone();
    overlap.workload.operations[bwd_expert]
        .after
        .retain(|&p| p != bwd_comb);
    assert!(
        check_overlap_causality("ga2", &overlap, 2).is_err(),
        "causality verifier passed after removing backward combine op {bwd_comb} from backward expert compute op {bwd_expert}"
    );
    overlap.workload.operations[bwd_expert].after = saved_bwd;

    // Reviewer Fix-round-2 negative control (a): remove B0's last dispatch (op 86, ranks [5, 7])
    // from B0's dense/embedding backward tail compute (op 92).
    let b0_last_disp_r5 = wire_rows
        .iter()
        .zip(&wire_ops)
        .filter_map(|(r, &id)| {
            (r.microbatch == Some(0)
                && r.phase == "ig"
                && r.label == "dispatch"
                && r.group.contains(&5))
            .then_some(id)
        })
        .next_back()
        .unwrap();
    let b0_tail_op = 92_usize;
    assert_eq!(
        b0_last_disp_r5, 86,
        "expected reviewer's B0 last dispatch op 86"
    );
    assert_eq!(
        overlap.workload.groups[overlap.workload.operations[b0_last_disp_r5].group],
        vec![5, 7]
    );
    assert!(
        matches!(
            overlap.workload.operations[b0_tail_op].kind,
            OperationKind::Compute { .. }
        ) && overlap.workload.operations[b0_tail_op]
            .after
            .contains(&b0_last_disp_r5),
        "expected B0 dense/embedding tail op {b0_tail_op} to wait on op {b0_last_disp_r5}"
    );
    let saved_b0_tail = overlap.workload.operations[b0_tail_op].after.clone();
    overlap.workload.operations[b0_tail_op]
        .after
        .retain(|&p| p != b0_last_disp_r5);
    let err_a = check_overlap_causality("ga2", &overlap, 2).expect_err(
        "causality verifier passed after removing B0 last dispatch op 86 from B0 dense/embedding tail op 92",
    );
    assert!(
        err_a.contains("rank 5") && err_a.contains("86 -> 92"),
        "unexpected diagnostic for B0 tail mutation: {err_a}"
    );
    overlap.workload.operations[b0_tail_op].after = saved_b0_tail;

    // Reviewer Fix-round-2 negative control (b): move ordinary dense_grad_rs (op 139) compute
    // prerequisite from B1's final local-backward tail (op 138) to the earlier expert-ready
    // gate (op 133).
    let expert_rs = find_first("update", "expert_grad_rs");
    let expert_rs_gate = gate_of(
        &overlap.workload.operations,
        &overlap.workload.groups,
        expert_rs,
    );
    let dense_rs_gate = gate_of(
        &overlap.workload.operations,
        &overlap.workload.groups,
        dense_rs,
    );
    assert_eq!(dense_rs, 139, "expected reviewer's ordinary RS op 139");
    assert_eq!(
        dense_rs_gate, 138,
        "expected reviewer's final backward tail op 138"
    );
    assert_eq!(
        expert_rs_gate, 133,
        "expected reviewer's expert-ready gate op 133"
    );
    let saved_dense_rs = overlap.workload.operations[dense_rs].after.clone();
    for p in &mut overlap.workload.operations[dense_rs].after {
        if *p == dense_rs_gate {
            *p = expert_rs_gate;
        }
    }
    let err_b = check_overlap_causality("ga2", &overlap, 2).expect_err(
        "causality verifier passed after moving dense_grad_rs op 139 compute prerequisite from 138 to 133",
    );
    assert!(
        err_b.contains("rank 0") && err_b.contains("138 -> 139"),
        "unexpected diagnostic for ordinary RS readiness mutation: {err_b}"
    );
    overlap.workload.operations[dense_rs].after = saved_dense_rs;
}

#[cfg(feature = "test")]
#[test]
fn overlap_stock_device_width_bounds_observed_active_stage_peaks() {
    let base = step_time_fixture(Some("overlap"));
    let cases = [
        ("uniform_ga2", base.clone()),
        (
            "seeded_ga2",
            base.replace(
                "compute_ns = 20_000",
                "compute_ns = 20_000\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 7, zipf = 1 }",
            ),
        ),
    ];
    for (label, text) in cases {
        let image = compile_text_validated(&text, Backend::Scalar);
        let widths = days_executor::stage_widths_for_testing(&image);
        assert_eq!(widths.len(), image.host_states.len());

        let full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        assert!(all_stages_finished(&full) && full.pending_events.is_empty());

        // Every distinct timestamp where at least one stage becomes active and remains
        // unfinished (plus t = 0 for initially active stages). A stage with
        // `after_status == Finished` on activation contributes 0 to the active set at `t + 1`,
        // so filtering on `after_status != Finished` is exact while skipping single-packet
        // instantaneous completions. Querying Scalar's exclusive horizon at `t + 1` counts
        // active stages immediately AFTER every activation boundary, with zero subsampling.
        let mut activation_times: Vec<u64> = vec![0];
        for rec in &full
            .diagnostics
            .as_ref()
            .expect("Full mode retains diagnostics")
            .mechanism_transitions
        {
            if let MechanismTransitionRecord::Collective(c) = rec {
                if c.activated && c.after_status != GeneratorStatus::Finished {
                    activation_times.push(c.key.time_ns);
                }
            }
        }
        activation_times.sort_unstable();
        activation_times.dedup();

        let mut peaks = vec![0_usize; widths.len()];
        let mut first_peak_horizon = vec![0_u64; widths.len()];
        for &time in &activation_times {
            let horizon = time.saturating_add(1);
            let state =
                run_scalar_with_observations(&image, Some(horizon), ObservationMode::Summary)
                    .unwrap();
            for (host_idx, host) in state.host_states.iter().enumerate() {
                let active = host
                    .generators_with_stages()
                    .filter(|(g, s)| {
                        s.is_some_and(|st| st.activated)
                            && g.next_emission.status != GeneratorStatus::Finished
                    })
                    .count();
                if active > peaks[host_idx] {
                    peaks[host_idx] = active;
                    first_peak_horizon[host_idx] = horizon;
                }
                assert!(
                    active <= widths[host_idx],
                    "{label} host {host_idx} at horizon {horizon} ns: active {active} > width {}",
                    widths[host_idx]
                );
            }
        }
        println!(
            "record=overlap_width label={label} activation_boundaries={} widths={widths:?} peaks={peaks:?} first_peak_horizon_ns={first_peak_horizon:?}",
            activation_times.len()
        );
        assert!(
            peaks.iter().all(|&p| p >= 3),
            "{label}: expected every rank to observe concurrent active-stage peak >= 3 (stock widths={widths:?}), got peaks={peaks:?}"
        );
    }
}

#[test]
fn overlap_validates_deepseek_like_design_example() {
    // Small DeepSeek-like GA1 layout (dense prefix + MoE body, uniform routing).
    let text = step_time_fixture(Some("overlap"))
        .replace(
            "layers = [\n  { first = 0, count = 1, kind = \"dense\" },\n  { first = 1, count = 2, kind = \"moe\" },\n]",
            "layers = [\n  { first = 0, count = 3, kind = \"dense\" },\n  { first = 3, count = 4, kind = \"moe\" },\n]",
        )
        .replace("global_batch = 8", "global_batch = 4")
        .replace("compute_ns = 20_000", "compute_ns = 1");
    let img = compile_text_validated(&text, Backend::Scalar);
    let scalar = run_scalar_with_observations(&img, None, ObservationMode::Summary).unwrap();
    assert!(all_stages_finished(&scalar) && scalar.pending_events.is_empty());
}

#[test]
#[ignore = "opt-in datacenter scale gate: Qwen-like 1,024-rank overlap lowering and validation"]
fn overlap_validates_qwen_1024_datacenter_config() {
    let text = with_schedule(&repo_fixture("configs/p19/qwen3.toml"), Some("overlap"));
    let img = compile_text_validated(&text, Backend::Scalar);
    let streams: BTreeSet<u32> = img.stage_streams.iter().map(|s| s.stream).collect();
    assert_eq!(streams, BTreeSet::from([1, 2]));
    println!(
        "record=qwen_overlap flows={} stage_streams={}",
        img.flows.len(),
        img.stage_streams.len()
    );
}

#[test]
#[ignore = "opt-in datacenter scale gate: Inkling 1,024-rank overlap lowering and validation"]
fn overlap_validates_inkling_1024_datacenter_config() {
    let text = with_schedule(
        &repo_fixture("configs/p19/inkling-datacenter.toml"),
        Some("overlap"),
    );
    let img = compile_text_validated(&text, Backend::Scalar);
    let streams: BTreeSet<u32> = img.stage_streams.iter().map(|s| s.stream).collect();
    assert_eq!(streams, BTreeSet::from([1, 2]));
    println!(
        "record=inkling_overlap flows={} stage_streams={}",
        img.flows.len(),
        img.stage_streams.len()
    );
}
