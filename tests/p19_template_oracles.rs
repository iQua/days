//! Compare the ordered native serial planner to the independently parsed P16 traces.
//! Run the native side with --features test. The external flagship uses DAYS_AICB_FLAGSHIP.

#[path = "support/p19_template.rs"]
mod fixture;

use std::collections::BTreeSet;

use days::scenario::workload::{Algorithm as IrAlgorithm, OperationKind};
use days::workload::aicb::{
    self, Algorithm, Column, Fidelity, GroupKind, Groups, Plan, PlanOptions, PreparedScenario,
    PropagationBounds, Trace,
};

struct Oracle {
    trace: Trace,
    groups: Groups,
    plan: Plan,
    prepared: PreparedScenario,
}

fn oracle(name: &str) -> Oracle {
    let (trace, prepared) = fixture::reference(name);
    let config: toml::Table = toml::from_str(&prepared.text).unwrap();
    let rail = &config["topology"]["spectrum_x"];
    let integer = |field: &str| u64::try_from(rail[field].as_integer().unwrap()).unwrap();
    let groups = aicb::form_groups(
        &trace.header,
        Fidelity::Megatron,
        integer("gpus_per_server") as u32,
    )
    .unwrap();
    let plan = aicb::plan_schedule(
        &trace,
        &groups,
        &PlanOptions {
            fidelity: Fidelity::Megatron,
            expert_routing: prepared.manifest.expert_routing,
            mtu_bytes: prepared.manifest.mtu_bytes,
            gpu_type: rail["gpu_type"].as_str().unwrap().into(),
            simai_env: None,
        },
        &PropagationBounds {
            link_delay_ns: integer("link_delay_ns"),
            nic_rate_bps: integer("nic_rate_bps"),
            nvlink_delay_ns: integer("nvlink_delay_ns"),
        },
    )
    .unwrap();
    Oracle {
        trace,
        groups,
        plan,
        prepared,
    }
}

fn check_prologue(o: &Oracle) {
    let h = o.trace.header;
    let l = u64::from(h.vpp);
    let (hidden, width, experts, seq, vocab): (u64, u64, u64, u64, u64) = match h.all_gpus {
        32 => (128, 256, 16, 128, 1024),
        128 | 1024 => (2048, 768, 128, 4096, 151936),
        _ => unreachable!(),
    };
    let tp = u64::from(h.tp);
    let ep = u64::from(h.ep);
    let padded_vocab = vocab.next_multiple_of(128 * tp);
    // Independent pinned mock counts: five vocab shards, replicated position table,
    // four sharded attention projections, two replicated norms, two expert projections.
    let shared =
        5 * padded_vocab * hidden / tp + seq * hidden + l * (4 * hidden * hidden / tp + 2 * hidden);
    let routed = 2 * l * hidden * width * experts / (tp * ep);
    let expected = [
        (
            "grad_norm",
            Column::Forward,
            GroupKind::Tp,
            Algorithm::AllGather,
            2 * (shared + routed),
        ),
        (
            "grad_norm",
            Column::WeightGradient,
            GroupKind::Dp,
            Algorithm::ReduceScatter,
            4 * (shared + routed),
        ),
        (
            "moe_grad_norm1",
            Column::WeightGradient,
            GroupKind::DpEp,
            Algorithm::AllGather,
            2 * routed,
        ),
        (
            "moe_grad_norm2",
            Column::WeightGradient,
            GroupKind::DpEp,
            Algorithm::ReduceScatter,
            4 * routed,
        ),
    ];
    let actual: Vec<_> = o
        .plan
        .ops
        .iter()
        .filter(|op| op.record < 3)
        .map(|op| {
            let record = &o.trace.records[op.record];
            assert_eq!(op.total_bytes, record.column(op.column).size_bytes);
            (
                record.name.as_str(),
                op.column,
                op.group,
                op.algorithm,
                op.total_bytes,
            )
        })
        .collect();
    assert_eq!(actual, expected);
    // Acceptance B: the generator dimensions predict the raw trace rows independently of
    // both lowerings. The native equality tests then tie these values to each actual visit.
    let top_k = if h.all_gpus == 32 { 2 } else { 8 };
    let activation = 2 * seq * hidden; // one sequence per microbatch
    for record in &o.trace.records {
        for col in [Column::Forward, Column::InputGradient] {
            let entry = record.column(col);
            let Some(comm) = entry.comm else { continue };
            let bytes = match record.name.as_str() {
                "attention_column" | "attention_row" | "final_column" => activation,
                "embedding_norm" => 2 * vocab * hidden,
                "cross_entropy1" | "cross_entropy2" | "cross_entropy3" => 4 * seq,
                "mlp_moelayer" if comm.algorithm == Algorithm::AllToAll => activation * top_k / tp,
                "mlp_moelayer" if record.input_gradient.comm.is_some() => activation * top_k,
                "mlp_moelayer" => 2 * ep * experts * tp,
                _ => continue,
            };
            assert_eq!(
                entry.size_bytes, bytes,
                "line {} {:?} {}",
                record.line, col, record.name
            );
        }
    }
    let metadata: Vec<_> = o
        .plan
        .ops
        .iter()
        .filter(|op| {
            op.record > 0
                && o.trace.records[op.record - 1].name == "attention_row"
                && o.trace.records[op.record].name == "mlp_moelayer"
        })
        .collect();
    assert_eq!(metadata.len(), (h.vpp * h.ga) as usize);
    for op in metadata {
        let raw = 2 * experts * ep * tp;
        assert_eq!(o.trace.records[op.record].forward.size_bytes, raw);
        assert_eq!(
            (op.column, op.algorithm, op.group),
            (Column::Forward, Algorithm::AllGather, GroupKind::Tp)
        );
        assert!(op.single_server());
        assert_eq!(
            (op.total_bytes, op.channels, op.message_bytes),
            (raw.max(4096), h.tp, raw.max(4096) / (tp * tp))
        );
    }
}

fn check_both_dense_stages(o: &Oracle) {
    let h = o.trace.header;
    assert_eq!(h.pp, 2);
    let stride = u64::from(h.all_gpus / h.pp);
    let mut transfers = Vec::new();
    for op in &o.prepared.workload.operations {
        let OperationKind::Collective(coll) = &op.kind else {
            continue;
        };
        if coll.algorithm == IrAlgorithm::SendRecv {
            assert_eq!(coll.bytes, h.pp_comm_bytes);
            let [src, dst] = o.prepared.workload.groups[op.group][..] else {
                panic!("PP needs exactly two ranks")
            };
            transfers.push((src, dst));
        }
    }
    let expected: BTreeSet<_> = (0..stride)
        .flat_map(|r| [(r, r + stride), (r + stride, r)])
        .collect();
    assert_eq!(transfers.len(), expected.len());
    assert_eq!(transfers.into_iter().collect::<BTreeSet<_>>(), expected);
    for tp_group in o.groups.tp.groups() {
        assert_eq!(tp_group.len(), h.tp as usize);
        assert!(
            tp_group
                .iter()
                .all(|r| u64::from(*r) / stride == u64::from(tp_group[0]) / stride)
        );
    }
    let body: Vec<_> = o
        .plan
        .ops
        .iter()
        .filter(|op| {
            ["attention_column", "attention_row", "mlp_column", "mlp_row"]
                .contains(&o.trace.records[op.record].name.as_str())
        })
        .collect();
    assert_eq!(body.len(), (4 * h.vpp) as usize);
    for op in body {
        assert_eq!(op.column, Column::Forward);
        assert_eq!(op.group, GroupKind::Tp);
        assert!(op.single_server());
        assert_eq!(
            op.total_bytes,
            if h.all_gpus == 32 { 65_536 } else { 41_943_040 }
        );
    }
}

#[test]
fn the_committed_oracles_pin_both_dense_stages_and_both_moe_gradient_buckets() {
    for name in ["reduced-dense-megatron.toml", "b4-megatron.toml"] {
        check_both_dense_stages(&oracle(name));
    }
    for name in ["reduced-moe-simai.toml", "smoke-simai.toml"] {
        check_prologue(&oracle(name));
    }
}

#[test]
#[ignore = "set DAYS_AICB_FLAGSHIP to the pinned 1024-rank GA2 trace"]
fn independent_mock_counts_also_match_the_flagship_prologue() {
    check_prologue(&oracle("flagship-simai.toml"));
}

/// Even the non-instrumented public path must contain the joint count gather on this rail.
/// This checks the native 2 KiB record actually reaches the compiled image.
#[test]
fn the_reduced_native_metadata_gather_survives_lowering() {
    use days_executor::{CollectiveAlgorithm, StageRole};
    let text = fixture::scenario("reduced-moe-simai.toml", &fixture::moe_template("reduced"));
    let temporary = tempfile::tempdir().unwrap();
    let path = temporary.path().join("template.toml");
    std::fs::write(&path, text).unwrap();
    let image = days::scenario::compile_config(&path).expect("native scenario must compile");
    let ids: BTreeSet<_> = image.host_states[0]
        .stages
        .iter()
        .flatten()
        .filter_map(|stage| {
            let StageRole::Collective(identity) = stage.role else {
                return None;
            };
            (identity.algorithm == CollectiveAlgorithm::AllGather
                && identity.group_size == 16
                && identity.declared_total_bytes == 2048)
                .then_some(identity.collective_id)
        })
        .collect();
    assert_eq!(ids.len(), 2, "one forward gather per MoE application");
}

#[cfg(feature = "test")]
mod native {
    use super::*;
    use days::scenario::workload::Workload;
    use days::workload::aicb::ExpertRouting;

    const MOE: [&str; 7] = [
        "attention_column",
        "attention_row",
        "token_counts",
        "dispatch",
        "expert_column",
        "expert_row",
        "combine",
    ];
    const DENSE: [&str; 4] = ["attention_column", "attention_row", "mlp_column", "mlp_row"];

    #[derive(Clone, Copy)]
    struct Visit {
        batch: usize,
        layer: Option<usize>,
        label: &'static str,
    }

    // Use actual record boundaries rather than the expected number of operations to identify
    // each visit. The trace carries five identical 'mlp_moelayer' names with different columns.
    fn visits(trace: &Trace) -> Vec<Option<Visit>> {
        let mut visits = vec![None; trace.records.len()];
        let mut batch = 0;
        for (start, record) in trace.records.iter().enumerate() {
            if record.name != "embedding_layer" {
                continue;
            }
            let mut index = start + 1;
            for layer in 0..trace.header.vpp as usize {
                let labels: &[&str] = if trace.header.ep == 1 { &DENSE } else { &MOE };
                for (step, label) in labels.iter().enumerate() {
                    let expected_name = if trace.header.ep > 1 && step >= 2 {
                        "mlp_moelayer"
                    } else {
                        label
                    };
                    assert_eq!(trace.records[index].name, expected_name);
                    visits[index] = Some(Visit {
                        batch,
                        layer: Some(layer),
                        label,
                    });
                    index += 1;
                }
            }
            for label in ["final_column", "embedding_norm"] {
                assert_eq!(trace.records[index].name, label);
                visits[index] = Some(Visit {
                    batch,
                    layer: None,
                    label,
                });
                index += 1;
            }
            batch += 1;
        }
        assert_eq!(batch, trace.header.ga as usize);
        visits
    }

    fn ir_algorithm(algorithm: Algorithm) -> IrAlgorithm {
        match algorithm {
            Algorithm::AllGather => IrAlgorithm::AllGather,
            Algorithm::AllReduce => IrAlgorithm::AllReduce,
            Algorithm::ReduceScatter => IrAlgorithm::ReduceScatter,
            Algorithm::AllToAll => IrAlgorithm::AllToAll,
        }
    }

    fn routed_template(case: &str, routing: ExpertRouting) -> String {
        let mut template = fixture::moe_template(case);
        if let ExpertRouting::Imbalanced(p) = routing {
            use std::fmt::Write;
            writeln!(
                template,
                "expert_routing = \"imbalanced\"\nimbalanced = {{ seed = {}, zipf = {} }}",
                p.seed, p.zipf
            )
            .unwrap();
        }
        template
    }

    fn compare(name: &str, case: &str, is_moe: bool) {
        let o = oracle(name);
        let input = if is_moe {
            routed_template(case, o.prepared.manifest.expert_routing)
        } else {
            fixture::dense_template(case)
        };
        let native = fixture::inspect(&fixture::scenario(name, &input));
        let visits = visits(&o.trace);
        assert_eq!(o.plan.stages.len(), if is_moe { 1 } else { 2 });
        for stage in 0..o.plan.stages.len() {
            compare_stage(&o, &native, &visits, stage);
        }
    }

    fn compare_stage(
        o: &Oracle,
        native: &days::workload::template::Inspection,
        visits: &[Option<Visit>],
        stage: usize,
    ) {
        let h = o.trace.header;
        // In Megatron placement each PP stage owns a contiguous block of ranks. Compare only
        // that block of native TP instances to the chain actually issued by this AICB stage.
        let receipts = fixture::dispatch_receipts(&o.prepared.workload, h.all_gpus as usize);
        let in_stage = |group: &[u32]| group[0] / o.groups.stage_ranks() == stage as u32;
        let mut rows = native.rows.iter().filter(|r| {
            in_stage(&r.group)
                && !["router_probs_ep", "router_probs_tp"].contains(&r.label.as_str())
                && (r.layer_id.is_some()
                    || ["final_column", "embedding_norm"].contains(&r.label.as_str()))
        });
        // Stable grouping by microbatch changes only the PP1 interleaving. Within each
        // microbatch keep the order from this actual AICB stage (including its reverse pass).
        let mut issued = Vec::new();
        for item in &o.plan.stages[stage].items {
            if let aicb::ChainItem::Collective(id) = *item {
                let op = &o.plan.ops[id];
                if let Some(visit) = visits[op.record] {
                    issued.push((visit, op));
                }
            }
        }
        issued.sort_by_key(|(visit, _)| visit.batch);
        for (visit, op) in issued {
            let entry = o.trace.records[op.record].column(op.column);
            let mut family: Vec<&[u32]> = o.groups.family(op.group).groups().collect();
            let ranks: Vec<u32>;
            let (raw, effective, channels, message) = if visit.label == "token_counts" {
                ranks = (0..h.all_gpus).collect();
                let joint = h.tp * h.ep;
                family = ranks.chunks_exact(joint as usize).collect();
                let experts = if h.all_gpus == 32 { 16 } else { 128 };
                let raw = 8 * experts * u64::from(joint);
                (raw, raw, 8, raw / u64::from(joint) / 8)
            } else {
                (
                    entry.size_bytes,
                    op.total_bytes,
                    op.channels,
                    op.message_bytes,
                )
            };
            let mut remaining: BTreeSet<&[u32]> =
                family.into_iter().filter(|group| in_stage(group)).collect();
            for _ in 0..remaining.len() {
                let row = rows.next().expect("missing native operation");
                assert_eq!(
                    (row.microbatch, row.layer_id, row.label.as_str()),
                    (Some(visit.batch), visit.layer, visit.label),
                    "pipeline stage {stage}, AICB record {}",
                    op.record
                );
                assert!(
                    remaining.remove(row.group.as_slice()),
                    "unexpected or duplicate ordered rank membership for {}",
                    row.label
                );
                let direction = match op.column {
                    Column::Forward => "fwd",
                    Column::InputGradient => "ig",
                    Column::WeightGradient => "wg",
                };
                assert_eq!(row.phase, direction);
                assert_eq!(row.stream, 0);
                assert_eq!(row.algorithm, ir_algorithm(op.algorithm));
                let matrix = (visit.batch * h.vpp as usize + visit.layer.unwrap_or(0)) as u64;
                if let Some(dispatch) = receipts
                    .get(&matrix)
                    .filter(|_| matches!(visit.label, "expert_column" | "expert_row"))
                {
                    let bytes = row
                        .group
                        .iter()
                        .map(|&rank| dispatch.copies[rank as usize] * dispatch.bytes_per_copy)
                        .sum();
                    assert_eq!(
                        (row.raw_bytes, row.effective_bytes, row.channels),
                        (bytes, bytes, channels),
                        "expert TP size follows this group's actual dispatch on both adjoints"
                    );
                } else {
                    assert_eq!(
                        (
                            row.raw_bytes,
                            row.effective_bytes,
                            row.channels,
                            row.message_bytes
                        ),
                        (raw, effective, channels, message)
                    );
                }
                assert_eq!(row.compute_ns, entry.compute_ns);
                assert_eq!(
                    row.process_time_ns,
                    o.trace.records[op.record].process_time_ns
                );
            }
            assert!(remaining.is_empty());
        }
        assert!(
            rows.next().is_none(),
            "unexpected native application operation on pipeline stage {stage}"
        );
    }

    // Each named boundary has its own test (including the external flagship). Share just the
    // source- and native-row comparison, keeping the independently derived byte pins explicit.
    #[derive(Clone, Copy)]
    enum Boundary {
        TokenCounts,
        DenseRs,
        ParameterAg,
        ExpertBuckets,
        TaggedTpSum,
    }

    fn boundary(case: &str, name: &str, boundary: Boundary) {
        let o = oracle(name);
        let input = fixture::moe_template(case);
        let native = fixture::inspect(&fixture::scenario(name, &input));
        let h = o.trace.header;
        let (dense, expert, mock_dense, mock_expert, tp_sum) = match case {
            "reduced" => (410_112_u64, 131_072_u64, 410_112_u64, 131_072_u64, 512_u64),
            "smoke" => (887_668_736, 75_497_472, 887_668_736, 75_497_472, 49_152),
            "flagship" => (
                776_943_616,
                452_984_832,
                1_189_806_080,
                301_989_888,
                12_793_856,
            ),
            _ => unreachable!(),
        };

        let original = |name: &str, col, group, algo, bytes| {
            let matches: Vec<_> = o
                .plan
                .ops
                .iter()
                .filter(|op| o.trace.records[op.record].name == name && op.column == col)
                .collect();
            let [op] = matches[..] else {
                panic!("expected one {name} {col:?}")
            };
            assert_eq!(o.trace.records[op.record].column(col).size_bytes, bytes);
            assert_eq!(
                (op.group, op.algorithm, op.total_bytes),
                (group, algo, bytes)
            );
        };
        let bucket = |label: &str, group, algorithm, bytes, dtype: &str| {
            let copies = if algorithm == IrAlgorithm::AllGather {
                2
            } else {
                1
            };
            let mut rows = native.rows.iter().filter(|r| r.label == label);
            for _ in 0..copies {
                for ranks in o.groups.family(group).groups() {
                    let row = rows
                        .next()
                        .unwrap_or_else(|| panic!("missing {label} group"));
                    assert_eq!(row.microbatch, None);
                    assert_eq!(row.dtype, dtype);
                    assert_eq!(
                        (row.algorithm, row.raw_bytes, row.effective_bytes),
                        (algorithm, bytes, bytes)
                    );
                    assert_eq!(row.group.as_slice(), ranks);
                }
            }
            assert!(rows.next().is_none(), "extra {label} group");
        };
        match boundary {
            Boundary::TokenCounts => {
                let experts = if h.all_gpus == 32 { 16 } else { 128 };
                let joint = h.tp * h.ep;
                let visits = h.ga * h.vpp;
                let raw_legacy = 2 * experts * u64::from(joint);
                let raw_native = 8 * experts * u64::from(joint);
                let ranks: Vec<_> = (0..h.all_gpus).collect();
                assert_eq!(
                    o.groups.tp.groups().collect::<Vec<_>>(),
                    ranks.chunks_exact(h.tp as usize).collect::<Vec<_>>()
                );
                let mut count = 0;
                for op in &o.plan.ops {
                    if op.record == 0
                        || o.trace.records[op.record - 1].name != "attention_row"
                        || o.trace.records[op.record].name != "mlp_moelayer"
                    {
                        continue;
                    }
                    assert_eq!(op.column, Column::Forward);
                    assert_eq!(
                        (op.group, op.algorithm, op.single_server()),
                        (GroupKind::Tp, Algorithm::AllGather, true)
                    );
                    assert_eq!(o.trace.records[op.record].forward.size_bytes, raw_legacy);
                    assert_eq!(
                        (op.total_bytes, op.message_bytes, op.channels),
                        (raw_legacy.max(4096), raw_legacy.max(4096) / 4, h.tp)
                    );
                    count += 1;
                }
                assert_eq!(count, visits);
                let mut memberships: BTreeSet<_> = (0..h.ga as usize)
                    .flat_map(|batch| {
                        let ranks = &ranks;
                        (0..h.vpp as usize).flat_map(move |layer| {
                            ranks
                                .chunks_exact(joint as usize)
                                .map(move |g| (batch, layer, g))
                        })
                    })
                    .collect();
                for row in native.rows.iter().filter(|r| r.label == "token_counts") {
                    assert!(memberships.remove(&(
                        row.microbatch.unwrap(),
                        row.layer_id.unwrap(),
                        row.group.as_slice()
                    )));
                    assert_eq!(row.algorithm, IrAlgorithm::AllGather);
                    assert_eq!(row.dtype, "int64");
                    assert_eq!(
                        (
                            row.raw_bytes,
                            row.effective_bytes,
                            row.channels,
                            row.message_bytes
                        ),
                        (raw_native, raw_native, 8, raw_native / u64::from(joint) / 8)
                    );
                }
                assert!(memberships.is_empty());
                check_edges(&native.workload, h);
                return;
            }
            Boundary::DenseRs => {
                original(
                    "grad_norm",
                    Column::WeightGradient,
                    GroupKind::Dp,
                    Algorithm::ReduceScatter,
                    4 * (mock_dense + mock_expert),
                );
                bucket(
                    "dense_grad_rs",
                    GroupKind::Dp,
                    IrAlgorithm::ReduceScatter,
                    4 * dense,
                    "fp32",
                );
            }
            Boundary::ParameterAg => {
                original(
                    "grad_norm",
                    Column::Forward,
                    GroupKind::Tp,
                    Algorithm::AllGather,
                    2 * (mock_dense + mock_expert),
                );
                bucket(
                    "dense_param_ag",
                    GroupKind::Dp,
                    IrAlgorithm::AllGather,
                    2 * dense,
                    "bf16",
                );
                assert!(!native.rows.iter().any(|r| r.microbatch.is_none()
                    && r.algorithm == IrAlgorithm::AllGather
                    && o.groups.tp.groups().any(|g| g == r.group)));
            }
            Boundary::ExpertBuckets => {
                original(
                    "moe_grad_norm1",
                    Column::WeightGradient,
                    GroupKind::DpEp,
                    Algorithm::AllGather,
                    2 * mock_expert,
                );
                original(
                    "moe_grad_norm2",
                    Column::WeightGradient,
                    GroupKind::DpEp,
                    Algorithm::ReduceScatter,
                    4 * mock_expert,
                );
                bucket(
                    "expert_grad_rs",
                    GroupKind::DpEp,
                    IrAlgorithm::ReduceScatter,
                    4 * expert,
                    "fp32",
                );
                bucket(
                    "expert_param_ag",
                    GroupKind::DpEp,
                    IrAlgorithm::AllGather,
                    2 * expert,
                    "bf16",
                );
            }
            Boundary::TaggedTpSum => {
                assert!(!o.plan.ops.iter().any(|op| op.record < 3
                    && op.group == GroupKind::Tp
                    && op.algorithm == Algorithm::AllReduce));
                bucket(
                    "tp_grad_sum",
                    GroupKind::Tp,
                    IrAlgorithm::AllReduce,
                    4 * tp_sum,
                    "fp32",
                );
                for row in native.rows.iter().filter(|r| r.label == "tp_grad_sum") {
                    assert_eq!(row.reduction.as_deref(), Some("sum"));
                }
            }
        }
        // All ranks must finish both gradients before the shared norm/update and both parameter
        // gathers must follow it. Scan each row once; large fixtures have many TP group rows.
        let mut state = vec![[None; 9]; h.all_gpus as usize];
        for (i, row) in native.rows.iter().enumerate() {
            let slot = match row.label.as_str() {
                "dense_grad_rs" => 1,
                "expert_grad_rs" => 2,
                "tp_grad_sum" => 3,
                "grad_norm_sum" => 4,
                "dense_param_ag" => 5,
                "expert_param_ag" => 6,
                _ if row.layer_id.is_some() && row.phase == "ig" => 0,
                _ => continue,
            };
            for &rank in &row.group {
                let stages = &mut state[rank as usize];
                let slot = if slot >= 5 && stages[slot].is_some() {
                    slot + 2
                } else {
                    slot
                };
                stages[slot] = Some(i);
            }
        }
        for sequence in state {
            let [
                last_ig,
                dense_rs,
                expert_rs,
                tp_sum,
                norm,
                dense_ag,
                expert_ag,
                dense_ag_again,
                expert_ag_again,
            ] = sequence.map(Option::unwrap);
            assert!(
                last_ig < dense_rs
                    && last_ig < expert_rs
                    && dense_rs < tp_sum
                    && expert_rs < tp_sum
            );
            assert!(tp_sum < norm && norm < dense_ag && dense_ag < expert_ag);
            assert!(expert_ag < dense_ag_again && dense_ag_again < expert_ag_again);
        }
    }

    macro_rules! boundary_tests {
        ($name:ident, $flagship:ident, $boundary:ident) => {
            #[test]
            fn $name() {
                boundary("reduced", "reduced-moe-simai.toml", Boundary::$boundary);
                boundary("smoke", "smoke-simai.toml", Boundary::$boundary);
            }

            #[test]
            #[ignore = "set DAYS_AICB_FLAGSHIP to the pinned 1024-rank GA2 trace"]
            fn $flagship() {
                boundary("flagship", "flagship-simai.toml", Boundary::$boundary);
            }
        };
    }

    boundary_tests!(
        joint_int64_count_gather_replaces_local_tp_gather,
        flagship_joint_int64_count_gather,
        TokenCounts
    );
    boundary_tests!(
        ordinary_dp_rs_excludes_routed_experts,
        flagship_ordinary_dp_rs,
        DenseRs
    );
    boundary_tests!(
        post_update_dp_param_ag_replaces_forward_tp_ag,
        flagship_post_update_dp_param_ag,
        ParameterAg
    );
    boundary_tests!(
        expert_dp_bucket_sizes_match_the_mock_and_gather_after_update,
        flagship_expert_dp_uses_real_checkpoint_buckets,
        ExpertBuckets
    );
    boundary_tests!(
        tagged_tp_gradient_sum_has_no_aicb_prologue_counterpart,
        flagship_tagged_tp_gradient_sum,
        TaggedTpSum
    );

    #[test]
    fn nonzero_tp_gradient_classes_use_separate_sum_and_avg_reductions() {
        let text = include_str!("../configs/p19/inkling-mini.toml");
        let config: toml::Table = toml::from_str(text).unwrap();
        let mut replicas = config["workload"]["template"]["tp_replicas"].clone();
        let sum = replicas["sum"].as_integer().unwrap() - 1024;
        replicas["sum"] = sum.into();
        replicas["average"] = 1024.into();
        let line = text
            .lines()
            .find(|line| line.starts_with("tp_replicas ="))
            .unwrap();
        let native = fixture::inspect(&text.replace(line, &format!("tp_replicas = {replicas}")));
        let actual: Vec<_> = native
            .rows
            .iter()
            .filter(|r| r.label == "tp_grad_sum" || r.label == "tp_grad_avg")
            .map(|r| {
                assert_eq!(r.algorithm, IrAlgorithm::AllReduce);
                assert_eq!(r.dtype, "fp32");
                assert_eq!(r.raw_bytes, r.effective_bytes);
                (
                    r.group.as_slice(),
                    r.label.as_str(),
                    r.reduction.as_deref(),
                    r.raw_bytes,
                )
            })
            .collect();
        let sum_bytes = 4 * u64::try_from(sum).unwrap();
        assert_eq!(
            actual,
            [
                (&[0, 1][..], "tp_grad_sum", Some("sum"), sum_bytes),
                (&[2, 3][..], "tp_grad_sum", Some("sum"), sum_bytes),
                (&[0, 1][..], "tp_grad_avg", Some("avg"), 4096),
                (&[2, 3][..], "tp_grad_avg", Some("avg"), 4096),
            ]
        );
    }

    // The joint count ring changes TP slot at every server boundary. EP payload pairs preserve
    // TP slot; if the sets intersect, common payload flows can inherit changed ECMP ordinals.
    fn check_edges(workload: &Workload, h: aicb::Header) {
        let mut count_edges = BTreeSet::new();
        let mut payload_edges = BTreeSet::new();
        let mut seen = BTreeSet::new();
        for op in &workload.operations {
            let OperationKind::Collective(coll) = &op.kind else {
                continue;
            };
            let g = &workload.groups[op.group];
            // Group ids can recur with other algorithms. Count and dispatch families have
            // different widths on these fixtures.
            if coll.algorithm == IrAlgorithm::AllGather
                && g.len() == (h.tp * h.ep) as usize
                && g[1] == g[0] + 1
            {
                if !seen.insert((op.group, true)) {
                    continue;
                }
                for channel in coll.channels.as_ref().expect("joint ring channels") {
                    for (&a, &b) in channel
                        .iter()
                        .zip(channel.iter().cycle().skip(1))
                        .take(g.len())
                    {
                        if a / 8 != b / 8 {
                            count_edges.insert((a, b));
                        }
                    }
                }
            } else if coll.algorithm == IrAlgorithm::AllToAll {
                assert_eq!(g.len(), h.ep as usize);
                if !seen.insert((op.group, false)) {
                    continue;
                }
                for &a in g {
                    for &b in g {
                        if a / 8 != b / 8 {
                            payload_edges.insert((a, b));
                        }
                    }
                }
            }
        }
        assert!(!count_edges.is_empty() && !payload_edges.is_empty());
        assert!(count_edges.is_disjoint(&payload_edges));
        assert!(count_edges.iter().all(|&(a, b)| a % 2 != b % 2));
        assert!(payload_edges.iter().all(|&(a, b)| a % 2 == b % 2));
    }

    #[test]
    fn pp1_finishes_each_microbatch_before_the_next_while_aicb_reverses_all_forwards() {
        let name = "smoke-simai.toml";
        let o = oracle(name);
        let visits = visits(&o.trace);
        let mut source = Vec::new();
        for item in &o.plan.stages[0].items {
            if let aicb::ChainItem::Collective(id) = *item {
                let op = &o.plan.ops[id];
                if let Some(visit) = visits[op.record] {
                    source.push((visit.batch, op.column));
                }
            }
        }
        source.dedup();
        use Column::{Forward as F, InputGradient as B};
        assert_eq!(source, [(0, F), (1, F), (1, B), (0, B)]);

        let native = fixture::inspect(&fixture::scenario(name, &fixture::moe_template("smoke")));
        for rank in 0..o.groups.world {
            let mut issued: Vec<_> = native
                .rows
                .iter()
                .filter(|r| r.group.contains(&rank))
                .filter_map(|r| Some((r.microbatch?, r.phase)))
                .collect();
            issued.dedup();
            assert_eq!(issued, [(0, "fwd"), (0, "ig"), (1, "fwd"), (1, "ig")]);
        }
    }

    fn check_router_probs(name: &str, case: &str, per_ep: u64, per_tp: u64) {
        let o = oracle(name);
        let visits = visits(&o.trace);
        let visits_per_step = o.trace.header.vpp as usize * o.trace.header.ga as usize;
        // AICB has five forward MoE records and four adjoints; the only EP payloads
        // are the activation dispatch and combine. Check every actual stage-chain instance.
        let mut source = Vec::new();
        for item in &o.plan.stages[0].items {
            if let aicb::ChainItem::Collective(id) = *item {
                let op = &o.plan.ops[id];
                if o.trace.records[op.record].name == "mlp_moelayer" {
                    source.push((
                        visits[op.record].unwrap().label,
                        op.column,
                        op.group,
                        op.algorithm,
                        op.total_bytes,
                    ));
                }
            }
        }
        assert_eq!(source.len(), 9 * visits_per_step);
        let hidden = if case == "reduced" { 128 } else { 2048 };
        for &(label, _, group, algorithm, bytes) in &source {
            match label {
                "dispatch" | "combine" => assert_eq!(
                    (group, algorithm, bytes),
                    (GroupKind::Ep, Algorithm::AllToAll, per_ep * hidden)
                ),
                "expert_column" | "expert_row" => {
                    assert_eq!((group, bytes), (GroupKind::Tp, per_tp * hidden));
                    assert!(matches!(
                        algorithm,
                        Algorithm::AllGather | Algorithm::ReduceScatter
                    ));
                }
                "token_counts" => {
                    assert_eq!((group, algorithm), (GroupKind::Tp, Algorithm::AllGather))
                }
                other => panic!("unexpected AICB MoE role: {other}"),
            }
        }

        let native = fixture::inspect(&fixture::scenario(
            name,
            &routed_template(case, o.prepared.manifest.expert_routing),
        ));
        let receipts = fixture::dispatch_receipts(&o.prepared.workload, o.groups.world as usize);
        let mut calls = 0;
        for instances in native.rows.chunk_by(|a, b| {
            (a.microbatch, a.layer_id, a.phase, &a.label)
                == (b.microbatch, b.layer_id, b.phase, &b.label)
        }) {
            let r = &instances[0];
            let ep = r.label == "router_probs_ep";
            if !ep && r.label != "router_probs_tp" {
                continue;
            }
            let (family, algorithm, bytes, reduction) = if ep {
                (&o.groups.ep, IrAlgorithm::AllToAll, per_ep, None)
            } else if r.phase == "fwd" {
                (&o.groups.tp, IrAlgorithm::AllGather, per_tp, None)
            } else {
                (
                    &o.groups.tp,
                    IrAlgorithm::ReduceScatter,
                    per_tp,
                    Some("sum"),
                )
            };
            assert_eq!(instances.len(), family.len());
            for (row, group) in instances.iter().zip(family.groups()) {
                assert_eq!(row.group, group);
                let matrix = (r.microbatch.unwrap() * o.trace.header.vpp as usize
                    + r.layer_id.unwrap()) as u64;
                let bytes = if let Some(dispatch) = receipts.get(&matrix).filter(|_| !ep) {
                    group
                        .iter()
                        .map(|&rank| 2 * dispatch.copies[rank as usize])
                        .sum()
                } else {
                    bytes
                };

                assert_eq!(
                    (row.algorithm, row.raw_bytes, row.effective_bytes),
                    (algorithm, bytes, bytes)
                );
                assert_eq!((row.dtype, row.reduction.as_deref()), ("bf16", reduction));
                assert_eq!((row.compute_ns, row.process_time_ns), (0, 100));
            }
            calls += 1;
        }
        assert_eq!(calls, 4 * visits_per_step);
        let labels: Vec<_> = native
            .rows
            .iter()
            .filter(|r| {
                r.group.contains(&0)
                    && matches!(
                        r.label.as_str(),
                        "dispatch"
                            | "combine"
                            | "expert_column"
                            | "expert_row"
                            | "router_probs_ep"
                            | "router_probs_tp"
                    )
            })
            .map(|r| {
                (
                    r.microbatch.unwrap(),
                    r.layer_id.unwrap(),
                    r.phase,
                    r.label.as_str(),
                )
            })
            .collect();
        let mut expected = Vec::new();
        for batch in 0..o.trace.header.ga as usize {
            let layers = o.trace.header.vpp as usize;
            for layer in 0..layers {
                expected.extend(
                    [
                        "dispatch",
                        "router_probs_ep",
                        "expert_column",
                        "router_probs_tp",
                        "expert_row",
                        "combine",
                    ]
                    .map(|label| (batch, layer, "fwd", label)),
                );
            }
            for layer in (0..layers).rev() {
                expected.extend(
                    [
                        "combine",
                        "expert_row",
                        "router_probs_tp",
                        "expert_column",
                        "router_probs_ep",
                        "dispatch",
                    ]
                    .map(|label| (batch, layer, "ig", label)),
                );
            }
        }
        assert_eq!(labels, expected);
    }

    #[test]
    fn router_probabilities_add_four_exchanges_to_each_aicb_routed_visit() {
        check_router_probs("reduced-moe-simai.toml", "reduced", 256, 512);
        check_router_probs("smoke-simai.toml", "smoke", 32768, 65536);
        check_router_probs("reduced-moe-imbalanced.toml", "reduced", 256, 512);
    }

    #[test]
    #[ignore = "set DAYS_AICB_FLAGSHIP to the pinned 1024-rank GA2 trace"]
    fn flagship_router_probabilities_match_the_pinned_bf16_sizes() {
        check_router_probs("flagship-simai.toml", "flagship", 32768, 65536);
    }

    #[test]
    fn both_committed_moe_traces_match_the_native_serial_applications() {
        compare("reduced-moe-simai.toml", "reduced", true);
        compare("smoke-simai.toml", "smoke", true);
    }

    #[test]
    fn both_seeded_moe_fixtures_preserve_the_covered_application_collectives() {
        compare("reduced-moe-imbalanced.toml", "reduced", true);
        compare("smoke-imbalanced.toml", "smoke", true);
    }

    #[test]
    fn seeded_probability_dispatch_can_send_sparse_whole_bf16_copies() {
        let name = "reduced-moe-imbalanced.toml";
        let o = oracle(name);
        let template = routed_template("reduced", o.prepared.manifest.expert_routing)
            .replace("sequence_length = 128", "sequence_length = 6")
            .replace("top_k = 2", "top_k = 1")
            .replace("hidden = 128", "hidden = 1024");
        let native = fixture::inspect(&fixture::scenario(name, &template));
        let mut calls = 0;
        for op in &native.workload.operations {
            let OperationKind::Collective(c) = &op.kind else {
                continue;
            };
            if let Some(m) = c.seeded.filter(|m| m.bytes_per_copy == 2) {
                assert_eq!((m.tokens, m.topk, c.bytes), (3, 1, 6));
                let pairs = m.bytes(8).unwrap();
                assert!(pairs.contains(&0));
                assert!(pairs.iter().any(|&b| b > 0));
                assert!(pairs.iter().all(|&b| b % 2 == 0));
                calls += 1;
            }
        }
        assert_eq!(calls, 2 * 2 * 4, "2 directions × 2 layers × 4 EP groups");
    }

    #[test]
    fn reduced_dense_native_pp1_matches_both_actual_pp2_stage_chains() {
        compare("reduced-dense-megatron.toml", "reduced", false);
    }

    #[test]
    fn b4_dense_native_pp1_matches_both_actual_pp2_stage_chains() {
        compare("b4-megatron.toml", "b4", false);
    }

    #[test]
    #[ignore = "set DAYS_AICB_FLAGSHIP to the pinned 1024-rank GA2 trace"]
    fn flagship_uses_qwen_checkpoint_buckets_and_matches_every_native_application() {
        compare("flagship-simai.toml", "flagship", true);
    }
}
