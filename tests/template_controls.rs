//! For serial BF16 training, check the AICB tail on the original trace and
//! Megatron's loss and optimizer reductions on the trace-free native scenario.

use days::workload::aicb::{
    Algorithm, Column, ExpertRouting, Fidelity, GroupKind, PlanOptions, PropagationBounds,
    form_groups, parse_simai_conf, parse_trace, plan_schedule,
};

const REDUCED: &str = include_str!("fixtures/aicb/reduced-moe-w32-tp2-ep8.txt");
const SMOKE: &str = include_str!("fixtures/aicb/smoke-moe-w128-tp2-ep32.txt");

fn mtu() -> u64 {
    parse_simai_conf(include_str!("fixtures/aicb/SimAI.conf"))
        .unwrap()
        .mtu_bytes()
        .unwrap()
}

struct Reference {
    // Ordered (record, logical bytes, physical bytes) of every tail operation.
    tail: Vec<(String, u64, u64)>,
    dp_allreduces: usize,
    world_allreduces: usize,
}

fn reference(text: &str) -> Reference {
    let trace = parse_trace(text).unwrap();
    let groups = form_groups(&trace.header, Fidelity::Megatron, 8).unwrap();
    let options = PlanOptions {
        fidelity: Fidelity::Megatron,
        expert_routing: ExpertRouting::Uniform,
        mtu_bytes: mtu(),
        gpu_type: "H100".to_owned(),
        simai_env: None,
    };
    let plan = plan_schedule(
        &trace,
        &groups,
        &options,
        &PropagationBounds {
            link_delay_ns: 500,
            nic_rate_bps: 100_000_000_000,
            nvlink_delay_ns: 25,
        },
    )
    .unwrap();
    let dp_allreduces = plan
        .ops
        .iter()
        .filter(|op| op.algorithm == Algorithm::AllReduce && op.group == GroupKind::Dp)
        .count();
    let first_tail = trace
        .records
        .iter()
        .position(|rec| rec.name == "cross_entropy1")
        .unwrap();
    let tail = plan
        .ops
        .iter()
        .filter(|op| op.record >= first_tail)
        .map(|op| {
            let record = &trace.records[op.record];
            assert_eq!(op.column, Column::Forward);
            assert_eq!(op.algorithm, Algorithm::AllReduce);
            assert_eq!(op.group, GroupKind::Tp);
            assert_eq!(op.group_size, 2);
            assert_eq!(op.channels, 2);
            assert_eq!(op.message_bytes, op.total_bytes / 4);
            (
                record.name.clone(),
                record.forward.size_bytes,
                op.total_bytes,
            )
        })
        .collect();
    Reference {
        tail,
        dp_allreduces,
        world_allreduces: plan
            .ops
            .iter()
            .filter(|op| {
                op.algorithm == Algorithm::AllReduce && op.group_size == trace.header.all_gpus
            })
            .count(),
    }
}

fn check_reference_ce(reference: &Reference, bytes: u64) {
    let rows = &reference.tail[..3];
    for (row, name) in rows
        .iter()
        .zip(["cross_entropy1", "cross_entropy2", "cross_entropy3"])
    {
        assert_eq!(row, &(name.to_owned(), bytes, bytes.max(4096)));
    }
    assert_eq!(
        reference
            .tail
            .iter()
            .filter(|row| row.0.starts_with("cross_entropy"))
            .count(),
        3
    );
}

fn check_reference_optimizer(reference: &Reference) {
    let rows = &reference.tail[3..];
    assert_eq!(rows.len(), 4);
    for (row, name) in rows
        .iter()
        .zip(["optimizer1", "optimizer2", "optimizer3", "optimizer4"])
    {
        assert_eq!(row, &(name.to_owned(), 4, 4096));
    }
}

fn check_reference(text: &str, ce_bytes: u64) {
    let oracle = reference(text);
    assert_eq!(oracle.world_allreduces, 0);
    check_reference_ce(&oracle, ce_bytes);
    check_reference_optimizer(&oracle);
    assert_eq!(
        oracle.dp_allreduces, 0,
        "AICB has no DP loss-report reduction"
    );
}

#[test]
fn committed_aicb_traces_have_one_seven_operation_tail() {
    check_reference(REDUCED, 512);
    check_reference(SMOKE, 16_384);
}

fn flagship_trace() -> String {
    let path = std::env::var_os("DAYS_AICB_FLAGSHIP").expect("set DAYS_AICB_FLAGSHIP");
    std::fs::read_to_string(path).unwrap()
}

#[test]
#[ignore = "set DAYS_AICB_FLAGSHIP to the evidence trace"]
fn flagship_aicb_has_one_tail_after_both_microbatches() {
    check_reference(&flagship_trace(), 16_384);
}

#[cfg(feature = "test")]
#[path = "support/workload_template.rs"]
mod fixture;

#[cfg(feature = "test")]
mod native {
    use super::{
        REDUCED, Reference, SMOKE, check_reference_ce, check_reference_optimizer, fixture,
        flagship_trace, mtu, reference,
    };
    use days::scenario::collective_shapes::simai_ring_channels;
    use days::scenario::workload::{Algorithm, OperationKind};
    use days::workload::template::Inspection;

    const CE: [&str; 3] = ["ce_max", "ce_predicted_sum", "ce_exp_sum"];
    const OPTIMIZER: [&str; 3] = ["grad_norm_sum", "update_success", "grad_norm_report"];

    fn inspect(case: &str) -> Inspection {
        let template = fixture::moe_template(case);
        let scenario = match case {
            "reduced" => fixture::scenario("reduced-moe-simai.toml", &template),
            "smoke" => fixture::scenario("smoke-simai.toml", &template),
            // Native planning needs no external trace. The smoke and flagship use
            // eight GPUs per server; grow the smoke rail to exercise the 1024-rank ring.
            "flagship" => {
                let text = fixture::scenario("smoke-simai.toml", &template);
                let setting = "\ngpus = 128\n";
                assert_eq!(text.matches(setting).count(), 1);
                text.replacen(setting, "\ngpus = 1024\n", 1)
            }
            _ => unreachable!(),
        };
        fixture::inspect(&scenario)
    }

    fn small_cases(mut check: impl FnMut(&Reference, &Inspection, u32, usize, u64)) {
        for (case, text, world, ga, ce_bytes) in [
            ("reduced", REDUCED, 32, 1, 512),
            ("smoke", SMOKE, 128, 2, 16_384),
        ] {
            check(&reference(text), &inspect(case), world, ga, ce_bytes);
        }
    }

    fn check_ce(aicb: &Reference, native: &Inspection, world: u32, ga: usize, bytes: u64) {
        check_reference_ce(aicb, bytes);
        for row in native
            .rows
            .iter()
            .filter(|r| CE.contains(&r.label.as_str()))
        {
            let first = row.group[0] / 2 * 2;
            assert_eq!(row.group, [first, first + 1], "last-stage TP group");
            assert_eq!(row.algorithm, Algorithm::AllReduce);
            assert_eq!(row.dtype, "fp32");
            assert_eq!(
                row.reduction.as_deref(),
                Some(if row.label == "ce_max" { "max" } else { "sum" })
            );
            assert_eq!((row.raw_bytes, row.effective_bytes), (bytes, bytes));
        }
        let mut expected = Vec::new();
        for batch in 0..ga {
            expected.push(("embedding_norm", Some(batch)));
            expected.extend(CE.map(|name| (name, Some(batch))));
        }
        for rank in 0..world {
            let actual: Vec<_> = native
                .rows
                .iter()
                .filter(|r| {
                    (CE.contains(&r.label.as_str()) || r.label == "embedding_norm")
                        && r.group.contains(&rank)
                })
                .map(|r| (r.label.as_str(), r.microbatch))
                .collect();
            assert_eq!(
                actual, expected,
                "one unfused CE after every microbatch at rank {rank}"
            );
        }
    }

    fn check_optimizer(aicb: &Reference, native: &Inspection, world: u32) {
        check_reference_optimizer(aicb);
        // Classify *every* non-layer row. An extra found-inf, cold probe, or
        // anonymous reduction cannot escape the assertion by using a different label.
        let optimizer: Vec<_> = native
            .rows
            .iter()
            .filter(|r| r.layer_id.is_none())
            .filter(|r| {
                !matches!(
                    r.label.as_str(),
                    "final_column"
                        | "embedding_norm"
                        | "ce_max"
                        | "ce_predicted_sum"
                        | "ce_exp_sum"
                        | "rerun_vote"
                        | "dense_grad_rs"
                        | "expert_grad_rs"
                        | "tp_grad_sum"
                        | "tp_grad_avg"
                        | "dense_param_ag"
                        | "expert_param_ag"
                        | "loss_report"
                )
            })
            .collect();
        for row in &optimizer {
            let first = row.group[0] / 2 * 2;
            let (group, dtype, reduce) = match row.label.as_str() {
                "grad_norm_sum" => ((0..world).collect(), "fp32", "sum"),
                "update_success" => (vec![first, first + 1], "int32", "min"),
                "grad_norm_report" => (vec![first, first + 1], "fp32", "max"),
                other => panic!("unexpected steady-state BF16 collective: {other}"),
            };
            assert_eq!(row.algorithm, Algorithm::AllReduce);
            assert_eq!(row.group, group);
            assert_eq!(row.dtype, dtype);
            assert_eq!(row.reduction.as_deref(), Some(reduce));
            assert_eq!(row.raw_bytes, 4);
            assert_eq!(row.microbatch, None);
        }
        for rank in 0..world {
            let labels: Vec<_> = optimizer
                .iter()
                .filter(|r| r.group.contains(&rank))
                .map(|r| r.label.as_str())
                .collect();
            assert_eq!(labels, OPTIMIZER, "BF16 optimizer controls at rank {rank}");
        }
    }

    fn check_loss_report(aicb: &Reference, native: &Inspection, world: u32) {
        assert_eq!(aicb.dp_allreduces, 0, "AICB has no separate DP loss report");
        let reports: Vec<_> = native
            .rows
            .iter()
            .filter(|r| r.label == "loss_report")
            .collect();
        assert_eq!(reports.len(), 2, "one report for each TP slot's DP group");
        let mut groups = Vec::new();
        for row in reports {
            assert_eq!(row.algorithm, Algorithm::AllReduce);
            assert_eq!(row.reduction.as_deref(), Some("sum"));
            assert_eq!(row.dtype, "fp32");
            assert_eq!(row.raw_bytes, 8, "loss numerator and token count");
            assert_eq!(row.microbatch, None);
            groups.push(row.group.clone());
        }
        groups.sort();
        assert_eq!(
            groups,
            [
                (0..world).step_by(2).collect::<Vec<_>>(),
                (1..world).step_by(2).collect()
            ]
        );
        for rank in 0..world {
            let last = native
                .rows
                .iter()
                .rev()
                .find(|r| r.group.contains(&rank))
                .unwrap();
            assert_eq!(
                last.label, "loss_report",
                "final training-loop report at rank {rank}"
            );
        }
    }

    fn check_clamp(aicb: &Reference, native: &Inspection, world: u32, expected_channels: usize) {
        check_reference_optimizer(aicb);
        let packet_payload = mtu();
        assert_eq!(packet_payload, 9000);
        for row in native
            .rows
            .iter()
            .filter(|r| OPTIMIZER.contains(&r.label.as_str()) || r.label == "loss_report")
        {
            assert_eq!(
                row.raw_bytes,
                if row.label == "loss_report" { 8 } else { 4 }
            );
            assert_eq!(
                row.effective_bytes, 4096,
                "control payloads use the 4096-byte minimum"
            );
            assert_eq!(
                row.message_bytes,
                4096 / row.group.len() as u64 / u64::from(row.channels)
            );
            assert_eq!(row.message_bytes.div_ceil(packet_payload), 1);
        }

        let mut norm = native.rows.iter().filter(|r| r.label == "grad_norm_sum");
        let row = norm.next().expect("one world norm");
        assert!(norm.next().is_none());
        assert_eq!(row.group, (0..world).collect::<Vec<_>>());
        assert_eq!(row.channels as usize, expected_channels);
        // Verify the physical plan, not just the pre-fusion counters. Lowering
        // must retain the chosen channels and their original rank order.
        let world_hosts: Vec<_> = (0..u64::from(world)).collect();
        let mut rings = native.workload.operations.iter().filter_map(|op| {
            let OperationKind::Collective(c) = &op.kind else {
                return None;
            };
            (c.algorithm == Algorithm::AllReduce && native.workload.groups[op.group] == world_hosts)
                .then_some(c)
        });
        let vote = rings.next().expect("world vote survives lowering");
        let ring = rings.next().expect("world norm survives lowering");
        assert_eq!((vote.bytes, &vote.channels), (ring.bytes, &ring.channels));
        assert!(rings.next().is_none());
        assert_eq!(ring.bytes, 4096);
        let ordinary = simai_ring_channels(&world_hosts, |rank| rank / 8).unwrap();
        assert_eq!(
            ring.channels
                .as_deref()
                .unwrap_or(std::slice::from_ref(&world_hosts)),
            &ordinary[..expected_channels]
        );
    }

    #[test]
    fn each_moe_optimizer_child_gathers_both_bucket_families_after_its_own_update() {
        let native = inspect("reduced");
        let labels: Vec<_> = native
            .rows
            .iter()
            .filter(|r| r.group.contains(&0) && r.phase == "update")
            .map(|r| r.label.as_str())
            .collect();
        assert_eq!(
            labels,
            [
                "dense_grad_rs",
                "expert_grad_rs",
                "tp_grad_sum",
                "rerun_vote",
                "grad_norm_sum",
                "dense_param_ag",
                "expert_param_ag",
                "dense_param_ag",
                "expert_param_ag",
                "update_success",
                "grad_norm_report",
                "loss_report",
            ]
        );

        // Every AG on this fixture crosses servers. The first AG of each
        // child follows a local update tick in addition to process + issue.
        let ir = &native.workload;
        let mut gaps = Vec::new();
        for op in &ir.operations {
            let OperationKind::Collective(c) = &op.kind else {
                continue;
            };
            let ranks = &ir.groups[op.group];
            if c.algorithm != Algorithm::AllGather
                || ranks[0] != 0
                || ![820_224, 262_144].contains(&c.bytes)
            {
                continue;
            }
            let [before] = op.after[..] else {
                panic!("one compute predecessor")
            };
            let OperationKind::Compute { duration_ns } = ir.operations[before].kind else {
                panic!("missing child update boundary");
            };
            gaps.push((c.bytes, duration_ns));
        }
        assert_eq!(
            gaps,
            [
                (820_224, 102),
                (262_144, 101),
                (820_224, 102),
                (262_144, 101)
            ]
        );
    }

    #[test]
    fn ep1_equal_tp_routes_all_trainable_weights_through_one_ordinary_optimizer_bucket() {
        // Fix the TP replica count independently of Inkling's norm mapping.
        // With EP = 1, rank 0's ordinary DP group is [0, 2].
        let scenario = include_str!("../configs/workloads/inkling-mini.toml")
            .lines()
            .map(|line| {
                if line.starts_with("tp_replicas = ") {
                    "tp_replicas = { sum = 7_196_160, average = 0, other = 0 }".to_owned()
                } else {
                    line.replace("ep = 2", "ep = 1")
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
        let native = fixture::inspect(&scenario);
        let transfers: Vec<_> = native
            .rows
            .iter()
            .filter(|r| {
                r.group.contains(&0)
                    && matches!(
                        r.label.as_str(),
                        "dense_grad_rs" | "expert_grad_rs" | "dense_param_ag" | "expert_param_ag"
                    )
            })
            .map(|r| {
                assert_eq!(r.group, [0, 2]);
                (r.label.as_str(), r.algorithm, r.raw_bytes)
            })
            .collect();
        assert_eq!(
            transfers,
            [
                ("dense_grad_rs", Algorithm::ReduceScatter, 52_155_162_624),
                ("dense_param_ag", Algorithm::AllGather, 26_077_581_312),
            ]
        );
    }

    fn check_vote(aicb: &Reference, native: &Inspection, world: u32) {
        assert_eq!(aicb.world_allreduces, 0);
        check_reference_optimizer(aicb);
        let votes: Vec<_> = native
            .rows
            .iter()
            .enumerate()
            .filter(|(_, r)| r.label == "rerun_vote")
            .collect();
        let [(index, vote)] = votes[..] else {
            panic!("expected exactly one steady rerun vote")
        };
        assert_eq!(
            (vote.algorithm, vote.dtype, vote.reduction.as_deref()),
            (Algorithm::AllReduce, "int32", Some("sum"))
        );
        assert_eq!(
            (vote.microbatch, vote.layer_id, vote.phase),
            (None, None, "update")
        );
        assert_eq!(vote.group, (0..world).collect::<Vec<_>>());
        assert_eq!((vote.raw_bytes, vote.effective_bytes), (4, 4096));
        let channels = if world == 1024 { 1 } else { 8 };
        assert_eq!(
            (vote.channels, vote.message_bytes),
            (channels, 4096 / u64::from(world) / u64::from(channels))
        );
        let last_gradient = native
            .rows
            .iter()
            .rposition(|r| {
                [
                    "dense_grad_rs",
                    "expert_grad_rs",
                    "tp_grad_sum",
                    "tp_grad_avg",
                ]
                .contains(&r.label.as_str())
            })
            .unwrap();
        assert_eq!(index, last_gradient + 1);
        assert_eq!(native.rows[index + 1].label, "grad_norm_sum");
    }

    #[test]
    fn the_steady_world_rerun_vote_follows_gradients_and_has_no_aicb_counterpart() {
        small_cases(|aicb, native, world, _, _| check_vote(aicb, native, world));
    }

    #[test]
    fn native_unfused_ce_occurs_per_microbatch_while_aicb_uses_one_tail() {
        small_cases(check_ce);
    }

    #[test]
    fn native_steady_bf16_norm_and_reports_replace_the_four_anonymous_aicb_reductions() {
        small_cases(|aicb, native, world, _, _| check_optimizer(aicb, native, world));
    }

    #[test]
    fn native_step_ends_with_a_dp_loss_pair_absent_from_aicb() {
        small_cases(|aicb, native, world, _, _| check_loss_report(aicb, native, world));
    }

    #[test]
    fn clamps_tiny_controls_like_aicb_and_retains_every_usable_ring_channel() {
        small_cases(|aicb, native, world, _, _| check_clamp(aicb, native, world, 8));
    }

    #[test]
    fn keeps_the_smoke_clamp_but_uses_channel_zero_for_a_1024_rank_world_norm() {
        check_clamp(&reference(SMOKE), &inspect("flagship"), 1024, 1);
    }

    #[test]
    #[ignore = "set DAYS_AICB_FLAGSHIP to the evidence trace"]
    fn native_flagship_controls_match_the_enumerated_differences_from_its_original_trace() {
        let aicb = reference(&flagship_trace());
        let native = inspect("flagship");
        check_vote(&aicb, &native, 1024);
        check_ce(&aicb, &native, 1024, 2, 16_384);
        check_optimizer(&aicb, &native, 1024);
        check_loss_report(&aicb, &native, 1024);
        check_clamp(&aicb, &native, 1024, 1);
    }
}
