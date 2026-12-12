use super::*;
use crate::scenario::workload::{OperationKind, Workload};

#[test]
fn positive_integral_data_parallelism_is_required() {
    let mut header = Header {
        all_gpus: 32,
        tp: 8,
        pp: 4,
        ep: 1,
        ga: 1,
        vpp: 1,
        pp_comm_bytes: 1024,
    };
    let groups = form_groups(&header, Fidelity::Megatron, 8).unwrap();
    assert_eq!(groups.stage_ranks(), header.tp);
    assert!(groups.dp.is_empty()); // DP = 1 has no peers.
    header.tp += 1 << 30;
    assert!(form_groups(&header, Fidelity::Megatron, 8).is_err());
    header.tp = 8;
    header.pp = 0;
    assert!(form_groups(&header, Fidelity::Megatron, 8).is_err());
}

#[test]
fn pfc_checks_each_reserve_before_summing_ports() {
    let conf = parse_simai_conf(include_str!("../../../tests/fixtures/aicb/SimAI.conf")).unwrap();
    let mut rail = RailShape {
        gpus: 8,
        gpus_per_server: 2,
        nics_per_asw: 2,
        psws: 2,
        nic_rate_bps: 400_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
    };
    let fabric = derive_fabric(&conf, &rail, 100_000).unwrap();
    assert_eq!(
        fabric.pfc_asw.xoff_bytes,
        (32 * 1024 * 1024 - 4 * (75_000 + 4096)) >> 3
    );
    // 400 Gb/s requires 150 bytes per ns. Overflow the sum, product, reserve
    // addition and single-port headroom in turn.
    for divisor in [450, 300, 150, 149] {
        rail.link_delay_ns = u64::MAX / divisor;
        assert!(derive_fabric(&conf, &rail, 100_000).is_err());
    }
}

#[test]
fn adapter_preserves_the_duration_lexeme_for_native_validation() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/aicb/reduced-dense-simai.toml");
    let original = std::fs::read_to_string(&path).unwrap();
    for literal in ["10_000_000.000_000_001", "1.00000000000000001e-2"] {
        let text = original.replace(
            "duration = 0.01",
            &format!("'duration' = {literal} # seconds"),
        );
        let prepared = prepare(&path, &text).unwrap();
        let doc = toml::de::DeTable::parse(&prepared.text).unwrap();
        assert_eq!(&prepared.text[doc.get_ref()["duration"].span()], literal);
    }
}

const HEADER: &str = "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 8 \
    pp: 1 vpp: 1 ga: 1 all_gpus: 32 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0";

fn plan(
    header: &str,
    records: &str,
    fidelity: Fidelity,
    routing: ExpertRouting,
) -> Result<Plan, AicbError> {
    let trace = parse_trace(&format!("{header}\n{}\n{records}", records.lines().count()))?;
    let groups = form_groups(&trace.header, fidelity, 8)?;
    plan_schedule(
        &trace,
        &groups,
        &PlanOptions {
            fidelity,
            expert_routing: routing,
            mtu_bytes: 9000,
            gpu_type: "A100".into(),
            simai_env: Some(SimaiEnv {
                send_lat_us: 3,
                nvls_enable: false,
                pxn_enable: false,
            }),
        },
        &PropagationBounds {
            link_delay_ns: 500,
            nic_rate_bps: 100_000_000_000,
            nvlink_delay_ns: 25,
        },
    )
}

#[test]
fn only_simai_requires_a_first_record_and_scales_active_columns() {
    let schedule = |fidelity, records| plan(HEADER, records, fidelity, ExpertRouting::Uniform);
    assert_eq!(schedule(Fidelity::Simai, "").unwrap_err().line, Some(2));
    assert!(schedule(Fidelity::Megatron, "").unwrap().ops.is_empty());
    let record = "r -1 16777217 ALLTOALL_EP 16777223 16777219 ALLTOALL_EP 16777223 16777217 REDUCESCATTER 16777223 16777217";
    for (mode, first, second, bytes) in [
        (Fidelity::Simai, 16777216, 16777220, 16777224),
        (Fidelity::Megatron, 16777217, 16777219, 16777223),
    ] {
        let result = schedule(mode, record).unwrap();
        assert_eq!(result.ops.len(), 3);
        assert!(result.ops.iter().all(|op| op.total_bytes == bytes));
        let segments = &result.stages[0].segments;
        assert_eq!(segments[0].delay_ns, first);
        // process_time is passed directly to Layer, without compute_scale.
        assert_eq!(segments[1].delay_ns, 16777217 + 1 + second);
        assert_eq!(segments[2].delay_ns, 16777217 + 1 + first);
    }
}

#[test]
fn simai_checks_the_rounded_tick_and_payload_bounds() {
    for record in [
        "r -1 2147483647 NONE 0 0 NONE 0 0 NONE 0 0",
        "r -1 1 ALLTOALL_EP 18446744073709551615 0 NONE 0 0 NONE 0 0",
    ] {
        assert!(plan(HEADER, record, Fidelity::Simai, ExpertRouting::Uniform).is_err());
        assert!(plan(HEADER, record, Fidelity::Megatron, ExpertRouting::Uniform).is_ok());
    }
    let record = "r -1 2147483520 NONE 18446744073709551615 0 NONE 0 0 NONE 0 0";
    assert!(plan(HEADER, record, Fidelity::Simai, ExpertRouting::Uniform).is_ok());
}

#[test]
fn terminal_segment_stops_at_pass_completion() {
    let row = "layer -1 1 ALLTOALL_EP 67108864 1 NONE 0 1 NONE 0 100";
    for fidelity in [Fidelity::Simai, Fidelity::Megatron] {
        let schedule = |row| plan(HEADER, row, fidelity, ExpertRouting::Uniform).unwrap();
        let tail = schedule(row);
        let stage = &tail.stages[0];
        assert_eq!(stage.segments.len(), 2);
        assert_eq!(stage.unfused_stages, 2);
        let end = &stage.segments[1];
        assert_eq!(end.end, SegmentEnd::Terminal);
        assert_eq!(end.delay_ns, 104);
        assert!(end.single_server_ops.is_empty());

        let fork = schedule("layer -1 1 ALLTOALL_EP 67108864 1 NONE 0 1 REDUCESCATTER 65536 100");
        let stage = &fork.stages[0];
        assert_eq!(stage.segments.len(), 2);
        assert_eq!(stage.segments[1].end, SegmentEnd::Fork(1));
        assert_eq!(stage.segments[1].delay_ns, 104);
        assert_eq!(stage.items.last(), Some(&ChainItem::Fork(1)));

        let local = schedule("layer -1 0 NONE 0 0 ALLGATHER 4096 0 NONE 0 0");
        let stage = &local.stages[0];
        assert_eq!(stage.segments.len(), 1);
        assert_eq!(stage.segments[0].single_server_ops, [0]);
        assert_eq!(stage.segments[0].delay_ns, 2);
    }
}

#[test]
fn expert_matrix_reversals_require_ordered_membership_even_at_equal_width() {
    let header = HEADER.replace("ep: 8", "ep: 4");
    // EP and DP_EP both have four ranks, but different members and instance IDs.
    let routing = ExpertRouting::Imbalanced(ImbalanceParams {
        seed: 7,
        experts: 16,
        topk: 2,
        tokens_per_rank: 64,
        zipf: 1,
    });
    let schedule = |records: &str| plan(&header, records, Fidelity::Megatron, routing);
    let pair = "dispatch -1 1 ALLTOALL_EP 32768 1 ALLTOALL_EP 16384 1 NONE 0 100\n\
                combine -1 1 ALLTOALL_EP 16384 1 ALLTOALL_EP 32768 1 NONE 0 100";
    let valid = schedule(pair).unwrap();
    let transposes = valid
        .ops
        .iter()
        .map(|op| op.matrix.unwrap().transpose)
        .collect::<Vec<_>>();
    assert_eq!(transposes, [false, true, true, false]);
    for (index, _) in pair.match_indices("ALLTOALL_EP") {
        let mut crossed = pair.to_owned();
        crossed.insert_str(index + "ALLTOALL_".len(), "DP_");
        assert!(schedule(&crossed).is_err());
    }
}

#[test]
fn uneven_mesh_counts_directed_pairs_but_cannot_supply_ring_channels() {
    let header = HEADER
        .replace("ep: 8", "ep: 6")
        .replace("gpus: 32", "gpus: 48");
    let schedule = |row| plan(&header, row, Fidelity::Simai, ExpertRouting::Uniform);
    let mesh = schedule("r -1 1 ALLTOALL_EP 6144 1 NONE 0 1 NONE 0 100").unwrap();
    let op = mesh.ops[0];
    assert_eq!(op.network_messages_per_group(), 4 * 2 * 2);
    assert_eq!(op.nvlink_messages_per_group(), 4 * 3 + 2);
    let error = schedule("r -1 1 ALLTOALL_EP 6144 1 ALLGATHER_EP 6144 1 NONE 0 100").unwrap_err();
    assert!(error.message.contains("not regular"));
}

#[test]
fn seeded_tp_mesh_is_distinct_from_the_experts_local_tp_ring() {
    let routing = ExpertRouting::Imbalanced(ImbalanceParams {
        seed: 7,
        experts: 16,
        topk: 2,
        tokens_per_rank: 64,
        zipf: 1,
    });
    let records = "dispatch -1 1 ALLTOALL 32768 1 NONE 0 1 NONE 0 100\n\
                   expert -1 1 ALLGATHER 16384 1 REDUCESCATTER 16384 1 NONE 0 100\n\
                   combine -1 1 ALLTOALL 32768 1 NONE 0 1 NONE 0 100";
    let schedule = plan(HEADER, records, Fidelity::Megatron, routing).unwrap();
    for op in &schedule.ops {
        assert_eq!(op.matrix.unwrap().dispatch_group, Some(GroupKind::Tp));
    }
    let segments = &schedule.stages[0].segments;
    assert_eq!(segments[0].end, SegmentEnd::Collective(0));
    assert_eq!(segments[1].end, SegmentEnd::Collective(3));
    assert_eq!(segments[1].single_server_ops, [1]);
    assert_eq!(segments[2].single_server_ops, [2]);
}

#[test]
fn schedule_storage_is_bounded_per_trace_entry() {
    assert!(size_of::<Record>() <= 112);
    assert!(size_of::<MatrixRef>() <= 16);
    assert!(size_of::<CollectiveOp>() <= 72);
    assert!(size_of::<Segment>() <= 48);
    assert!(size_of::<StageChain>() <= 56);
}

const DP_FORK: &str = "dp_fork -1 1 NONE 0 1 NONE 0 1 REDUCESCATTER 262144 100";
const STANDALONE: &str = "mlp_moelayer -1 1 ALLGATHER 16384 1 REDUCESCATTER 16384 1 NONE 0 100";

fn ep1(records: &str, topk: i64, tokens: i64) -> (Workload, days_executor::SimulationImage) {
    let header = HEADER
        .replace("ep: 8", "ep: 1")
        .replace("all_gpus: 32", "all_gpus: 8");
    let trace = format!("{header}\n{}\n{records}\n", records.lines().count());
    let mut scenario: toml::Table = toml::from_str(include_str!(
        "../../../tests/fixtures/aicb/reduced-moe-imbalanced.toml"
    ))
    .unwrap();
    scenario["topology"]["spectrum_x"]["gpus"] = 8.into();
    let input = &mut scenario["workload"]["aicb"];
    input["imbalanced"]["topk"] = topk.into();
    input["imbalanced"]["tokens_per_rank"] = tokens.into();
    compile_trace(scenario, &trace)
}

pub(super) fn compile_trace(
    mut scenario: toml::Table,
    trace: &str,
) -> (Workload, days_executor::SimulationImage) {
    let input = &mut scenario["workload"]["aicb"];
    input["trace_sha256"] = crate::utils::sha256::sha256_hex(trace.as_bytes()).into();
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join(input["trace"].as_str().unwrap()), trace).unwrap();
    std::fs::write(
        dir.path().join("SimAI.conf"),
        include_bytes!("../../../tests/fixtures/aicb/SimAI.conf"),
    )
    .unwrap();
    let path = dir.path().join("scenario.toml");
    let text = toml::to_string(&scenario).unwrap();
    std::fs::write(&path, &text).unwrap();
    let workload = prepare(&path, &text).unwrap().workload;
    (workload, crate::scenario::compile_config(path).unwrap())
}

fn rank_delays(ir: &Workload, segment: usize) -> Vec<u64> {
    (0..8)
        .map(|rank| {
            ir.operations
                .iter()
                .filter(|op| ir.groups[op.group].contains(&rank))
                .filter_map(|op| match op.kind {
                    OperationKind::Compute { duration_ns } => Some(duration_ns),
                    _ => None,
                })
                .nth(segment)
                .unwrap()
        })
        .collect()
}

#[test]
fn standalone_ep1_after_combine_retains_every_copy() {
    let records = format!(
        "{DP_FORK}\n\
        dispatch -1 1 ALLTOALL_DP_EP 32768 1 NONE 0 1 NONE 0 100\n\
        combine -1 1 ALLTOALL_DP_EP 32768 1 NONE 0 1 NONE 0 100\n\
        {STANDALONE}"
    );
    let (ir, _) = ep1(&records, 2, 64);
    // The 429 ns DP_EP control plus 206 ns of fixed work and two TP operations.
    // Each sends 128 × 64 B at 300 B/ns over two channels with two 25 ns hops.
    let tp = 50 + 8192_u64.div_ceil(300) + 4096_u64.div_ceil(300);
    assert_eq!(429 + 206 + 2 * tp, 819);
    assert_eq!(rank_delays(&ir, 0), [819; 8]);
}

#[test]
fn standalone_ep1_before_dispatch_does_not_seed_the_receipt_cache() {
    let records = format!(
        "{STANDALONE}\n\
        dispatch -1 1 ALLTOALL 32768 1 NONE 0 1 NONE 0 100\n\
        expert -1 1 ALLGATHER 16384 1 REDUCESCATTER 16384 1 NONE 0 100\n\
        combine -1 1 ALLTOALL 32768 1 NONE 0 1 NONE 0 100"
    );
    let (ir, _) = ep1(&records, 2, 64);
    assert_eq!(rank_delays(&ir, 0), [195; 8]);
    // Seed 11, TP pairs, 16 experts. Count receipts independently of the adapter.
    let receipts = [116_u64, 140, 98, 158, 88, 168, 99, 157];
    let expected = receipts.map(|n| 204 + 50 + (n * 64).div_ceil(300) + (n * 32).div_ceil(300));
    assert_eq!(expected, [292, 299, 286, 305, 283, 308, 287, 305]);
    assert_eq!(rank_delays(&ir, 1), expected);
}

#[test]
fn sparse_local_dp_ep_reversals_keep_nonempty_seeded_pairs() {
    for bytes in [1, 3, 4] {
        let records = format!(
            "{DP_FORK}\n\
            dispatch -1 1 ALLTOALL_DP_EP 32768 1 ALLTOALL_DP_EP {bytes} 1 NONE 0 100\n\
            combine -1 1 ALLTOALL_DP_EP 32768 1 ALLTOALL_DP_EP {bytes} 1 NONE 0 100"
        );
        let (_, image) = ep1(&records, 1, 1);
        if bytes < 4 {
            assert_eq!(image.flows.len(), 46);
            assert_eq!(image.seeded_all_to_alls.len(), 4);
            for entry in &image.seeded_all_to_alls {
                assert_eq!(entry.matrix.bytes_per_copy, bytes);
            }
        } else {
            // A positive uniform share retains the existing local fused timing.
            assert_eq!(image.flows.len(), 16);
            assert!(image.seeded_all_to_alls.is_empty());
        }
        let run = days_executor::run_scalar(&image, None).unwrap();
        assert!(run.pending_events.is_empty());
    }
}
