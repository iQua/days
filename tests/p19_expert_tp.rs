//! The imbalanced dispatcher uses its actual received copies for local expert TP.
//! Cross-server TP requires a variable-split network collective.
use std::{fs, path::Path};

#[cfg(feature = "test")]
#[path = "support/p19_template.rs"]
mod fixture;

use days::workload::aicb::{
    self, Algorithm, Column, ExpertRouting, Fidelity, GroupKind, ImbalanceParams, PlanOptions,
    PropagationBounds,
};

const REFUSAL: &str = "UnsupportedImbalancedCrossServerExpertTp";

fn plan(servers: u32, experts: u32, topk: u32) -> Result<aicb::Plan, String> {
    let trace =
        aicb::parse_trace(include_str!("fixtures/aicb/reduced-moe-w32-tp2-ep8.txt")).unwrap();
    plan_trace(&trace, servers, experts, topk)
}

fn plan_trace(
    trace: &aicb::Trace,
    servers: u32,
    experts: u32,
    topk: u32,
) -> Result<aicb::Plan, String> {
    let groups = aicb::form_groups(&trace.header, Fidelity::Megatron, servers).unwrap();
    let options = PlanOptions {
        fidelity: Fidelity::Megatron,
        expert_routing: ExpertRouting::Imbalanced(ImbalanceParams {
            seed: 11,
            experts,
            topk,
            tokens_per_rank: 64,
            zipf: 1,
        }),
        gpu_type: "A100".into(),
        mtu_bytes: 9000,
        simai_env: None,
    };
    aicb::plan_schedule(
        trace,
        &groups,
        &options,
        &PropagationBounds {
            link_delay_ns: 500,
            nic_rate_bps: 100_000_000_000,
            nvlink_delay_ns: 25,
        },
    )
    .map_err(|e| e.to_string())
}

#[test]
fn aicb_refuses_imbalanced_expert_tp_that_crosses_servers() {
    assert!(
        plan(1, 16, 2)
            .expect_err("TP2 crosses two one-GPU servers")
            .contains(REFUSAL)
    );
}

#[test]
fn aicb_refuses_cross_server_expert_tp_even_when_the_trace_omits_columns() {
    let source =
        aicb::parse_trace(include_str!("fixtures/aicb/reduced-moe-w32-tp2-ep8.txt")).unwrap();
    for ep in [1, 8] {
        let mut trace = source.clone();
        trace.header.ep = ep;
        if ep == 1 {
            // A named MoE application is still an expert application at singleton EP.
            trace.records.retain(|r| {
                r.name == "mlp_moelayer" && r.forward.comm.is_some_and(|c| c.group == GroupKind::Tp)
            });
        } else {
            // Keep only the EP calls, as in a trace omitting expert TP. The group
            // itself identifies MoE even with independent record labels.
            trace
                .records
                .retain(|r| r.forward.comm.is_some_and(|c| c.group == GroupKind::Ep));
            for r in &mut trace.records {
                r.name = "layer".into();
            }
        }
        let err = plan_trace(&trace, 1, 16, 2).err().unwrap_or_default();
        assert!(err.contains(REFUSAL), "EP{ep} must issue {REFUSAL}: {err}");
    }
}

#[test]
fn aicb_dense_only_does_not_infer_experts_from_empty_optimizer_rows() {
    let dense =
        aicb::parse_trace(include_str!("fixtures/aicb/reduced-dense-w32-tp8-pp2.txt")).unwrap();
    assert!(dense.records.iter().any(|r| r.name == "moe_grad_norm1"));
    plan_trace(&dense, 4, 16, 2).unwrap();
}

#[test]
fn ep1_expert_tp_keeps_short_local_shards_through_the_end_of_the_trace() {
    use days::scenario::workload::OperationKind;
    use days::topos::rail::{RailTopology, ServerLocality};
    let root = Path::new("tests/fixtures/aicb");
    let path = root.join("reduced-moe-imbalanced.toml");
    let source = aicb::prepare(&path, &fs::read_to_string(&path).unwrap()).unwrap();
    let mut trace =
        aicb::parse_trace(include_str!("fixtures/aicb/reduced-moe-w32-tp2-ep8.txt")).unwrap();
    trace.header.ep = 1;
    // An EP1 trace omits the A2A pair; the count gather has no IG adjoint.
    trace.records.retain(|r| {
        r.name == "mlp_moelayer"
            && r.forward.comm.is_some_and(|c| c.group == GroupKind::Tp)
            && r.input_gradient.comm.is_some()
    });
    trace.records.truncate(2);
    for row in &mut trace.records {
        row.forward.size_bytes = 1024;
        row.input_gradient.size_bytes = 1024;
    }
    let groups = aicb::form_groups(&trace.header, Fidelity::Megatron, 8).unwrap();
    let plan = plan_trace(&trace, 8, 16, 2).unwrap();
    let table: toml::Table = toml::from_str(&source.text).unwrap();
    let cfg = table["topology"]["spectrum_x"].clone().try_into().unwrap();
    let local = ServerLocality::new(RailTopology::new(&cfg).unwrap().profile());
    let ir = aicb::lower_plan(
        &plan,
        &groups,
        source.manifest.expert_routing,
        &local,
        9000,
        source.workload.transports[0].clone(),
    )
    .unwrap();
    for rank in 0..32 {
        let times: Vec<_> = ir
            .operations
            .iter()
            .filter_map(|op| match op.kind {
                OperationKind::Compute { duration_ns } if ir.groups[op.group].contains(&rank) => {
                    Some(duration_ns)
                }
                _ => None,
            })
            .collect();
        // Each of four expert calls uses a 512-byte rank shard. Forward consumes
        // 2 × 102 ns and backward 2 × 104 ns of process/issue/compute, minus the final
        // omitted bookkeeping tick (P21 L3, decision 540): 411 ns fixed.
        assert_eq!(
            times,
            [411 + 4 * local_delay(512)],
            "rank {rank} must retain its true local shard"
        );
    }
}

#[test]
fn aicb_refuses_more_distinct_expert_choices_than_experts() {
    let err = plan(8, 8, 16).expect_err("sixteen choices cannot fit in eight experts");
    assert!(err.contains("topk") && err.contains("experts"), "{err}");
}

#[cfg(feature = "test")]
#[test]
fn native_refuses_imbalanced_expert_tp_that_crosses_servers() {
    let text = include_str!("../configs/p19/inkling-mini.toml")
        .replace("gpus_per_server = 2", "gpus_per_server = 1")
        .replace(
            "[workload.template]",
            "[workload.template]\nexpert_routing='imbalanced'\nimbalanced={seed=11,zipf=1}",
        );
    let err = days::workload::template::inspect(&text)
        .err()
        .expect("TP2 crosses two one-GPU servers");
    assert!(err.contains("UnsupportedCrossServerTemplateTp"), "{err}");
}

#[test]
fn aicb_fuses_rank_local_expert_time_until_combine_using_received_tokens() {
    let path = Path::new("tests/fixtures/aicb/reduced-moe-imbalanced.toml");
    let oracle = aicb::prepare(path, &fs::read_to_string(path).unwrap()).unwrap();
    let ir = &oracle.workload;
    let (received, elapsed) = observed(ir, 32, 256);
    let residuals: Vec<_> = elapsed
        .iter()
        .zip(&received)
        .map(|(time, &bytes)| i128::from(time.unwrap()) - i128::from(2 * local_delay(bytes)))
        .collect();
    assert!(received.windows(2).any(|x| x[0] != x[1]));
    assert!(
        residuals.iter().all(|&d| d == residuals[0]),
        "forward expert AG+RS must charge each destination's received shard; delays {elapsed:?}, received {received:?}"
    );
    let plan = plan(8, 16, 2).unwrap();
    assert!(plan.ops.iter().any(|o| o.group == GroupKind::Tp
        && o.column == Column::InputGradient
        && o.algorithm == Algorithm::ReduceScatter));
}

fn observed(
    ir: &days::scenario::workload::Workload,
    world: usize,
    width: u64,
) -> (Vec<u64>, Vec<Option<u64>>) {
    use days::scenario::workload::OperationKind;
    let mut received = vec![0; world];
    let mut elapsed = vec![None; world];
    for op in &ir.operations {
        let OperationKind::Collective(c) = &op.kind else {
            continue;
        };
        let Some(m) = c.seeded else { continue };
        if m.matrix != 0 || m.bytes_per_copy != width {
            continue;
        }
        let ranks = &ir.groups[op.group];
        let n = ranks.len();
        let pairs = m.bytes(n as u64).unwrap();
        for (i, &rank) in ranks.iter().enumerate() {
            if !m.transpose {
                let sent: u64 = pairs[i * n..(i + 1) * n].iter().sum();
                let got: u64 = (0..n).map(|j| pairs[j * n + i]).sum();
                received[rank as usize] = m.routed_bytes_per_source().unwrap() - sent + got;
            } else if elapsed[rank as usize].is_none() {
                let before = op
                    .after
                    .iter()
                    .filter_map(|&id| {
                        let pred = &ir.operations[id];
                        match pred.kind {
                            OperationKind::Compute { duration_ns }
                                if ir.groups[pred.group].contains(&rank) =>
                            {
                                Some(duration_ns)
                            }
                            _ => None,
                        }
                    })
                    .collect::<Vec<_>>();
                assert_eq!(before.len(), 1, "one matching decision per host {rank}");
                elapsed[rank as usize] = Some(before[0]);
            }
        }
    }
    (received, elapsed)
}

fn local_delay(bytes: u64) -> u64 {
    let tx = |n: u64| (n * 8 * 1_000_000_000).div_ceil(2_400_000_000_000);
    if bytes == 0 {
        0
    } else {
        50 + tx(bytes) + tx(bytes.div_ceil(2).min(9000))
    }
}

#[cfg(feature = "test")]
#[test]
fn zero_received_copies_add_no_local_expert_delay() {
    let name = "reduced-moe-imbalanced.toml";
    let t = fixture::moe_template("reduced")
        .replace(
            "[workload.template]",
            "[workload.template]\nexpert_routing='imbalanced'\nimbalanced={seed=11,zipf=1}",
        )
        .replace("sequence_length = 128", "sequence_length = 6")
        .replace("top_k = 2", "top_k = 1")
        .replace("hidden = 128", "hidden = 1024");
    let native = fixture::inspect(&fixture::scenario(name, &t));
    let (received, elapsed) = observed(&native.workload, 32, 2048);
    let zero = received
        .iter()
        .position(|&n| n == 0)
        .expect("seeded dispatch contains an empty expert-TP shard");
    let base = elapsed[zero].unwrap();
    for (duration, bytes) in elapsed.into_iter().zip(received) {
        let copies = bytes / 2048;
        assert_eq!(
            duration.unwrap(),
            base + 2 * local_delay(bytes) + local_delay(2 * copies),
            "rank receiving {copies} copies"
        );
    }
}
