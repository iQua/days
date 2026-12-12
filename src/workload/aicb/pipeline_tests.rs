use crate::scenario::workload::{Algorithm, OperationKind, Workload};
use crate::workload::aicb::tests::compile_trace;
use days_executor::{GeneratorStatus, run_scalar};

fn pipeline(delay: usize, optimizer: bool, blocks: usize, flows: usize) -> Workload {
    let records = 1 + blocks + usize::from(optimizer);
    let mut trace = format!(
        "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 8 pp: 2 \
         vpp: 1 ga: {blocks} all_gpus: 32 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 1024\n\
         {records}\n\
         grad_norm -1 1 NONE 0 1 NONE 0 1 NONE 0 100\n"
    );
    let layer = format!("layer -1 {delay} ALLTOALL_EP 4096 1 NONE 0 1 NONE 0 100\n");
    trace.push_str(&layer.repeat(blocks));
    if optimizer {
        trace.push_str("optimizer1 -1 1 NONE 0 1 NONE 0 1 NONE 0 100\n");
    }
    let config: toml::Table = toml::from_str(include_str!(
        "../../../tests/fixtures/aicb/reduced-dense-megatron.toml"
    ))
    .unwrap();
    let (ir, image) = compile_trace(config, &trace);
    assert_eq!(image.flows.len(), flows);
    let run = run_scalar(&image, None).unwrap();
    // Four EP8 groups with 32 cross-server pairs, plus two sets of 16 transfers.
    assert_eq!(
        run.summary.received_bytes,
        blocks as u128 * (4 * 32 * 512 + 2 * 16 * 1024)
    );
    assert!(run.pending_events.is_empty());
    assert!(
        run.host_states
            .iter()
            .flat_map(|host| host.generators_with_stages())
            .all(|(generator, _)| generator.next_emission.status == GeneratorStatus::Finished)
    );
    ir
}

#[test]
fn pipeline_collective_follows_its_local_compute_and_matching_receives() {
    for delay in [1, 0] {
        let ir = pipeline(delay, true, 1, 368 + 16 * delay);
        let mut checked = 0;
        for op in &ir.operations {
            let ranks = &ir.groups[op.group];
            if ranks[0] < 16
                || !matches!(&op.kind, OperationKind::Collective(c) if c.algorithm == Algorithm::AllToAll)
            {
                continue;
            }
            let anchor = &ir.operations[op.after[0]];
            let expected = if delay == 0 { 2 } else { 1 };
            assert_eq!(
                anchor.kind,
                OperationKind::Compute {
                    duration_ns: expected
                }
            );
            if delay == 0 {
                let receives = &op.after[1..];
                assert_eq!(receives.len(), ranks.len());
                for (&id, &rank) in receives.iter().zip(ranks) {
                    assert_eq!(ir.groups[ir.operations[id].group], [rank - 16, rank]);
                }
            } else {
                assert_eq!(op.after.len(), 1);
                assert_eq!(anchor.after.len(), 17);
            }
            checked += 1;
        }
        assert_eq!(checked, 2);
    }
}

#[test]
fn adjacent_pipeline_send_and_receive_both_gate_terminal_compute() {
    for delay in [1, 0] {
        let ir = pipeline(delay, false, 1, 352 + 16 * delay);
        let terminal = ir
            .operations
            .iter()
            .find(|op| {
                ir.groups[op.group][0] == 0
                    && matches!(op.kind, OperationKind::Compute { duration_ns: 7 })
            })
            .unwrap();
        assert_eq!(terminal.after.len(), 32);
        for rank in 0..16 {
            let transfer = |i: usize| &ir.groups[ir.operations[terminal.after[i]].group];
            assert_eq!(*transfer(rank), [rank as u64, rank as u64 + 16]);
            assert_eq!(*transfer(16 + rank), [rank as u64 + 16, rank as u64]);
        }
    }
}

#[test]
fn next_microbatch_can_start_immediately_after_send() {
    let ir = pipeline(0, false, 2, 672);
    let mut checked = 0;
    for op in &ir.operations {
        let ranks = &ir.groups[op.group];
        if ranks[0] < 16
            && matches!(&op.kind, OperationKind::Collective(c) if c.algorithm == Algorithm::AllToAll)
        {
            checked += 1;
            if checked > 2 {
                assert_eq!(op.after.len(), ranks.len() + 1);
                for (&id, &rank) in op.after[1..].iter().zip(ranks) {
                    assert_eq!(ir.groups[ir.operations[id].group], [rank, rank + 16]);
                }
            }
        }
    }
    assert_eq!(checked, 4);
}
