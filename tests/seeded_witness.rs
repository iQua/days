//! Bind the Lean seeded-matrix proof to a lowered seeded all-to-all from a fresh config.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{RoutingSkew, StageRole, run_scalar};
use serde_json::json;

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn seeded_matrix() {
    let image = compile_config("tests/fixtures/seeded_witness.toml").unwrap();
    let result = run_scalar(&image, None).unwrap();
    assert!(result.pending_events.is_empty());
    assert_eq!(result.summary.dropped_packets, 0);
    let [entry] = image.seeded_all_to_alls[..] else {
        panic!("one seeded collective")
    };
    let m = entry.matrix;
    let ranks = 4;
    let bytes = m.bytes(ranks).unwrap();
    let received = m.received_copies(ranks).unwrap();

    // Read every lowered stage of the collective: its rank, step, bytes and target host.
    let mut stages = Vec::new();
    let mut rank_of = BTreeMap::new();
    for state in &image.host_states {
        for (generator, stage) in state.generators_with_stages() {
            let Some(stage) = stage else { continue };
            let StageRole::Collective(id) = stage.role else {
                continue;
            };
            assert_eq!(id.collective_id, entry.collective_id);
            assert_eq!(id.group_size, 4);
            let flow = &image.flows[generator.flow.0 as usize];
            rank_of.insert(flow.source, u64::from(id.rank));
            stages.push((id.rank, id.step, flow.target, id.chunk_bytes));
        }
    }
    let mut stages = stages
        .into_iter()
        .map(|(rank, step, target, chunk)| {
            [u64::from(rank), u64::from(step), rank_of[&target], chunk]
        })
        .collect::<Vec<_>>();
    stages.sort_unstable();

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "seed": m.seed,
            "matrix": m.matrix,
            "group": m.group,
            "transpose": m.transpose,
            "experts": m.experts,
            "topk": m.topk,
            "tokens": m.tokens,
            "bytesPerCopy": m.bytes_per_copy,
            "zipf": m.skew == RoutingSkew::Zipf1,
            "ranks": ranks,
            "bytes": bytes,
            "received": received,
            "stages": stages,
        }),
    )
    .unwrap();
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckSeeded.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(stdout.contains("PASS 9 seeded stages"), "{stdout}");
    print!("{stdout}");
}
