//! Capture the actual image, including every entry, child, relay and exit wait.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config_with_witnesses;
use days_executor::{FlowGeneratorKind, GeneratorStatus, StageRole, run_scalar};
use serde_json::json;

const FIXTURE: &str = "tests/fixtures/tree_witness.toml";

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn tree_schedule() {
    let (image, inputs) = compile_config_with_witnesses(FIXTURE).unwrap();
    let result = run_scalar(&image, None).unwrap();
    assert!(result.pending_events.is_empty());
    let mut finished = 0;
    for host in &result.host_states {
        for (generator, stage) in host.generators_with_stages() {
            assert_eq!(generator.next_emission.status, GeneratorStatus::Finished);
            let stage = stage.unwrap();
            assert!(stage.activated && stage.dependencies.prerequisites_complete());
            finished += 1;
        }
    }
    assert_eq!(finished, 50);
    let host_of = inputs
        .routing
        .hosts
        .iter()
        .map(|host| (host.host_lp, host.host_id))
        .collect::<BTreeMap<_, _>>();
    let mut rows = BTreeMap::new();
    for host in &image.host_states {
        for (generator, stage) in host.generators_with_stages() {
            let stage = stage.unwrap();
            let id = generator.flow;
            let flow = &image.flows[id.0 as usize];
            assert_eq!(id, flow.id);
            let role = match stage.role {
                StageRole::Collective(s) => vec![
                    0,
                    s.collective_id,
                    s.group_size.into(),
                    s.rank.into(),
                    s.algorithm as u64,
                    s.declared_total_bytes,
                    s.phase as u64,
                    s.channel.into(),
                    s.step.into(),
                    s.chunk_policy as u64,
                    s.channel_policy as u64,
                    s.chunk_offset_bytes,
                    s.chunk_bytes,
                ],
                StageRole::Compute(s) => vec![
                    1,
                    s.compute_id,
                    s.group_size.into(),
                    s.rank.into(),
                    s.duration_ns,
                ],
            };
            let carrier = match generator.kind {
                FlowGeneratorKind::Tcp(t) => [0, t.total_bytes, t.mss_bytes],
                FlowGeneratorKind::Roce(r) => [1, r.pacer.total_bytes, r.pacer.mtu_bytes],
                FlowGeneratorKind::Constant(_) => [2, 0, 0],
                other => panic!("unexpected carrier {other:?}"),
            };
            let d = stage.dependencies;
            let row = json!({
                "role": role,
                "flow": [id.0, host_of[&flow.source], host_of[&flow.target], flow.source.0,
                    flow.target.0, flow.priority, flow.feedback_priority, u8::from(!flow.route.is_empty())],
                "carrier": carrier,
                "acks": d.local.iter(&image.stage_joins).map(|f| f.0).collect::<Vec<_>>(),
                "inbound": d.inbound.iter(&image.stage_joins).map(|f| f.0).collect::<Vec<_>>(),
                "progress": [d.inbound_predecessor_bytes, d.inbound_bytes_received, d.local_completed,
                    u8::from(stage.activated)],
            });
            assert!(rows.insert(id, row).is_none());
        }
    }
    assert_eq!(rows.len(), image.flows.len());
    let input = tempfile::NamedTempFile::new().unwrap();
    let groups = inputs.groups_csv.lines().skip(1).collect::<Vec<_>>();
    let mut capture = json!({"groups": groups, "rows": rows.into_values().collect::<Vec<_>>()});
    let check = |value: &serde_json::Value| {
        serde_json::to_writer(std::fs::File::create(input.path()).unwrap(), value).unwrap();
        Command::new("lake")
            .current_dir("proofs")
            .args(["env", "lean", "--run", "CheckTrees.lean"])
            .arg(input.path())
            .output()
            .unwrap()
    };
    let good = check(&capture);
    if let Ok(path) = std::env::var("TREE_WITNESS_JSON") {
        std::fs::copy(input.path(), path).unwrap();
    }
    let stdout = String::from_utf8_lossy(&good.stdout);
    assert!(
        good.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&good.stderr)
    );
    assert!(
        stdout.contains("PASS 40 tree transfers, 10 compute stages"),
        "{stdout}"
    );

    // Corrupt a child receipt, preserving both the shape and the wait count.
    let row = capture["rows"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["role"][6] == 4 && row["inbound"].as_array().unwrap().len() == 2)
        .unwrap();
    row["inbound"][1] = row["inbound"][0].clone();
    let bad = check(&capture);
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("tree schedule mismatch"));
    print!("{stdout}");
}
