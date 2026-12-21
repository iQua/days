//! Bind the Lean dependency proofs to the entry waits lowered from a fresh config: every
//! collective root and compute stage of `tests/fixtures/dependency_witness.toml`, with the
//! groups its plan declares, goes to `proofs/CheckDependency.lean`.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config_with_witnesses;
use days_executor::{
    CollectiveAlgorithm, CollectivePhase, FlowId, StagePredecessors, StageRole, run_scalar,
};
use serde_json::{Value, json};

const FIXTURE: &str = "tests/fixtures/dependency_witness.toml";

fn phase(phase: CollectivePhase) -> u64 {
    match phase {
        CollectivePhase::ReduceScatter => 0,
        CollectivePhase::AllGather => 1,
        CollectivePhase::AllToAll => 2,
        CollectivePhase::SendRecv => 3,
        CollectivePhase::Reduce | CollectivePhase::Broadcast => {
            unreachable!("no tree in this fixture")
        }
    }
}

fn numbers(text: &str) -> Vec<u64> {
    text.split(';')
        .filter(|value| !value.is_empty())
        .map(|value| value.parse().unwrap())
        .collect()
}

/// A hex-encoded group name (`0x…`).
fn name(hex: &str) -> String {
    let hex = hex.strip_prefix("0x").unwrap();
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).unwrap())
        .collect::<Vec<_>>();
    String::from_utf8(bytes).unwrap()
}

/// One stage group as `groups.csv` declares it.
struct Declared {
    name: String,
    hosts: Vec<u64>,
    after: Vec<String>,
    collective: Option<(u64, u64, u64, Vec<Vec<u64>>)>,
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn dependency_entries() {
    let (image, inputs) = compile_config_with_witnesses(FIXTURE).unwrap();
    let run = run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());

    // The plan: each group's name, hosts in rank order, `after` names and, for a collective, its
    // algorithm, size, chunk policy (0 EqualRemainderLast, 1 UniformFloor, 2 seeded) and channel
    // rings (rank orders). Collectives and compute groups are keyed by kind and identity.
    let mut lines = inputs.groups_csv.lines();
    let header = lines.next().unwrap().split(',').collect::<Vec<_>>();
    let column = |label: &str| header.iter().position(|h| *h == label).unwrap();
    let mut groups = BTreeMap::new();
    for line in lines {
        let fields = line.split(',').collect::<Vec<_>>();
        let kind = fields[column("group_kind")];
        let id: u64 = fields[column("group_id")].parse().unwrap();
        let after = fields[column("after_hex")]
            .split(';')
            .filter(|hex| !hex.is_empty())
            .map(name)
            .collect();
        let collective = match kind {
            "compute" => None,
            "collective" => Some((
                match fields[column("algorithm")] {
                    "allgather" => 0,
                    "reduce_scatter" => 1,
                    "ring_allreduce" => 2,
                    "all_to_all" => 3,
                    "send_recv" => 4,
                    other => panic!("unknown algorithm {other}"),
                },
                fields[column("total_bytes")].parse().unwrap(),
                match fields[column("chunk")] {
                    "equal_remainder_last" => 0,
                    "uniform_floor" => 1,
                    "seeded" => 2,
                    other => panic!("unknown chunk policy {other}"),
                },
                fields[column("channels")]
                    .split('|')
                    .filter(|ring| !ring.is_empty())
                    .map(numbers)
                    .collect(),
            )),
            other => panic!("unexpected group kind {other}"),
        };
        groups.insert(
            (kind == "compute", id),
            Declared {
                name: name(fields[column("name_hex")]),
                hosts: numbers(fields[column("hosts")]),
                after,
                collective,
            },
        );
    }

    let host_of = inputs
        .routing
        .hosts
        .iter()
        .map(|host| (host.host_lp, host.host_id))
        .collect::<BTreeMap<_, _>>();
    let mut stages = BTreeMap::new();
    for state in &image.host_states {
        for (generator, stage) in state.generators_with_stages() {
            if let Some(stage) = stage {
                stages.insert(generator.flow, stage);
            }
        }
    }

    // A predecessor flow as a specification key: a compute group's name and rank, or a
    // collective stage's name and position. Its bytes are the stage's message size.
    let key = |flow: FlowId| -> (Value, u64) {
        match stages[&flow].role {
            StageRole::Compute(compute) => {
                let group = &groups[&(true, compute.compute_id)];
                (
                    json!({"group": group.name, "compute": true, "phase": 0, "channel": 0,
                           "rank": compute.rank, "step": 0}),
                    0,
                )
            }
            StageRole::Collective(id) => {
                let group = &groups[&(false, id.collective_id)];
                (
                    json!({"group": group.name, "compute": false, "phase": phase(id.phase),
                           "channel": id.channel, "rank": id.rank, "step": id.step}),
                    id.chunk_bytes,
                )
            }
        }
    };
    let flows = |predecessors: StagePredecessors| -> Vec<FlowId> {
        match predecessors {
            StagePredecessors::None => Vec::new(),
            StagePredecessors::One(flow) => vec![flow],
            StagePredecessors::Join { first, count } => {
                image.stage_joins[first as usize..(first + count) as usize].to_vec()
            }
        }
    };

    // Each seeded all-to-all's pair sizes, row-major, from its lowered stages.
    let mut pairs = BTreeMap::<u64, Vec<u64>>::new();
    let mut entries = Vec::new();
    for (&flow, stage) in &stages {
        let descriptor = &image.flows[flow.0 as usize];
        let (group, rank, root) = match stage.role {
            StageRole::Compute(compute) => {
                (&groups[&(true, compute.compute_id)], compute.rank, true)
            }
            StageRole::Collective(id) => {
                let group = &groups[&(false, id.collective_id)];
                if id.algorithm == CollectiveAlgorithm::AllToAll {
                    let n = group.hosts.len();
                    let target = group
                        .hosts
                        .iter()
                        .position(|&h| h == host_of[&descriptor.target])
                        .unwrap();
                    pairs
                        .entry(id.collective_id)
                        .or_insert_with(|| vec![0; n * n])[id.rank as usize * n + target] =
                        id.chunk_bytes;
                }
                let root = match id.algorithm {
                    CollectiveAlgorithm::AllToAll | CollectiveAlgorithm::SendRecv => true,
                    _ => id.step == 1 && id.phase == stage_first_phase(id.algorithm),
                };
                (group, id.rank, root)
            }
        };
        if !root {
            continue;
        }
        let host = group.hosts[rank as usize];
        assert_eq!(host_of[&descriptor.source], host);
        let locals = flows(stage.dependencies.local)
            .into_iter()
            .map(|flow| key(flow).0)
            .collect::<Vec<_>>();
        let inbound = flows(stage.dependencies.inbound)
            .into_iter()
            .map(|flow| {
                let (key, bytes) = key(flow);
                json!({"key": key, "bytes": bytes})
            })
            .collect::<Vec<_>>();
        entries.push(json!({
            "group": group.name,
            "host": host,
            "locals": locals,
            "inbound": inbound,
            "bytes": stage.dependencies.inbound_predecessor_bytes,
        }));
    }

    let plan = groups
        .iter()
        .map(|(&(compute, id), group)| {
            let (algorithm, total, chunk, channels) =
                group.collective.clone().unwrap_or((0, 0, 0, Vec::new()));
            json!({
                "label": group.name,
                "hosts": group.hosts,
                "after": group.after,
                "compute": compute,
                "algorithm": algorithm,
                "total": total,
                "chunk": chunk,
                "channels": channels,
                "pairs": pairs.get(&id).filter(|_| !compute).cloned().unwrap_or_default(),
            })
        })
        .collect::<Vec<_>>();

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({"groups": plan, "entries": entries}),
    )
    .unwrap();
    if let Ok(path) = std::env::var("DEPENDENCY_WITNESS_JSON") {
        std::fs::copy(input.path(), path).unwrap();
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckDependency.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(
        stdout.contains("PASS 39 entry waits, 12 groups"),
        "{stdout}"
    );
    print!("{stdout}");
}

/// A ring's first phase: the reduce-scatter of an all-reduce, otherwise its only phase.
fn stage_first_phase(algorithm: CollectiveAlgorithm) -> CollectivePhase {
    match algorithm {
        CollectiveAlgorithm::RingAllReduce | CollectiveAlgorithm::ReduceScatter => {
            CollectivePhase::ReduceScatter
        }
        _ => CollectivePhase::AllGather,
    }
}
