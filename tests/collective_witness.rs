//! Bind the Lean collective expansion proof to the stages lowered from a fresh config.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config_with_witnesses;
use days_executor::{
    CollectiveAlgorithm, CollectiveChunkPolicy, CollectivePhase, FlowId, StagePredecessors,
    StageRole, run_scalar,
};
use serde_json::json;

const FIXTURE: &str = "tests/fixtures/collective_witness.toml";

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

fn ids(text: &str) -> Vec<u64> {
    text.split(';')
        .filter(|id| !id.is_empty())
        .map(|id| id.parse().unwrap())
        .collect()
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn collective_stages() {
    let (image, inputs) = compile_config_with_witnesses(FIXTURE).unwrap();
    let run = run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());

    // Each collective's declaration, by its group id: algorithm, ranks (hosts), declared total,
    // chunk policy and channel rings (rank orders).
    let mut groups = BTreeMap::new();
    let mut lines = inputs.groups_csv.lines();
    let header = lines.next().unwrap().split(',').collect::<Vec<_>>();
    let column = |name: &str| header.iter().position(|h| *h == name).unwrap();
    for line in lines {
        let fields = line.split(',').collect::<Vec<_>>();
        if fields[column("group_kind")] != "collective" {
            continue;
        }
        let id: u64 = fields[column("group_id")].parse().unwrap();
        let channels = fields[column("channels")]
            .split('|')
            .filter(|ring| !ring.is_empty())
            .map(ids)
            .collect::<Vec<_>>();
        let algorithm = match fields[column("algorithm")] {
            "allgather" => 0,
            "reduce_scatter" => 1,
            "ring_allreduce" => 2,
            "all_to_all" => 3,
            "send_recv" => 4,
            other => panic!("unknown algorithm {other}"),
        };
        let uniform = fields[column("chunk")] == "uniform_floor";
        groups.insert(
            id,
            (
                ids(fields[column("hosts")]),
                fields[column("total_bytes")].parse::<u64>().unwrap(),
                channels,
                algorithm,
                uniform,
            ),
        );
    }

    // Physical host of each host node.
    let host_of = inputs
        .routing
        .hosts
        .iter()
        .map(|host| (host.host_lp, host.host_id))
        .collect::<BTreeMap<_, _>>();

    // Every collective stage: its position, target rank, chunk and in-collective predecessors.
    let mut position = BTreeMap::new();
    let mut records = Vec::new();
    for state in &image.host_states {
        for (generator, stage) in state.generators_with_stages() {
            let Some(stage) = stage else { continue };
            let StageRole::Collective(id) = stage.role else {
                continue;
            };
            position.insert(generator.flow, id);
            records.push((generator.flow, id, stage.dependencies));
        }
    }
    let at = |flow: FlowId| {
        let id = position[&flow];
        [phase(id.phase), u64::from(id.rank), u64::from(id.step)]
    };
    let mut collectives = BTreeMap::<u64, Vec<Vec<u64>>>::new();
    for (flow, id, deps) in records {
        let (hosts, total, _, algorithm, uniform) = &groups[&id.collective_id];
        assert_eq!(id.declared_total_bytes, *total);
        assert_eq!(u64::from(id.group_size), hosts.len() as u64);
        let code = match id.algorithm {
            CollectiveAlgorithm::AllGather => 0,
            CollectiveAlgorithm::ReduceScatter => 1,
            CollectiveAlgorithm::RingAllReduce => 2,
            CollectiveAlgorithm::AllToAll => 3,
            CollectiveAlgorithm::SendRecv => 4,
            CollectiveAlgorithm::RecursiveAllReduce
            | CollectiveAlgorithm::RecursiveReduceScatter
            | CollectiveAlgorithm::RecursiveAllGather
            | CollectiveAlgorithm::NvlsAllReduce
            | CollectiveAlgorithm::Broadcast
            | CollectiveAlgorithm::HierarchicalAllReduce
            | CollectiveAlgorithm::TreeAllReduce => {
                unreachable!("no tree, broadcast, hierarchy or recursive exchange in this fixture")
            }
        };
        assert_eq!(code, *algorithm);
        assert_eq!(
            id.chunk_policy == CollectiveChunkPolicy::UniformFloor,
            *uniform
        );
        let descriptor = &image.flows[flow.0 as usize];
        let rank_of = |node| {
            let host = host_of[&node];
            hosts.iter().position(|&h| h == host).unwrap() as u64
        };
        assert_eq!(rank_of(descriptor.source), u64::from(id.rank));
        let mut row = vec![
            phase(id.phase),
            u64::from(id.channel),
            u64::from(id.rank),
            u64::from(id.step),
            rank_of(descriptor.target),
            id.chunk_offset_bytes,
            id.chunk_bytes,
        ];
        // Every all-to-all pair and the send/recv are roots; a ring's roots are step one of its
        // first phase.
        let root = match id.algorithm {
            CollectiveAlgorithm::AllToAll | CollectiveAlgorithm::SendRecv => true,
            CollectiveAlgorithm::RingAllReduce => {
                id.step == 1 && id.phase == CollectivePhase::ReduceScatter
            }
            _ => id.step == 1,
        };
        if root {
            row.push(0);
        } else {
            let (StagePredecessors::One(own), StagePredecessors::One(inbound)) =
                (deps.local, deps.inbound)
            else {
                panic!("a later ring stage waits for one local and one inbound stage")
            };
            row.push(1);
            row.extend(at(own));
            row.extend(at(inbound));
            row.push(deps.inbound_predecessor_bytes);
        }
        collectives.entry(id.collective_id).or_default().push(row);
    }
    // Every declaration as the fixture writes it: algorithm, rank count, size, and the lists and
    // chunk policy it declares (`null` when omitted). Set members are declared one by one.
    let source: toml::Value = toml::from_str(&std::fs::read_to_string(FIXTURE).unwrap()).unwrap();
    let list = |value: Option<&toml::Value>| {
        value.map(|rows| {
            rows.as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_integer().unwrap() as u64)
                .collect::<Vec<_>>()
        })
    };
    let code = |name: &str| match name {
        "AllGather" => 0,
        "ReduceScatter" => 1,
        "RingAllReduce" => 2,
        "AllToAll" => 3,
        "SendRecv" => 4,
        other => panic!("unknown collective type {other}"),
    };
    let mut declarations = Vec::new();
    for table in source["collective"].as_array().unwrap() {
        declarations.push(json!({
            "algorithm": code(table["collective_type"].as_str().unwrap()),
            "n": table["flow_count"].as_integer().unwrap(),
            "total": table["traffic"]["size"].as_integer().unwrap(),
            "sources": list(table.get("sources")),
            "sinks": list(table.get("sinks")),
            "channels": table.get("channels").map(|rings| rings.as_array().unwrap().iter()
                .map(|ring| list(Some(ring)).unwrap()).collect::<Vec<_>>()),
            "chunk": table.get("chunk").map(|chunk| match chunk.as_str().unwrap() {
                "EqualRemainderLast" => 0,
                "UniformFloor" => 1,
                _ => 2,
            }),
        }));
    }
    for set in source["collective_set"].as_array().unwrap() {
        for member in 0..set["collective_count"].as_integer().unwrap() as usize {
            declarations.push(json!({
                "algorithm": code(set["collective_type"].as_str().unwrap()),
                "n": set["flow_count"].as_integer().unwrap(),
                "total": set["traffic"]["size"].as_integer().unwrap(),
                "sources": set.get("sources").map(|rows| list(Some(&rows[member])).unwrap()),
                "sinks": set.get("sinks").map(|rows| list(Some(&rows[member])).unwrap()),
                "channels": null,
                "chunk": null,
            }));
        }
    }
    let hosts = list(Some(&source["hosts"])).unwrap();

    // Every lowered flow's descriptor beside the flow it describes: source and target hosts,
    // priority and whether it crosses the fabric, then the identity, the two nodes, the priority
    // and the feedback priority.
    let node_of = host_of
        .iter()
        .map(|(&node, &host)| (host, node))
        .collect::<BTreeMap<_, _>>();
    let descriptors = image
        .flows
        .iter()
        .map(|flow| {
            vec![
                host_of[&flow.source],
                host_of[&flow.target],
                u64::from(flow.priority),
                u64::from(!flow.route.is_empty()),
                flow.id.0,
                flow.source.0,
                flow.target.0,
                u64::from(flow.priority),
                u64::from(flow.feedback_priority),
            ]
        })
        .collect::<Vec<_>>();
    let nodes = node_of
        .iter()
        .map(|(&host, node)| vec![host, node.0])
        .collect::<Vec<_>>();

    let captured = groups
        .iter()
        .map(|(id, (hosts, total, channels, algorithm, uniform))| {
            let mut stages = collectives.remove(id).unwrap_or_default();
            stages.sort_unstable();
            json!({
                "algorithm": algorithm,
                "n": hosts.len(),
                "total": total,
                "uniform": uniform,
                "channels": channels,
                "stages": stages,
            })
        })
        .collect::<Vec<_>>();

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "groups": captured,
            "hosts": hosts,
            "declarations": declarations,
            "descriptors": descriptors,
            "nodes": nodes,
        }),
    )
    .unwrap();
    if let Ok(path) = std::env::var("COLLECTIVE_WITNESS_JSON") {
        std::fs::copy(input.path(), path).unwrap();
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckCollective.lean"])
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
        stdout.contains("PASS 85 collective stages, 7 declarations, 89 descriptors"),
        "{stdout}"
    );
    print!("{stdout}");
}
