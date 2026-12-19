//! Bind the Lean NVLink proof to the notifies, lanes, timers and folded rings lowered from two
//! fresh rail configs, one per NVLink delay model.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config_with_witnesses;
use days::topos::build::{TopologyProfile, build_graph_with_profile};
use days_executor::{
    EventKind, FlowGeneratorKind, GeneratorStatus, NodeKind, StageRole, run_scalar,
};
use serde_json::{Value, json};

const FIXTURES: [&str; 2] = [
    "tests/fixtures/nvlink_witness_port.toml",
    "tests/fixtures/nvlink_witness_load.toml",
];

/// The rows of a witness CSV, by column name.
fn rows(csv: &str) -> Vec<BTreeMap<&str, &str>> {
    let mut lines = csv.lines();
    let header = lines.next().unwrap().split(',').collect::<Vec<_>>();
    lines
        .map(|line| header.iter().copied().zip(line.split(',')).collect())
        .collect()
}

fn numbers(list: &str) -> Vec<u64> {
    list.split(';')
        .filter(|item| !item.is_empty())
        .map(|item| item.parse().unwrap())
        .collect()
}

/// A ring view as the fold reads it: ring, all-reduce, declared channels, bytes, MTU, offset,
/// gated, then the hosts.
fn ring(group: &BTreeMap<&str, &str>) -> Vec<u64> {
    let algorithm = group["algorithm"];
    let channels = group["channels"];
    let mut view = vec![
        u64::from(matches!(
            algorithm,
            "ring_allreduce" | "allgather" | "reduce_scatter"
        )),
        u64::from(algorithm == "ring_allreduce"),
        if channels.is_empty() {
            0
        } else {
            channels.split('|').count() as u64
        },
        group["total_bytes"].parse().unwrap(),
        group["mtu"].parse().unwrap(),
        group["start_ns"].parse().unwrap(),
        u64::from(!group["after_hex"].is_empty()),
    ];
    view.extend(numbers(group["hosts"]));
    view
}

fn capture(fixture: &str) -> Value {
    let (_, _, profile) = build_graph_with_profile(fixture).unwrap();
    let TopologyProfile::Rail(rail) = profile else {
        panic!("a rail fabric")
    };
    let (image, inputs) = compile_config_with_witnesses(fixture).unwrap();
    let run = run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());

    let groups = rows(&inputs.groups_csv);
    let collective = |id: u64| {
        groups
            .iter()
            .find(|group| {
                group["group_kind"] == "collective" && group["group_id"] == id.to_string()
            })
            .unwrap()
    };
    // The messages NVLink lowering reads, in flow order.
    let mut messages = Vec::new();
    for (index, stage) in rows(&inputs.stages_csv).iter().enumerate() {
        assert_eq!(stage["flow_id"], index.to_string());
        if stage["group_kind"] != "collective" {
            messages.push(vec![]);
            continue;
        }
        let group = collective(stage["group_id"].parse().unwrap());
        messages.push(vec![
            stage["src"].parse::<u64>().unwrap(),
            stage["dst"].parse().unwrap(),
            u64::from(group["algorithm"] == "all_to_all"),
            stage["group_id"].parse().unwrap(),
            stage["rank"].parse().unwrap(),
            stage["chunk_bytes"].parse().unwrap(),
            group["mtu"].parse().unwrap(),
        ]);
    }
    assert_eq!(messages.len(), image.flows.len());

    // Each stage notify's generator: its lane, lead, collective offset, root flag and start.
    let mut notifies = BTreeMap::new();
    // Every rank's compute delay, by compute group, from the image.
    let mut computes = BTreeMap::<u64, u64>::new();
    for host in &image.host_states {
        for (generator, stage) in host.generators_with_stages() {
            if let Some(StageRole::Compute(compute)) = stage.map(|stage| stage.role) {
                let previous = computes.insert(compute.compute_id, compute.duration_ns);
                assert!(previous.is_none_or(|delay| delay == compute.duration_ns));
            }
            let (FlowGeneratorKind::Constant(timer), Some(stage)) = (generator.kind, stage) else {
                continue;
            };
            let StageRole::Collective(identity) = stage.role else {
                continue;
            };
            let emission = generator.next_emission;
            let status = match emission.status {
                GeneratorStatus::Blocked => 0,
                GeneratorStatus::Stopped => 1,
                GeneratorStatus::Scheduled => 2,
                other => panic!("a lowered notify is never {other:?}"),
            };
            let offset = collective(identity.collective_id)["start_ns"]
                .parse::<u64>()
                .unwrap();
            notifies.insert(
                generator.flow.0,
                vec![
                    timer.first_departure_ns,
                    timer.interval_ns,
                    offset,
                    u64::from(stage.activated),
                    status,
                    emission.departure_time_ns,
                ],
            );
        }
    }
    let notifies = (0..image.flows.len() as u64)
        .map(|flow| notifies.get(&flow).cloned().unwrap_or_default())
        .collect::<Vec<_>>();

    // The host-to-host lanes.
    let mut lanes = image
        .channels
        .iter()
        .filter(|channel| {
            channel.event_kind == EventKind::RemoteArrival
                && image.nodes[channel.source.0 as usize].kind == NodeKind::Host
                && image.nodes[channel.target.0 as usize].kind == NodeKind::Host
        })
        .map(|channel| vec![channel.source.0, channel.target.0, channel.min_delay_ns])
        .collect::<Vec<_>>();
    lanes.sort_unstable();

    // Every collective as the fold read it: the remaining collectives, then the folded rings
    // with their delays.
    let mut rings = Vec::new();
    let mut folds = Vec::new();
    for group in &groups {
        match group["group_kind"] {
            "collective" => {
                rings.push(ring(group));
                folds.push(vec![]);
            }
            "folded" => {
                rings.push(ring(group));
                let delay = computes[&group["group_id"].parse::<u64>().unwrap()];
                assert_eq!(group["duration_ns"], delay.to_string());
                folds.push(vec![delay]);
            }
            _ => {}
        }
    }
    json!({
        "profile": [
            rail.gpus,
            rail.gpus_per_server,
            rail.nvlink_rate_bps,
            rail.nvlink_delay_ns,
            u64::from(rail.nvlink_delay_model == days::topos::config::NvlinkDelayModel::Load),
        ],
        "stop": image.stop_time_ns,
        "messages": messages,
        "notifies": notifies,
        "lanes": lanes,
        "rings": rings,
        "folds": folds,
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn nvlink_lowering() {
    let capture = json!(FIXTURES.map(capture));
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &capture).unwrap();
    if std::env::var_os("NVLINK_WITNESS_PRINT").is_some() {
        println!("{capture}");
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckNvlink.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(stdout.contains("PASS 78 NVLink flows"), "{stdout}");
    print!("{stdout}");
}
