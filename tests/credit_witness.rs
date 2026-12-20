//! Check per-link credit conservation at unedited Scalar cuts with Lean.
//! Each credited link's grant is split between its free balance, data in
//! flight on it, packets waiting at every downstream queue fed by it, the
//! batched debt of those queues and the returns in flight back to it.

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, LinkId, NodeId, NodeKind, PacketDescriptor, PacketKind, RunResult,
    SimulationImage, run_scalar, validate,
};
use serde_json::{Value, json};

fn packet(run: &RunResult, id: u64) -> &PacketDescriptor {
    run.resident_packets.iter().find(|p| p.id.0 == id).unwrap()
}

/// Run the Lean checker on the capture and require its pass line.
fn check(script: &str, expected: &str, capture: &Value) {
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), capture).unwrap();
    let result = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", script])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success() && stdout.lines().any(|line| line == expected),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
}

/// The link a non-control packet crossed to reach the queue owned by `at`.
fn incoming(image: &SimulationImage, p: &PacketDescriptor, at: NodeId) -> Option<LinkId> {
    let flow = &image.flows[p.flow.0 as usize];
    let route = if p.kind.is_data() {
        &flow.route
    } else {
        &flow.reverse_route
    };
    route
        .windows(2)
        .find(|w| image.links[w[1].0 as usize].source == at)
        .map(|w| w[0])
}

fn control(p: &PacketDescriptor) -> bool {
    matches!(p.kind, PacketKind::CreditReturn(_) | PacketKind::Pfc(_))
}

fn cut(image: &SimulationImage, time: u64) -> Value {
    let run: RunResult = run_scalar(image, Some(time)).unwrap();
    let checkpoint = SimulationImage {
        host_states: run.host_states.clone(),
        switch_states: run.switch_states.clone(),
        initial_events: run.pending_events.clone(),
        initial_packets: run.resident_packets.clone(),
        ..image.clone()
    };
    validate(&checkpoint, Backend::Scalar).unwrap();
    let arrivals: Vec<_> = run
        .pending_events
        .iter()
        .filter(|e| e.kind == EventKind::RemoteArrival)
        .map(|e| (e.target, packet(&run, e.payload.0)))
        .collect();
    let mut rows = Vec::new();
    for link in &image.links {
        let owner = image.nodes[link.source.0 as usize];
        let slot = owner.state_slot as usize;
        let egress = match owner.kind {
            NodeKind::Host => (run.host_states[slot].egress_link == link.id)
                .then(|| run.host_states[slot].credit_state().copied())
                .flatten(),
            NodeKind::Switch => run.switch_states[slot]
                .queues
                .iter()
                .find(|q| q.egress_link == Some(link.id))
                .and_then(|q| q.credit_state())
                .and_then(|c| c.egress),
        };
        let Some(egress) = egress else { continue };
        let mut pools = Vec::new();
        let mut waiting = Vec::new();
        for node in image.nodes.iter().filter(|n| n.kind == NodeKind::Switch) {
            for queue in &run.switch_states[node.state_slot as usize].queues {
                let Some(credit) = queue.credit_state() else {
                    continue;
                };
                for tracker in credit
                    .ingresses
                    .iter()
                    .filter(|i| i.controlled_link == link.id)
                {
                    pools.push([
                        tracker.occupancy_units,
                        tracker.pending_return_units,
                        tracker.coalesce_units,
                    ]);
                    waiting.push(
                        queue
                            .queue
                            .iter()
                            .map(|id| packet(&run, id.0))
                            .filter(|p| incoming(image, p, node.id) == Some(link.id))
                            .map(|p| p.size_bytes)
                            .collect::<Vec<_>>(),
                    );
                }
            }
        }
        let forward: Vec<_> = arrivals
            .iter()
            .filter(|(at, p)| !control(p) && incoming(image, p, *at) == Some(link.id))
            .map(|(_, p)| p.size_bytes)
            .collect();
        let returns: Vec<_> = arrivals
            .iter()
            .filter_map(|(_, p)| match p.kind {
                PacketKind::CreditReturn(h) if h.controlled_link == link.id => Some(h.credits),
                _ => None,
            })
            .collect();
        rows.push(json!({
            "link": link.id.0, "units": egress.initial_credits, "quantum": egress.unit_bytes,
            "free": egress.available_credits, "forward": forward, "pools": pools,
            "waiting": waiting, "returns": returns,
        }));
    }
    json!({ "time": time, "links": rows })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn credit_witness() {
    let image = compile_config("tests/credit_witness.toml").unwrap();
    let times: Vec<u64> = std::env::var("CREDIT_WITNESS_TIMES")
        .map(|s| s.split(',').map(|t| t.parse().unwrap()).collect())
        .unwrap_or_else(|_| vec![400, 1000, 1500]);
    let cuts: Vec<Value> = times.iter().map(|&t| cut(&image, t)).collect();
    let capture = json!({ "cuts": cuts });
    println!("capture={capture}");
    check(
        "../tests/CheckCredit.lean",
        "PASS credit conservation at 3 cuts",
        &capture,
    );
}
