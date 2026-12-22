//! Run the extracted `TransitionState::new` in Lean on a checkpoint of a real Scalar run.
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, NodeKind, ObservationMode, PacketKind, SimulationImage,
    run_scalar_with_observations, validate,
};
use serde_json::json;

/// The state of `config` after a Scalar run up to `horizon_ns`, as an image to resume from.
fn checkpoint(config: &str, horizon_ns: u64) -> SimulationImage {
    let mut image = compile_config(config).unwrap();
    let run =
        run_scalar_with_observations(&image, Some(horizon_ns), ObservationMode::Full).unwrap();
    image.host_states = run.host_states;
    image.switch_states = run.switch_states;
    image.initial_packets = run.resident_packets;
    image.initial_events = run.pending_events;
    image
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn constructor_on_a_checkpoint() {
    let image = checkpoint("configs/benchmarks/evaluation/tcp_loss_k4.toml", 1_300);
    validate(&image, Backend::Scalar).unwrap();
    // A run that stops before its first event returns the state it started from.
    let first = image
        .initial_events
        .iter()
        .map(|e| e.key.time_ns)
        .min()
        .unwrap();
    let start = run_scalar_with_observations(&image, Some(first), ObservationMode::Full).unwrap();
    assert!(start.host_states == image.host_states && start.switch_states == image.switch_states);
    assert_eq!(start.pending_events, image.initial_events);
    assert!(
        image
            .switch_states
            .iter()
            .all(|state| state.queues.len() == 1)
    );

    let ids = |queue: &std::collections::VecDeque<_>| {
        queue
            .iter()
            .map(|p: &days_executor::PayloadId| p.0)
            .collect::<Vec<_>>()
    };
    let hosts: Vec<_> = image
        .host_states
        .iter()
        .map(|s| (ids(&s.queue), s.in_service.map(|p| p.0), s.next_origin_seq))
        .collect();
    let switches: Vec<_> = image
        .switch_states
        .iter()
        .map(|s| {
            let queue = &s.queues[0];
            (
                ids(&queue.queue),
                queue.in_service.map(|p| p.0),
                s.next_origin_seq,
            )
        })
        .collect();
    let (arrivals, others): (Vec<_>, Vec<_>) = image
        .initial_events
        .iter()
        .partition(|e| matches!(e.kind, EventKind::PacketArrival | EventKind::RemoteArrival));
    let payloads =
        |events: &[&days_executor::Event]| events.iter().map(|e| e.payload.0).collect::<Vec<_>>();

    // The table by its definition, without the constructor: a TCP segment that nothing places is
    // only the sender's record.
    let mut placed: BTreeSet<u64> = payloads(&arrivals).into_iter().collect();
    let mut sends = BTreeMap::<u64, u64>::new();
    for (queue, busy, _) in hosts.iter().chain(&switches) {
        placed.extend(queue);
        placed.extend(busy);
        if let Some(payload) = busy {
            *sends.entry(*payload).or_default() += 1;
        }
    }
    let resident: Vec<_> = image
        .initial_packets
        .iter()
        .filter(|p| !matches!(p.kind, PacketKind::TcpData(_)) || placed.contains(&p.id.0))
        .map(|p| (p.id.0, sends.get(&p.id.0).copied().unwrap_or(0)))
        .collect();
    assert!(resident.len() < image.initial_packets.len() && !sends.is_empty());

    let port = |(queue, busy, cursor): &(Vec<u64>, Option<u64>, u64)| json!({ "queue": queue, "busy": busy, "cursor": cursor });
    let capture = json!({
        "packets": image.initial_packets.iter().map(|p| {
            let mut row = vec![p.id.0, p.flow.0, p.size_bytes];
            if let PacketKind::TcpData(header) = p.kind {
                row.push(header.sequence);
            }
            row
        }).collect::<Vec<_>>(),
        "arrivals": payloads(&arrivals), "others": payloads(&others),
        "hosts": hosts.iter().map(port).collect::<Vec<_>>(),
        "switches": switches.iter().map(port).collect::<Vec<_>>(),
        "nodes": image.nodes.iter().map(|n| [
            n.id.0, u64::from(n.kind == NodeKind::Switch), u64::from(n.state_slot),
        ]).collect::<Vec<_>>(),
        "resident": resident,
    });
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &capture).unwrap();
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckStart.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    print!("{}", String::from_utf8_lossy(&check.stdout));
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
}
