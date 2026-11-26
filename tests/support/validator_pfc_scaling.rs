use days::scenario::compile_config;
use days_executor::{
    Event, EventKey, EventKind, PacketDescriptor, PacketKind, PayloadId, PfcHeader,
    SimulationImage, event_phase,
};

// Each component is the backlog fixture's host-switch-switch-host path with one flow.
fn independent_paths(count: usize) -> SimulationImage {
    let (topology, flow) = include_str!("../fixtures/p18_validator_backlog.toml")
        .split_once("[[flow]]")
        .unwrap();
    let mut edges = Vec::new();
    let mut hosts = Vec::new();
    let mut flows = String::new();
    for path in 0..count {
        let source = 4 * path;
        let sink = source + 1;
        let first = source + 2;
        let second = source + 3;
        edges.extend([[source, first], [first, second], [second, sink]]);
        hosts.extend([source, sink]);
        flows.push_str("[[flow]]");
        flows.push_str(&flow.replace("graph = [[0, 1]]", &format!("graph = [[{source}, {sink}]]")));
    }
    let scenario = topology
        .replace(
            "edges = [[0, 2], [2, 3], [3, 1]]",
            &format!("edges = {edges:?}"),
        )
        .replace("hosts = [0, 1]", &format!("hosts = {hosts:?}"));
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("independent-paths.toml");
    std::fs::write(&path, scenario + &flows).unwrap();
    let mut image = compile_config(path).unwrap();
    assert_eq!(image.flows.len(), count);

    // Enqueue 64 control actions on each lane. Ending in RESUME reconciles the empty
    // downstream ingress with the unpaused upstream queue.
    for state in &mut image.switch_states {
        for ingress in state
            .queues
            .iter()
            .filter_map(|queue| queue.pfc.as_ref())
            .flat_map(|pfc| &pfc.ingresses)
        {
            let lane = image.channels[ingress.control_channel_index as usize];
            for action in 0..64 {
                let seq = state.next_origin_seq;
                state.next_origin_seq += 1;
                let id = PayloadId::from_node_sequence(lane.source, image.nodes.len() as u64, seq)
                    .unwrap();
                image.initial_packets.push(PacketDescriptor {
                    id,
                    flow: image.flows[0].id,
                    size_bytes: 64,
                    ecn_marked: false,
                    kind: PacketKind::Pfc(PfcHeader {
                        controlled_link: ingress.controlled_link,
                        priority: 3,
                        pause: action % 2 == 0,
                    }),
                });
                image.initial_events.push(Event {
                    key: EventKey {
                        time_ns: 1,
                        phase: event_phase(EventKind::RemoteArrival),
                        origin_node: lane.source,
                        origin_seq: seq,
                    },
                    target: lane.target,
                    kind: EventKind::RemoteArrival,
                    payload: id,
                });
            }
        }
    }
    image
        .initial_packets
        .sort_unstable_by_key(|packet| packet.id);
    image.initial_events.sort_unstable_by_key(|event| event.key);
    assert_eq!(image.initial_events.len(), count * (3 * 64 + 1));
    image
}

pub(super) fn images() -> (SimulationImage, SimulationImage) {
    (independent_paths(32), independent_paths(128))
}
