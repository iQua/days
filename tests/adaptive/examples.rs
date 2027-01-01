//! The runs of one switch in Proof/Adaptive/Examples.lean, in the engines. The leaf switch 0 of a
//! rail fabric has uplinks to the switches 2, 3, 4 and 5. A byte takes 1 ns on a link of a host.
use super::*;

const T: u64 = 10_000;
const DELAY: u64 = 300;

fn leaf(uplink_bps: u64, capacity: u32, packets: &[(u32, u64, u64)]) -> SimulationImage {
    let flows: Vec<_> = packets
        .iter()
        .map(|&(host, bytes, at)| packet((host, 9), bytes, at, DELAY))
        .collect();
    Net {
        seed: 7,
        topology: &rail(8, 4, uplink_bps, DELAY),
        delay_ns: DELAY,
        switch: &FIFO.replace("64", &capacity.to_string()),
    }
    .image(&flows)
}

/// The switches that leaf 0 has chosen, in the order of the hosts that sent the packets.
fn chosen(image: &SimulationImage, run: &RunResult) -> Vec<u32> {
    let mut ports = Vec::new();
    for flow in &image.flows {
        for p in run.observed_packets.iter().filter(|p| p.flow == flow.id) {
            ports.push(switch_behind(image, route(image, run, p)[1]).unwrap());
        }
    }
    ports
}

/// The bytes at the ports to switches 2, 3, 4 and 5, waiting and in service, with the memory and the
/// number of decisions of leaf 0.
fn view(image: &SimulationImage, run: &RunResult) -> ([u64; 4], Option<u32>, u64) {
    let size = |id: &PayloadId| {
        let resident = &run.resident_packets;
        resident[resident.binary_search_by_key(id, |p| p.id).unwrap()].size_bytes
    };
    let mut bytes = [0; 4];
    for queue in &run.switch_states[0].queues {
        let link = queue.egress_link.unwrap();
        if let Some(port) = switch_behind(image, link) {
            bytes[port as usize - 2] = queue.queue.iter().chain(&queue.in_service).map(size).sum();
        }
    }
    let state = run.spray.as_deref().unwrap().switches[0];
    (bytes, state.memory, state.decisions)
}

const SIX: [(u32, u64, u64); 6] = [
    (0, 1000, T),
    (1, 1000, T),
    (2, 1000, T),
    (3, 500, T),
    (4, 1000, T),
    (5, 1000, T),
];

#[test]
fn case_8_six_arrivals() {
    let image = leaf(1_000_000_000, 64, &SIX);
    let run = check(&image, Some(T + 1));
    assert_eq!(chosen(&image, &run), [4, 2, 5, 5, 3, 2]);
    assert_eq!(view(&image, &run), ([2000, 1000, 1000, 1500], Some(2), 6));
    // Each port has started at once and serves its first packet.
    for queue in &run.switch_states[0].queues {
        let up = switch_behind(&image, queue.egress_link.unwrap()).is_some();
        assert_eq!(queue.in_service.is_some(), up);
    }
}

#[test]
fn case_9_the_packet_in_service_counts() {
    let mut packets = SIX.to_vec();
    packets.extend([(6, 1000, T + 50), (7, 200, T + 100)]);
    let image = leaf(1_000_000_000, 64, &packets);
    let run = check(&image, Some(T + 101));
    assert_eq!(chosen(&image, &run), [4, 2, 5, 5, 3, 2, 4, 3]);
    assert_eq!(view(&image, &run), ([2000, 1200, 2000, 1500], Some(3), 8));
}

/// A packet of 1000 bytes takes 8000 ns on an uplink. Its bytes stay until the last bit has left.
#[test]
fn case_9b_complete_and_start_next() {
    let image = leaf(1_000_000_000, 64, &SIX);
    let before = check(&image, Some(T + 8000));
    assert_eq!(view(&image, &before).0, [2000, 1000, 1000, 1500]);
    let after = check(&image, Some(T + 8001));
    assert_eq!(view(&image, &after), ([1000, 0, 0, 500], Some(2), 6));
}

#[test]
fn case_9c_busy_against_idle() {
    let image = leaf(
        100_000_000_000,
        64,
        &[(0, 1000, T), (1, 1000, T + 10), (2, 1000, T + 20)],
    );
    let run = check(&image, Some(T + 21));
    assert_eq!(chosen(&image, &run), [4, 2, 5]);
    assert_eq!(view(&image, &run), ([1000, 0, 1000, 1000], Some(5), 3));
}

#[test]
fn case_10_the_event_key_decides() {
    for (sizes, bytes) in [
        ([1000, 500], [500, 0, 1000, 0]),
        ([500, 1000], [1000, 0, 500, 0]),
    ] {
        let image = leaf(1_000_000_000, 64, &[(0, sizes[0], T), (1, sizes[1], T)]);
        assert_eq!(view(&image, &check(&image, Some(T + 1))).0, bytes);
    }
}

#[test]
fn case_11_a_loss_counts() {
    let image = leaf(1_000_000_000, 1, &SIX[..4]);
    let run = check(&image, Some(T + 1));
    assert_eq!(chosen(&image, &run), [4, 2, 5, 5]);
    assert_eq!(view(&image, &run), ([1000, 0, 1000, 1000], Some(5), 4));
    assert_eq!(run.switch_states[0].dropped_packets, 1);
}

/// Decision 5 takes port 3 with 100 bytes against 1000. Decision 6 samples 2 and 4 with 1000 bytes
/// each, and port 3 has 200.
#[test]
fn case_12_the_memory_wins() {
    let sizes = [1000, 1000, 1000, 1000, 100, 100, 100];
    let packets: Vec<_> = (0..)
        .zip(sizes)
        .map(|(host, size)| (host, size, T))
        .collect();
    let image = leaf(1_000_000_000, 64, &packets);
    let run = check(&image, Some(T + 1));
    assert_eq!(chosen(&image, &run), [4, 2, 5, 5, 3, 3, 3]);
    assert_eq!(view(&image, &run), ([1000, 300, 1000, 2000], Some(3), 7));
}

/// The spines and the leaf of the receiver have one way on. They draw nothing.
#[test]
fn case_13_one_way_on() {
    let image = leaf(1_000_000_000, 64, &SIX);
    let run = check(&image, None);
    let switches = &run.spray.as_deref().unwrap().switches;
    assert_eq!(switches[1..], [AdaptiveState::default(); 5]);
    assert_eq!(run.switch_states[1].arrived_packets, 6);
    // Two hosts of one leaf draw nothing either.
    let text = Net {
        seed: 7,
        topology: &rail(8, 4, 1_000_000_000, DELAY),
        delay_ns: DELAY,
        switch: FIFO,
    };
    let image = text.image(&[packet((0, 1), 1000, T, DELAY)]);
    let run = check(&image, None);
    let switches = &run.spray.as_deref().unwrap().switches;
    assert_eq!(switches[..], [AdaptiveState::default(); 6]);
}

/// Cases 14 to 14c: ACKs draw from the same sequence as data, against the same loads.
#[test]
fn case_14_acknowledgements_choose() {
    let net = Net {
        seed: 7,
        topology: TREE,
        delay_ns: 500,
        switch: FIFO,
    };
    let image = net.image(&[
        tcp((12, 0), 40_000, 0, "TCPReno", false),
        tcp((8, 13), 40_000, 0, "TCPReno", false),
    ]);
    let run = check(&image, None);
    // Leaf 0 sends the ACKs of the first flow and the data of the second.
    let state = run.spray.as_deref().unwrap().switches[0];
    let packets = |ack: bool, flow: FlowId| {
        run.observed_packets
            .iter()
            .filter(|p| p.flow == flow && matches!(p.kind, PacketKind::TcpAck(_)) == ack)
            .count() as u64
    };
    let of = |source: u64| {
        image
            .flows
            .iter()
            .find(|f| f.source.0 == source)
            .unwrap()
            .id
    };
    let (acks, data) = (packets(true, of(12)), packets(false, of(8)));
    assert!(acks > 0 && data > 0);
    assert_eq!(state.decisions, acks + data);
    let ways: std::collections::BTreeSet<_> = run
        .observed_packets
        .iter()
        .filter(|p| matches!(p.kind, PacketKind::TcpAck(_)) && p.flow == of(12))
        .map(|p| route(&image, &run, p))
        .collect();
    assert_eq!(ways.len(), 4, "the ACKs use every way between the pods");
}
