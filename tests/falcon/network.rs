//! Networks with Falcon flows: how losses are found, collectives, PFC and other transports.
use super::*;

/// `hosts` hosts around one switch at 8 Gbit/s, whose queues hold `capacity` packets.
fn star(hosts: usize, capacity: usize) -> String {
    let edges: Vec<_> = (0..hosts).map(|host| [host, hosts]).collect();
    let all: Vec<_> = (0..hosts).collect();
    format!(
        r#"
seed = 17
duration = 1.0
edges = {edges:?}
hosts = {all:?}
[switch]
port_rate = 8000000000
capacity = {capacity}
discipline = "FIFO"
drop = "TailDrop"
[link]
propagation_ns = 1000
"#
    )
}

/// What the senders of a run did at some time: a timeout, an early retransmission.
fn causes(image: &SimulationImage, step: u64, end: u64) -> [bool; 2] {
    let mut seen = [false; 2];
    for cut in (step..end).step_by(step as usize) {
        let run = run_scalar(image, Some(cut)).unwrap();
        for sender in ends(&run.host_states).flat_map(|host| host.senders.values()) {
            seen[0] |= sender.window.repeats.iter().any(|r| r.timeouts > 0);
            seen[1] |= sender.window.repeats.iter().any(|r| r.early > 0);
        }
    }
    seen
}

fn dropped(run: &RunResult, wanted: impl Fn(&PacketDescriptor) -> bool) -> usize {
    run.arrivals
        .iter()
        .filter(|arrival| arrival.disposition == ArrivalDisposition::Dropped)
        .filter(|arrival| {
            let packets = &run.observed_packets;
            let place = packets
                .binary_search_by_key(&arrival.payload, |p| p.id)
                .unwrap();
            wanted(&packets[place])
        })
        .count()
}

#[test]
fn an_incast_of_sixteen() {
    let mut text = star(17, 24);
    for host in 0..16 {
        text += &flow(host, 16, 24_001, "min_tlp_ns = 20000");
    }
    let run = check(&lower(&text).unwrap(), None);
    finished(&run);
    assert_eq!(run.summary.received_bytes, 16 * 24_001);
    assert!(run.summary.dropped_packets > 16);
}

#[test]
fn a_loss_is_found_by_rack_or_by_distance() {
    // The burst of the first flow is longer than the queue, so packets are lost in its middle.
    for (keys, cause) in [
        ("initial_fcwnd_packets = 24", "rack"),
        (
            "initial_fcwnd_packets = 24\nrecovery = \"distance\"",
            "distance",
        ),
    ] {
        let text = star(3, 6) + &flow(0, 2, 60_000, keys) + &flow(1, 2, 60_000, keys);
        let image = lower(&text).unwrap();
        let run = check(&image, None);
        finished(&run);
        assert!(run.summary.dropped_packets > 0, "{cause}");
        assert!(seen(&run)[1] > 0, "{cause}");
        assert!(causes(&image, 500, 150_000)[1], "{cause}");
    }
}

#[test]
fn a_lost_last_packet_is_found_by_a_probe_or_the_timeout() {
    // All packets of a flow leave at once, and the queue drops the last ones.
    let keys = "initial_fcwnd_packets = 12\nmin_tlp_ns = 20000";
    let text = |keys: &str| star(3, 6) + &flow(0, 2, 12_000, keys) + &flow(1, 2, 12_000, keys);
    let image = lower(&text(keys)).unwrap();
    let run = check(&image, None);
    finished(&run);
    assert!(
        dropped(
            &run,
            |p| matches!(p.kind, PacketKind::FalconData(h) if h.psn == 11)
        ) > 0
    );
    assert!(seen(&run)[5] > 0, "no probe");
    assert_eq!(causes(&image, 1000, 100_000), [false, true]);

    let image = lower(&text(&format!("{keys}\nrecovery = \"distance\""))).unwrap();
    let run = check(&image, None);
    finished(&run);
    assert_eq!(seen(&run)[5], 0);
    assert!(causes(&image, 1000, 300_000)[0], "no timeout");
}

#[test]
fn a_lost_ack_is_answered_again() {
    // The replies to host 0 share a short queue with data from host 2.
    let keys = "initial_fcwnd_packets = 32\nack_request_log2 = 0";
    let text = star(4, 3)
        + &flow(0, 1, 40_000, keys)
        + &flow(2, 0, 40_000, keys)
        + &flow(3, 0, 40_000, keys);
    let run = check(&lower(&text).unwrap(), None);
    finished(&run);
    assert!(dropped(&run, |p| p.kind.is_feedback()) > 0);
}

#[test]
fn a_lost_extended_ack_is_answered_again() {
    // Hosts 1 and 0 send EACKs to senders whose own ports are full.
    let keys = "initial_fcwnd_packets = 32\nack_request_log2 = 0";
    let mut text = star(4, 3);
    for (source, target) in [(0, 1), (2, 1), (3, 0), (2, 0), (1, 0)] {
        text += &flow(source, target, 40_000, keys);
    }
    let run = check(&lower(&text).unwrap(), None);
    finished(&run);
    assert!(dropped(&run, extended) > 0);
}

fn extended(packet: &PacketDescriptor) -> bool {
    matches!(packet.kind, PacketKind::FalconExtendedAck(_))
}

#[test]
fn the_last_timeout_ends_the_flow() {
    // The timeout is much shorter than the round trip.
    let keys = "max_timeouts = 1\nrecovery = \"distance\"";
    let text = star(3, 64) + &flow(0, 2, 40_000, keys).replace("100000", "1000");
    let run = check(&lower(&text).unwrap(), None);
    let failed: Vec<_> = ends(&run.host_states)
        .flat_map(|host| host.senders.values())
        .map(|sender| sender.failed)
        .collect();
    assert!(failed.contains(&true));
    for (sender, handle) in handles(&run.host_states) {
        assert_ne!(sender.next_emission.status, GeneratorStatus::Scheduled);
        assert_eq!(handle.timer_ns, None);
    }
}

const RENDEZVOUS: &str = "[collective.rendezvous]\nchunk_bytes = 4000\n";

fn collective(kind: &str, table: &str) -> String {
    let sinks = if kind == "RingAllReduce" {
        "sinks = [1, 2, 3, 0]"
    } else {
        ""
    };
    let traffic = flow(0, 1, 64_000, "min_tlp_ns = 20000")
        .split_once("priority = 1\n")
        .unwrap()
        .1
        .replace("[flow.", "[collective.");
    format!(
        r#"
[[collective]]
collective_type = "{kind}"
flow_type = "RoCE"
flow_count = 4
priority = 1
sources = [0, 1, 2, 3]
{sinks}
{table}{traffic}"#
    )
}

#[test]
fn collectives_with_and_without_clear_to_send() {
    for kind in ["AllToAll", "RingAllReduce"] {
        for table in ["", RENDEZVOUS] {
            for capacity in [64, 5] {
                let text = star(4, capacity) + &collective(kind, table);
                let run = check(&lower(&text).unwrap(), None);
                finished(&run);
                let stages = run
                    .host_states
                    .iter()
                    .flat_map(|host| host.stages.iter().flatten());
                assert!(stages.clone().count() > 4);
                assert!(stages.clone().all(|stage| stage.activated));
            }
        }
    }
}

#[test]
fn the_collective_table_names_a_falcon_stage_and_its_bytes() {
    let image = lower(&(star(4, 64) + &collective("RingAllReduce", ""))).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let records = &run.diagnostics.as_ref().unwrap().mechanism_transitions;
    let csv = collective_transitions_csv(records, &image).unwrap();
    let mut lines = csv.lines();
    let header: Vec<_> = lines.next().unwrap().split(',').collect();
    let column = |name| header.iter().position(|title| *title == name).unwrap();
    let (kind, bytes) = (column("cause_kind"), column("cause_total_bytes"));
    let mut rows = 0;
    for line in lines {
        let cells: Vec<_> = line.split(',').collect();
        assert_eq!((cells[kind], cells[bytes]), ("roce", "16000"), "{line}");
        rows += 1;
    }
    assert!(rows > 0);
}

#[test]
fn a_fat_tree_with_and_without_plb() {
    let plain = PLB
        .replace("[flow.traffic.falcon.plb]", "")
        .replace("attempt_threshold = 2", "");
    let [with, without] = [PLB, &plain].map(|text| check(&lower(text).unwrap(), None));
    finished(&with);
    finished(&without);
    assert!(moves(&with) > 0);
    assert_eq!(moves(&without), 0);
}

fn moves(run: &RunResult) -> u64 {
    match &run.spray {
        Some(spray) => spray
            .flows
            .iter()
            .filter_map(|flow| flow.plb.as_ref())
            .map(|plb| plb.state.moves)
            .sum(),
        None => 0,
    }
}

#[test]
fn a_fat_tree_with_plb_and_losses() {
    let text = PLB
        .replace("capacity = 0", "capacity = 6")
        .replace("initial_fcwnd_packets = 8", "initial_fcwnd_packets = 16");
    let run = check(&lower(&text).unwrap(), None);
    finished(&run);
    assert!(run.summary.dropped_packets > 0);
    assert!(seen(&run)[3] > 0);
    assert!(moves(&run) > 0);
}

#[test]
fn pauses_hold_packets_and_replies() {
    let pause = r#"
mode = "Pfc"
[link.pfc]
buffer_capacity = [0, 100000, 100000, 0, 0, 0, 0, 0]
xoff = [0, 4000, 300, 0, 0, 0, 0, 0]
xon = [0, 2000, 100, 0, 0, 0, 0, 0]
host_links = true
"#;
    let mut text =
        star(4, 1000).replace("propagation_ns = 1000\n", "propagation_ns = 1000") + pause;
    for host in 1..4 {
        text += &flow(host, 0, 100_000, "initial_fcwnd_packets = 64");
        text += &flow(0, host, 20_000, "initial_fcwnd_packets = 16");
    }
    let image = lower(&text).unwrap();
    let run = check(&image, None);
    finished(&run);
    assert_eq!(run.summary.dropped_packets, 0);
    let paused = (1_000..100_000).step_by(1_000).any(|cut| {
        let run = run_scalar(&image, Some(cut)).unwrap();
        let mut cards = run.host_states.iter().filter_map(|host| host.pfc.as_ref());
        cards.any(|card| card.paused_by_controller.iter().any(|by| !by.is_empty()))
    });
    assert!(paused);
}

/// A neighbour from the scenarios of another transport, on hosts of its own choice.
fn neighbour(text: &str, from: &str, source: usize, target: usize) -> String {
    let flow = text.split("[[flow]]").nth(1).unwrap();
    assert!(flow.contains(from));
    format!(
        "[[flow]]{}",
        flow.replace(from, &format!("[[{source}, {target}]]"))
    )
}

#[test]
fn falcon_beside_other_transports() {
    let dcqcn = neighbour(
        include_str!("../../configs/roce/roce_cnp_under_pfc.toml"),
        "[[2, 0]]",
        1,
        2,
    );
    let tcp = neighbour(
        include_str!("../../configs/tcp_sack.toml"),
        "[[0, 4]]",
        1,
        2,
    );
    let swift = neighbour(
        include_str!("../../configs/roce/swift_example.toml"),
        "[[0, 1]]",
        1,
        2,
    );
    let nscc = neighbour(
        include_str!("../../configs/roce/nscc.toml"),
        "[[0, 3]]",
        1,
        2,
    );
    for (name, other) in [
        ("DCQCN", dcqcn.clone()),
        ("NSCC", nscc.clone()),
        (
            "selective RoCE",
            dcqcn + "recovery = \"selective\"\nreorder_packets = 64\nretry_limit = 100\n",
        ),
        ("TCP", tcp.replace("sack = true", "")),
        ("TCP SACK", tcp),
        ("Swift", swift),
    ] {
        let mut text = star(3, 12);
        if name != "Swift" && !name.contains("TCP") {
            text = text.replace(
                "[link]",
                "ecn_capacity_bytes = 12000\necn = { kmin_bytes = 4000, kmax_bytes = 4000, pmax = 1 }\n[link]",
            );
        }
        text += &flow(0, 2, 60_000, "");
        text += "\n";
        text += &other;
        let image = lower(&text).unwrap_or_else(|error| panic!("{name}: {error}"));
        let run = match name {
            "DCQCN" | "TCP" | "Swift" => check(&image, None),
            _ => check_refused(&image, name),
        };
        finished(&run);
        assert!(run.summary.received_bytes >= 60_000, "{name}");
    }
}

#[test]
fn a_window_scales_the_target_beside_a_swift_flow() {
    // Host 0 sends with Falcon and with Swift. Each sender has its own table of square roots.
    let swift = include_str!("../../configs/roce/swift_example.toml");
    assert!(swift.contains("flow_scale_ns = 1000"));
    let swift = neighbour(swift, "[[0, 1]]", 0, 1);
    let [plain, scaled] = [0, 3000].map(|scale| {
        let keys = format!("flow_scale_ns = {scale}\ninitial_fcwnd_packets = 16");
        let text = star(3, 12) + &flow(0, 2, 60_000, &keys) + &flow(1, 2, 60_000, &keys) + &swift;
        let run = check(&lower(&text).unwrap(), None);
        finished(&run);
        run
    });
    assert_ne!(plain.departures, scaled.departures);
}

/// The receiver of a flow in the state just before `time`.
fn receiver_before(image: &SimulationImage, time: u64, flow: FlowId) -> falcon::FalconReceiver {
    let run = run_scalar(image, Some(time)).unwrap();
    let mut hosts = ends(&run.host_states);
    hosts
        .find_map(|host| host.receivers.get(&flow))
        .unwrap()
        .clone()
}

#[test]
fn a_duplicate_cancels_the_timer_of_a_receiver_with_a_drop_to_report() {
    // The probe repeats a packet that has arrived while its ACK is held back.
    let keys = "rx_window_packets = 6\nmin_tlp_ns = 5000\nack_timeout_ns = 100000\n\
                ack_request_log2 = 10\nack_request_cwnd_packets = 0.01\ninitial_fcwnd_packets = 32";
    let mut text = star(4, 6);
    for (host, delay) in [(0, 3), (1, 2), (2, 8)] {
        let start = format!("initial_delay = 0.00000{delay}");
        text += &flow(host, 3, 12_000, keys).replace("initial_delay = 0.0", &start);
    }
    let image = lower(&text).unwrap();
    let run = check(&image, None);
    finished(&run);
    let mut found = Vec::new();
    for arrival in &run.arrivals {
        let packet = run
            .observed_packets
            .iter()
            .find(|packet| packet.id == arrival.payload)
            .unwrap();
        let PacketKind::FalconData(header) = packet.kind else {
            continue;
        };
        if !header.eack_request {
            continue;
        }
        let before = receiver_before(&image, arrival.time_ns, packet.flow);
        let after = receiver_before(&image, arrival.time_ns + 1, packet.flow);
        let place = header.psn as usize;
        let duplicate = u64::from(header.psn) < before.base
            || before.arrived[place / 64 % 8] >> (place % 64) & 1 == 1;
        // The same packet arrives at the switch first, where the receiver does not see it.
        if let Some(due) = before
            .ack_due_ns
            .filter(|_| duplicate && before.own && !after.own)
        {
            assert_eq!(after.ack_due_ns, None);
            assert!(before.ack_timer_armed && after.ack_timer_armed);
            found.push((arrival.time_ns, packet.flow, due));
        }
    }
    assert!(!found.is_empty());
    for (time, flow, due) in found {
        // The timer comes at the time of the old deadline, with nothing to send or a later one.
        assert!(receiver_before(&image, due, flow).ack_timer_armed);
        let gone = receiver_before(&image, due + 1, flow);
        assert!(!gone.ack_timer_armed || gone.ack_due_ns.is_some());
        for cut in [time, time + 1, due, due + 1] {
            check(&image, Some(cut));
        }
    }
}
