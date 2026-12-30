//! Exercise the input states in Proof/Plb/Examples.lean at real event boundaries.
use super::*;
use days_executor::plb::{PlbConfig, PlbState};
use days_executor::swift::{SwiftFeedbackKind::*, pack_ack_meta};

type Row = (u32, u32, u32, u64);

fn row((acked, congested, congested_rounds, moves): Row) -> PlbState {
    PlbState {
        acked,
        congested,
        congested_rounds,
        moves,
    }
}

const CFG: PlbConfig = PlbConfig {
    target_multiplier_q16: 98304,
    congestion_threshold_q16: 32768,
    attempt_threshold: 3,
};

fn swift(generator: &mut FlowGeneratorState) -> &mut SwiftGenerator {
    let FlowGeneratorKind::Swift(ref mut sender) = generator.kind else {
        panic!()
    };
    sender
}

// Take a cut with a full window of replies in flight, just before the first
// reaches its sender. Each of the eight links takes one ns plus propagation.
fn replies(sent: u64, total: u64, time: u64) -> SimulationImage {
    let text = EXAMPLE
        .replace("[[0, 5]]", "[[0, 1]]")
        .replace("8000000000", "8000000000000")
        .replace(
            "propagation_ns = 500",
            &format!("propagation_ns = {}", time / 8 - 1),
        )
        .replace("size = 32000", &format!("size = {}", total * 1000))
        .replace(
            "initial_cwnd_packets = 4",
            &format!("initial_cwnd_packets = {sent}"),
        )
        .replace(
            "min_cwnd_packets = 1",
            "min_cwnd_packets = 0.001\nrx_packets = 128\nrx_service_gbps = 8000",
        )
        .replace("timeout_ns = 200000", "timeout_ns = 100000");
    let image = lower(&text).unwrap();
    let prefix = run_scalar(&image, Some(time)).unwrap();
    assert_eq!(prefix.host_states[0].generators[0].packets_emitted, sent);
    let image = checkpoint(&image, &prefix);
    assert_eq!(
        image.initial_events.iter().map(|e| e.key.time_ns).min(),
        Some(time)
    );
    image
}

fn feedback(
    image: &mut SimulationImage,
    kind: SwiftFeedbackKind,
    acknowledgment: u64,
    delay: u64,
    t1_ns: u64,
) -> u64 {
    let e = image.initial_events.iter().min_by_key(|e| e.key).unwrap();
    assert_eq!((e.kind, e.target), (EventKind::RemoteArrival, NodeId(0)));
    let h = SwiftAckHeader {
        acknowledgment,
        t1_ns,
        meta: pack_ack_meta(e.key.time_ns - t1_ns - delay, 0, true),
    };
    let packet = image
        .initial_packets
        .iter_mut()
        .find(|p| p.id == e.payload)
        .unwrap();
    assert!(matches!(packet.kind, PacketKind::SwiftAck(_)));
    packet.kind = match kind {
        Ack => PacketKind::SwiftAck(h),
        Nack => PacketKind::SwiftNack(h),
        ResourceNack => PacketKind::SwiftResourceNack(h),
    };
    e.key.time_ns + 1
}

fn label(image: &mut SimulationImage) -> &mut plb::PlbFlow {
    image.spray.as_mut().unwrap().flows[0].plb.as_mut().unwrap()
}

// Run one or more input rows at the Swift sender. The serialized replies
// differ by one ns, so a cut can isolate any one feedback transition.
fn step(
    base: &SimulationImage,
    config: PlbConfig,
    before: Row,
    n: u64,
    delay: u64,
    window: u64,
) -> PlbState {
    let mut image = base.clone();
    let sender = swift(&mut image.host_states[0].generators[0]);
    sender.fcwnd_q16 = window;
    sender.ncwnd_q16 = window;
    let advance = before.3 * 1000;
    sender.snd_una = advance;
    let fb = &mut image.host_states[0].generators[0].feedback;
    fb.outstanding_bytes -= advance;
    fb.unacknowledged_bytes -= advance;
    label(&mut image).state = row(before);
    label(&mut image).config = config;
    let time = feedback(&mut image, Ack, advance + n * 1000, delay, 0);
    let run = check(&image, Some(time));
    end_state(&run)
}

#[test]
fn delay_round_and_move_boundaries() {
    let base = replies(12, 24, 32000);
    let zero = (0, 0, 0, 0);
    for (before, n, delay, window, expected) in [
        (zero, 2, 1500, 524288, (2, 0, 0, 0)),
        (zero, 2, 1501, 524288, (2, 2, 0, 0)),
        ((3, 0, 2, 0), 1, 100, 262144, zero),
        ((3, 0, 2, 0), 1, 100, 294912, (4, 0, 2, 0)),
        ((4, 0, 2, 0), 1, 100, 294912, zero),
        (zero, 1, 2000, 16384, (0, 0, 1, 0)),
        ((0, 0, 1, 0), 0, 9000, 16384, (0, 0, 1, 0)),
        ((4, 4, 1, 0), 0, 100, 196608, (0, 0, 2, 0)),
        ((2, 2, 0, 0), 2, 100, 262144, (0, 0, 1, 0)),
        ((2, 2, 2, 0), 3, 100, 262144, zero),
        ((0, 0, 2, 7), 4, 2000, 262144, (0, 0, 0, 8)),
        ((0, 0, 1, 7), 4, 2000, 262144, (0, 0, 2, 7)),
    ] {
        assert_eq!(step(&base, CFG, before, n, delay, window), row(expected));
    }
    let one = PlbConfig {
        attempt_threshold: 1,
        ..CFG
    };
    let mut long = base.clone();
    swift(&mut long.host_states[0].generators[0]).base_target_ns = 25_000;
    for (delay, expected) in [(25249, zero), (25250, (0, 0, 1, 0))] {
        assert_eq!(
            step(&long, PlbConfig::DEFAULT, zero, 1, delay, 65536),
            row(expected)
        );
    }
    assert_eq!(step(&base, one, zero, 4, 2000, 262144), row((0, 0, 0, 1)));
}

#[test]
fn swift_feedback_reads_the_old_window_and_the_new_delay() {
    let still = (0, 0, 1, 0);
    let full = (2, 2, 1, 0);
    let moved = (0, 0, 0, 1);
    for (kind, una, ack, before, expected_una, w, expected) in [
        (Ack, 0, 2000, still, 2000, 65536, moved),
        (Ack, 0, 1000, still, 1000, 65536, (1, 1, 1, 0)),
        (Nack, 0, 2000, still, 2000, 65536, moved),
        (Nack, 0, 0, still, 0, 65536, still),
        (ResourceNack, 0, 2000, still, 2000, 65536, still),
        (Ack, 2000, 1000, full, 2000, 131072, full),
        (Ack, 0, 10000, still, 10000, 131072, still),
    ] {
        let mut image = replies(if ack == 10000 { 10 } else { 4 }, 10, 5000);
        let g = &mut image.host_states[0].generators[0];
        g.feedback.outstanding_bytes -= una;
        g.feedback.unacknowledged_bytes -= una;
        let sender = swift(g);
        sender.fcwnd_q16 = 131072;
        sender.ncwnd_q16 = 131072;
        sender.snd_una = una;
        sender.last_send_ns = 1000;
        sender.rto_deadline_ns = 101000;
        image
            .initial_events
            .iter_mut()
            .find(|e| e.kind == EventKind::RetransmissionTimeout)
            .unwrap()
            .key
            .time_ns = 101000;
        label(&mut image).state = row(before);
        let cut = feedback(&mut image, kind, ack, 3500, 1000);
        let mut run = check(&image, Some(cut));
        let s = swift(&mut run.host_states[0].generators[0]);
        assert_eq!(
            (s.snd_una, s.fcwnd_q16),
            (expected_una, w),
            "{kind:?} ack {ack}"
        );
        if ack < una {
            assert_eq!(s.ncwnd_q16, 131072);
        }
        assert_eq!(end_state(&run), row(expected), "{kind:?} ack {ack}");
    }
}

#[test]
fn a_clean_round_and_the_ten_isekai_inputs() {
    let base = replies(72, 100, 5000);
    let mut before = (0, 0, 0, 0);
    for (delay, rounds, moves) in [
        (2000, 1, 0),
        (2000, 2, 0),
        (100, 0, 0),
        (2000, 1, 0),
        (2000, 2, 0),
        (2000, 0, 1),
    ] {
        let next = step(&base, CFG, before, 4, delay, 262144);
        before = (0, 0, rounds, moves);
        assert_eq!(next, row(before));
    }
    let isekai = PlbConfig {
        target_multiplier_q16: 78643,
        ..PlbConfig::DEFAULT
    };
    before = (0, 0, 0, 0);
    for (n, delay, expected) in [
        (40, 1300, (40, 40, 0, 0)),
        (25, 100, (0, 0, 1, 0)),
        (70, 100, (0, 0, 0, 0)),
        (70, 1300, (0, 0, 1, 0)),
        (70, 1300, (0, 0, 2, 0)),
        (70, 1300, (0, 0, 3, 0)),
        (70, 1300, (0, 0, 4, 0)),
        (70, 1300, (0, 0, 0, 1)),
        (33, 1300, (33, 33, 0, 1)),
        (34, 100, (0, 0, 0, 1)),
    ] {
        let next = step(&base, isekai, before, n, delay, 4194304);
        assert_eq!(next, row(expected));
        before = expected;
    }
}

#[test]
fn scaling_uses_the_old_fabric_window_and_rounds_use_the_smaller_one() {
    for (fcwnd, ncwnd, target, delay, expected) in [
        (1, 2, 2000, 1990, (0, 0, 0, 0)),
        (4, 4, 1000, 1500, (1, 1, 0, 0)),
        (4, 1, 1000, 1500, (0, 0, 1, 0)),
    ] {
        let mut image = replies(4, 10, 5000);
        let s = swift(&mut image.host_states[0].generators[0]);
        s.min_cwnd_q16 = 65536;
        s.max_cwnd_packets = 4;
        s.flow_scale_ns = 1000;
        s.fcwnd_q16 = fcwnd * 65536;
        s.ncwnd_q16 = ncwnd * 65536;
        let table = swift::build_scale_table(65536, 262144, 1000);
        assert_eq!(swift::fabric_delay_target(s, &table), target);
        let cut = feedback(&mut image, Ack, 1000, delay, 1000);
        assert_eq!(end_state(&check(&image, Some(cut))), row(expected));
    }
}

fn pair(network: &str) -> SimulationImage {
    let text = network
        .replace("attempt_threshold = 2", "attempt_threshold = 1")
        .replace(
            "initial_cwnd_packets = 4",
            "initial_cwnd_packets = 1\nmax_cwnd_packets = 1",
        )
        .replace("size = 32000", "size = 4000");
    let mut image = lower(&text).unwrap();
    // Examples.lean uses semantic seed 7. Supply it along with the two derived keys.
    image.host_states[0].generators[0].rng_state = 7;
    let sf = &mut image.spray.as_mut().unwrap().flows[0];
    sf.flow_key = spray::flow_key(42, 7, 0, 0, 5);
    sf.plb.as_mut().unwrap().feedback_key = feedback_key(42, 7, 0, 5);
    image
}

#[test]
fn each_example_label_selects_the_two_directional_ranks() {
    let rails = rail(EXAMPLE)
        .replace("seed = 26", "seed = 42")
        .replace("gpus = 2", "gpus = 8")
        .replace("psws = 2", "psws = 4")
        .replace("[[0, 1]]", "[[0, 5]]");
    for (base, data, reply) in [
        (EXAMPLE, [0, 2, 2, 3], [1, 3, 0, 1]),
        (&rails, [2, 3, 1, 3], [0, 3, 0, 2]),
    ] {
        let image = pair(base);
        let plan = image.spray.as_deref().unwrap();
        let run = check(&image, None);
        assert_eq!(end_state(&run).moves, 3);
        let labels = [643263, 884988, 783371, 356510];
        let mut seen = [0; 2];
        for p in &run.observed_packets {
            let (src, dst, ranks, direction) = match p.kind {
                PacketKind::SwiftData(_) => (0, 5, data, 0),
                PacketKind::SwiftAck(_) => (5, 0, reply, 1),
                other => panic!("{other:?}"),
            };
            let i = seen[direction];
            seen[direction] += 1;
            let label = run
                .spray
                .as_ref()
                .unwrap()
                .observed_choices
                .iter()
                .find(|c| c.payload == p.id)
                .unwrap()
                .value;
            assert_eq!(label, labels[i]);
            let path = spray::decode_path_links(&plan.fabric, src, dst, ranks[i]).unwrap();
            let route = observed_route(&image.flows, Some((42, plan)), &run, p);
            assert_eq!(&*route, &path.links[..path.len as usize]);
            if direction == 0 && i == 1 {
                let switches = route
                    .iter()
                    .skip(1)
                    .map(|l| {
                        let node = image.links[l.0 as usize].source;
                        image.switch_states[image.nodes[node.0 as usize].state_slot as usize]
                            .physical_switch
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    switches,
                    if data[1] == 2 {
                        vec![0, 9, 18, 13, 5]
                    } else {
                        vec![0, 11, 5]
                    }
                );
            }
        }
        assert_eq!(seen, [4, 4]);
    }
}

#[test]
fn invalid_plb_settings_are_refused_by_name() {
    let table = ordinary_swift().to_owned() + "[flow.traffic.swift.plb]\n";
    assert_eq!(
        label(&mut lower(&table).unwrap()).config,
        PlbConfig::DEFAULT
    );
    for (key, value) in [
        ("target_delay_multiplier", "0"),
        ("target_delay_multiplier", "65536"),
        ("congestion_threshold", "1.00001526"),
        ("congestion_threshold", "0"),
        ("attempt_threshold", "0"),
        ("attempt_threshold", "4294967296"),
    ] {
        rejects(&format!("{table}{key} = {value}"), key);
    }
    for opts in [
        "",
        "target_delay_multiplier = 65535\ncongestion_threshold = 1\nattempt_threshold = 4294967295",
    ] {
        check(&lower(&format!("{table}{opts}")).unwrap(), None);
    }
}

#[test]
fn the_timeout_leaves_the_round_and_the_first_repeat_uses_the_present_label() {
    let mut image = replies(4, 10, 5000);
    let s = swift(&mut image.host_states[0].generators[0]);
    s.fcwnd_q16 = 131072;
    s.ncwnd_q16 = 131072;
    s.last_send_ns = 1000;
    s.rto_deadline_ns = 101000;
    let state = row((0, 0, 1, 0));
    label(&mut image).state = state;
    // Lose all four replies. The only remaining event is the live timeout.
    image
        .initial_events
        .retain(|e| e.kind == EventKind::RetransmissionTimeout);
    image.initial_events[0].key.time_ns = 101000;
    image
        .initial_packets
        .retain(|p| !matches!(p.kind, PacketKind::SwiftAck(_)));
    image.spray.as_mut().unwrap().packet_choices.clear();
    let run = check(&image, Some(101001));
    assert_eq!(end_state(&run), state);
    let p = run
        .observed_packets
        .iter()
        .find(|p| matches!(p.kind, PacketKind::SwiftData(_)))
        .unwrap();
    let PacketKind::SwiftData(data) = p.kind else {
        unreachable!()
    };
    assert_eq!((data.psn, data.retransmission), (0, true));

    // §7 starts from a post-timeout sender and a label after one move.
    let network = rail(EXAMPLE)
        .replace("seed = 26", "seed = 42")
        .replace("gpus = 2", "gpus = 8")
        .replace("psws = 2", "psws = 4")
        .replace("[[0, 1]]", "[[0, 5]]")
        .replace("8000000000", "100000000000")
        .replace("initial_delay = 0.0", "initial_delay = 0.000006")
        .replace("size = 32000", "size = 10000");
    let mut image = pair(&network);
    image.host_states[0].next_payload_seq += 4;
    let g = &mut image.host_states[0].generators[0];
    g.packets_emitted = 4;
    g.bytes_emitted = 4000;
    g.feedback.outstanding_bytes = 4000;
    g.feedback.unacknowledged_bytes = 4000;
    let s = swift(g);
    s.has_sent = true;
    s.last_send_ns = 1000;
    label(&mut image).state = row((0, 0, 0, 1));
    let run = check(&image, Some(6081));
    let p = run
        .observed_packets
        .iter()
        .find(|p| matches!(p.kind, PacketKind::SwiftData(_)))
        .unwrap();
    let PacketKind::SwiftData(data) = p.kind else {
        unreachable!()
    };
    assert_eq!((data.psn, data.retransmission, data.t1_ns), (0, true, 6000));
    assert_eq!(run.departures[0].time_ns, 6080);
    let labels = &run.spray.as_ref().unwrap().observed_choices;
    assert_eq!(
        labels.iter().find(|c| c.payload == p.id).unwrap().value,
        884988
    );
}
