//! A run that is cut and resumed ends in the same state, and an inconsistent state is refused.
use super::*;

fn checkpoint(image: &SimulationImage, run: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    next.host_states.clone_from(&run.host_states);
    next.switch_states.clone_from(&run.switch_states);
    next.initial_packets.clone_from(&run.resident_packets);
    next.initial_events.clone_from(&run.pending_events);
    next
}

/// What was live at a cut.
#[derive(Default, Debug)]
struct Live {
    /// A departure and a retransmission timeout of one sender are pending.
    both: bool,
    /// A sender has nothing in flight and waits for its departure.
    idle: bool,
    recovery: bool,
    after_timeout: bool,
    /// A sender has sent nothing, because its start lies after the cut or its stage waits.
    later: bool,
    gated: bool,
}

impl Live {
    fn note(&mut self, run: &RunResult) {
        for host in &run.host_states {
            for generator in &host.generators {
                let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
                    continue;
                };
                let Some(sender) = host
                    .tcp_receivers
                    .sack()
                    .and_then(|table| table.bbr_sender(generator.flow))
                else {
                    continue;
                };
                let departs = run.pending_events.iter().any(|event| {
                    event.kind == EventKind::PacingTimer && event.payload == sender.token
                });
                self.both |= departs && tcp.active_timer.is_some();
                self.idle |= departs && tcp.bytes_in_flight == 0;
                if tcp.next_sequence == 0 {
                    let status = generator.next_emission.status;
                    self.gated |= status == GeneratorStatus::Blocked;
                    self.later |= status == GeneratorStatus::Scheduled;
                }
                let mode = sack::mode(&tcp);
                self.recovery |= mode == sack::Mode::Recovery;
                self.after_timeout |= mode == sack::Mode::AfterTimeout;
            }
        }
    }
}

#[test]
fn cut_and_resume() {
    let mut live = Live::default();
    let slow = format!(
        "{}{}",
        BASE.replace("propagation_ns = 5000", "propagation_ns = 50"),
        tcp(0, 4, 4000, &format!("{KEYS}initial_rtt_ns = 10000000\n"))
    );
    let ring = include_str!("../../configs/collective_rendezvous.toml")
        .replace("cc_algorithm = \"TCPReno\"", KEYS);
    let later = bbr(1, 4, 20_000).replace("initial_delay = 0.0", "initial_delay = 0.0001");
    let later = format!("{BASE}{}{later}", bbr(0, 4, 20_000));
    for (text, step, end) in [
        (incast(3, 40_000, 4), 17_919, 600_000),
        (incast(8, 6_000, 3), 9_973, 200_000),
        (incast(8, 6_000, 3), 190_009_973, 2_100_000_000),
        (slow, 90_001, 2_000_000),
        (ring, 1_733, 60_000),
        (later, 19_997, 300_000),
    ] {
        let image = lower(&text).unwrap();
        let whole = check(&image, None);
        // Soon after a timer has expired, too.
        let early = run_scalar_with_observations(&image, Some(1_000_000), MODES[0]).unwrap();
        let expiries = early.pending_events.iter().filter_map(|event| {
            let late = event.kind == EventKind::RetransmissionTimeout;
            late.then_some(event.key.time_ns + 7_000)
        });
        for cut in (step..end).step_by(step as usize).chain(expiries.take(4)) {
            let prefix = check(&image, Some(cut));
            live.note(&prefix);
            validate(&checkpoint(&image, &prefix), Backend::Scalar).unwrap();
            let suffix = check(&checkpoint(&image, &prefix), None);
            assert_eq!(whole.host_states, suffix.host_states, "cut at {cut}");
            assert_eq!(whole.switch_states, suffix.switch_states);
            assert_eq!(whole.pending_events, suffix.pending_events);
            assert_eq!(whole.resident_packets, suffix.resident_packets);
            assert_eq!(
                whole.summary.received_bytes,
                prefix.summary.received_bytes + suffix.summary.received_bytes
            );
        }
    }
    assert!(
        live.both && live.idle && live.recovery && live.after_timeout && live.later && live.gated,
        "{live:?}"
    );
}

/// The first sender waits for a departure at this time.
const DEPARTS: u64 = 5_000;

fn sender_mut(image: &mut SimulationImage) -> &mut BbrSender {
    let table = image.host_states[0].tcp_receivers.sack_mut().unwrap();
    let bbr = table.bbr.as_deref_mut().unwrap();
    bbr.senders.values_mut().next().unwrap()
}

#[track_caller]
fn refused(image: &SimulationImage, why: &str) {
    for backend in [Backend::Scalar, Backend::Cpu { workers: 4 }] {
        let error = validate(image, backend).unwrap_err().to_string();
        assert!(error.contains(why), "{error}");
    }
}

#[test]
fn an_inconsistent_sender_is_refused() {
    let image = lower(&incast(3, 40_000, 4)).unwrap();
    let prefix = check(&image, Some(DEPARTS));
    let good = checkpoint(&image, &prefix);
    validate(&good, Backend::Scalar).unwrap();

    let mut bad = good.clone();
    sender_mut(&mut bad).initial_rtt_ns = Some(0);
    refused(&bad, "BBR sender is outside its domain");
    let mut bad = good.clone();
    sender_mut(&mut bad).state.inflight += 1;
    refused(&bad, "BBR sender has records");
    let mut bad = good.clone();
    sender_mut(&mut bad).first += 1;
    refused(&bad, "BBR sender has records");
    let mut bad = good.clone();
    sender_mut(&mut bad).packets = Default::default();
    refused(&bad, "BBR sender has records");
    let mut bad = good.clone();
    let token = sender_mut(&mut bad).token;
    bad.initial_events.retain(|event| event.payload != token);
    assert_ne!(bad.initial_events, good.initial_events);
    refused(&bad, "BBR sender has no event");
    let mut bad = good.clone();
    sender_mut(&mut bad).armed_ns += 1;
    refused(&bad, "BBR sender has an event at another time");
    let mut bad = good.clone();
    sender_mut(&mut bad).token = PayloadId(u64::MAX);
    assert!(validate(&bad, Backend::Scalar).is_err());
    let mut bad = good.clone();
    let table = bad.host_states[0].tcp_receivers.sack_mut().unwrap();
    let senders = &mut table.bbr.as_deref_mut().unwrap().senders;
    let (_, sender) = senders.pop_first().unwrap();
    senders.insert(FlowId(2), sender);
    assert!(validate(&bad, Backend::Scalar).is_err());
}

/// A sender that has sent nothing is accepted in its first state only.
#[test]
fn another_first_state_is_refused() {
    fn sender_of(image: &mut SimulationImage) -> &mut TcpGenerator {
        let FlowGeneratorKind::Tcp(tcp) = &mut image.host_states[0].generators[0].kind else {
            unreachable!()
        };
        tcp
    }
    fn board_of(image: &mut SimulationImage) -> &mut sack::SackSender {
        let table = image.host_states[0].tcp_receivers.sack_mut().unwrap();
        table.senders.values_mut().next().unwrap()
    }
    for key in ["", "initial_rtt_ns = 25000\n"] {
        let keys = format!("{KEYS}{key}");
        let image = lower(&format!("{BASE}{}", tcp(0, 4, 20_000, &keys))).unwrap();
        validate(&image, Backend::Scalar).unwrap();
        let changes: [fn(&mut SimulationImage); 14] = [
            |image| sender_mut(image).armed_ns = 1,
            |image| sender_mut(image).state.pacing_rate += 1,
            |image| sender_mut(image).state.phase = Phase::Drain,
            |image| sender_mut(image).state.min_rtt_stamp = 1,
            |image| sender_mut(image).initial_rtt_ns = Some(7),
            |image| sender_of(image).srtt_ns = 1,
            |image| sender_of(image).rto_ns += 1,
            |image| sender_of(image).timer_generation = 1,
            |image| sender_of(image).control = days_executor::TcpCongestionControl::reno(1000),
            |image| board_of(image).high_rxt = 1,
            |image| board_of(image).rescue = 1,
            |image| board_of(image).by_timer = 1,
            |image| board_of(image).marked = 1,
            |image| sender_mut(image).state.delivered = 1,
        ];
        for change in changes {
            let mut bad = image.clone();
            change(&mut bad);
            assert_ne!(bad, image);
            refused(
                &bad,
                "BBR sender has sent nothing and is not in its first state",
            );
        }
        // Equality leaves out the places for records, but a new sender has none.
        let mut bad = image.clone();
        sender_mut(&mut bad).packets.reserve(1);
        refused(
            &bad,
            "BBR sender has sent nothing and is not in its first state",
        );
    }
}

#[test]
fn receiver_data_before_the_first_send_is_refused() {
    let image = lower(&format!("{BASE}{}", bbr(0, 4, 4_000))).unwrap();
    let flow = &image.flows[0];
    let target = image.nodes[flow.target.0 as usize].state_slot as usize;
    for (start, end) in [(0, 1500), (1500, 2500)] {
        let mut bad = image.clone();
        let table = bad.host_states[target].tcp_receivers.sack_mut().unwrap();
        let frontier = &mut table.rows[0].next_expected_sequence;
        let held = table.receivers.get_mut(&flow.id).unwrap();
        held.receive(frontier, start, end);
        refused(&bad, "BBR receiver has data before the first send");
    }
}

#[test]
fn an_ack_before_the_first_send_is_refused() {
    let mut image = lower(&format!("{BASE}{}", bbr(0, 4, 4_000))).unwrap();
    let flow = &image.flows[0];
    let target = image.nodes[flow.target.0 as usize].state_slot as usize;
    let id = PayloadId::from_node_sequence(flow.target, image.nodes.len() as u64, 0).unwrap();
    image.host_states[target].next_payload_seq = 1;
    let hop = image.links[flow.reverse_route.last().unwrap().0 as usize].source;
    let switch = image.nodes[hop.0 as usize].state_slot as usize;
    image.switch_states[switch].next_origin_seq = 1;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 1000,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: hop,
            origin_seq: 0,
        },
        target: flow.source,
        kind: EventKind::RemoteArrival,
        payload: id,
    });
    let index = image.initial_packets.partition_point(|p| p.id < id);
    image.initial_packets.insert(
        index,
        PacketDescriptor {
            id,
            flow: flow.id,
            size_bytes: 40,
            ecn_marked: false,
            kind: PacketKind::TcpAck(TcpAckHeader {
                acknowledgment: 0,
                acknowledged_bytes: 1000,
                echoed_sent_time_ns: 0,
            }),
        },
    );
    refused(&image, "BBR sender has an ACK before the first send");

    // An ACK still on the first hop is absent from the source's arrival count.
    let mut upstream = image.clone();
    upstream.host_states[target].next_origin_seq = 1;
    let arrival = upstream.initial_events.last_mut().unwrap();
    arrival.key.origin_node = flow.target;
    arrival.target = image.links[flow.reverse_route[1].0 as usize].source;
    refused(&upstream, "BBR sender has an ACK before the first send");

    let packet = &mut image.initial_packets[index];
    packet.kind = PacketKind::TcpSackAck(TcpSackAckHeader {
        acknowledgment: 0,
        echoed_sent_time_ns: 0,
        block_count: 1,
    });
    packet.size_bytes += sack::option_bytes(1);
    let mut ranges = [sack::Range::default(); 4];
    ranges[0] = sack::Range {
        start: 1000,
        end: 2000,
    };
    let table = image.host_states[0].tcp_receivers.sack_mut().unwrap();
    table.live.insert(
        id,
        SackReply {
            acknowledged_bytes: 1000,
            ranges,
        },
    );
    refused(&image, "BBR sender has an ACK before the first send");
}

#[test]
fn rearming_a_timeout_with_the_departure_token_is_refused() {
    let keys = format!("{KEYS}initial_rtt_ns = 100000\n");
    let image = lower(&format!("{BASE}{}", tcp(0, 4, 2000, &keys))).unwrap();
    let mut bad = checkpoint(&image, &run_scalar(&image, Some(20_000)).unwrap());
    let token = sender_mut(&mut bad).token;
    let FlowGeneratorKind::Tcp(sender) = &mut bad.host_states[0].generators[0].kind else {
        unreachable!()
    };
    // Both packets have left. The first ACK will rearm without a new send.
    assert_eq!(sender.bytes_in_flight, 2000);
    assert_ne!(sender.active_timer.unwrap().attempt, token);
    sender.last_attempt = token;
    refused(&bad, "BBR last attempt is its departure token");
}

/// Each packet but the last of a flow is whole, so SND.NXT is the start of a packet or the end.
#[test]
fn a_part_of_a_packet_sent_is_refused() {
    let keys = format!("{KEYS}initial_rtt_ns = 100000\n");
    let image = lower(&format!("{BASE}{}", tcp(0, 4, 20_000, &keys))).unwrap();
    let mut bad = checkpoint(&image, &run_scalar(&image, Some(20_000)).unwrap());
    let generator = &mut bad.host_states[0].generators[0];
    let FlowGeneratorKind::Tcp(sender) = &mut generator.kind else {
        unreachable!()
    };
    // The next departure waits for its time.
    let next = sender.next_sequence;
    assert!(sender.highest_ack == 0 && next > 1000 && next < sender.total_bytes);
    sender.next_sequence -= 500;
    sender.bytes_in_flight -= 500;
    generator.bytes_emitted -= 500;
    generator.feedback.outstanding_bytes -= 500;
    generator.feedback.unacknowledged_bytes -= 500;
    let last = bad.initial_packets.iter_mut().find(
        |packet| matches!(packet.kind, PacketKind::TcpData(header) if header.sequence == next - 1000),
    );
    last.unwrap().size_bytes -= 500;
    refused(&bad, "BBR sender has sent a part of a packet");
}

/// BBR sends no new segment for the first two duplicate ACKs, so its scoreboard never counts one.
#[test]
fn octets_of_limited_transmit_are_refused() {
    let keys = format!("{KEYS}initial_rtt_ns = 100000\n");
    let image = lower(&format!("{BASE}{}", tcp(0, 4, 20_000, &keys))).unwrap();
    let mut bad = checkpoint(&image, &run_scalar(&image, Some(20_000)).unwrap());
    let TcpReceivers::WithSack(table) = &mut bad.host_states[0].tcp_receivers else {
        unreachable!()
    };
    let board = table.senders.values_mut().next().unwrap();
    board.limited = 1;
    refused(&bad, "BBR sender is outside its domain");
}
