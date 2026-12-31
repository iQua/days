//! Every event of the BBR senders in four small runs, with the state of the sender after it, for
//! `tests/CheckBbr.lean`. The run goes on from a checkpoint at each instant, so every step starts
//! from a state that was written down and loaded.

use days::scenario::compile_config;
use days_executor::sack::bbr::BbrSender;
use days_executor::sack::{SackSender, bbr::initial_control};
use days_executor::*;
use std::collections::BTreeMap;

const RUNS: [&str; 4] = ["phases", "rescue", "timeouts", "stage"];

/// Everything as decimal numbers with one space between them. `None` is a dash.
macro_rules! words {
    ($($x:expr),* $(,)?) => { [$($x.to_string()),*].join(" ") };
}

fn or_dash(x: Option<u64>) -> String {
    x.map_or("-".into(), |v| v.to_string())
}

fn joined(parts: impl IntoIterator<Item = String>) -> String {
    parts.into_iter().collect::<Vec<_>>().join(" ")
}

fn run(image: &SimulationImage, stop: Option<u64>) -> RunResult {
    run_scalar_with_observations(image, stop, ObservationMode::Full).unwrap()
}

/// The image from which the run goes on.
fn resume(image: &mut SimulationImage, run: &RunResult) {
    image.host_states.clone_from(&run.host_states);
    image.switch_states.clone_from(&run.switch_states);
    image.initial_packets.clone_from(&run.resident_packets);
    image.initial_events.clone_from(&run.pending_events);
}

/// The parts of the state of one sender.
#[derive(Clone, Copy)]
struct Parts<'a> {
    generator: &'a FlowGeneratorState,
    tcp: TcpGenerator,
    board: &'a SackSender,
    row: &'a BbrSender,
}

fn senders(host: &HostState) -> impl Iterator<Item = Parts<'_>> {
    let rows = host.tcp_receivers.sack().and_then(|table| {
        let bbr = table.bbr.as_deref()?;
        Some((table, bbr))
    });
    rows.into_iter().flat_map(move |(table, bbr)| {
        bbr.senders.iter().map(move |(flow, row)| {
            let mut generators = host.generators.iter();
            let generator = generators.find(|g| g.flow == *flow).unwrap();
            let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
                panic!("expected TCP")
            };
            Parts {
                generator,
                tcp,
                board: &table.senders[flow],
                row,
            }
        })
    })
}

fn state(parts: Parts) -> String {
    let Parts {
        generator: g,
        tcp: t,
        board: b,
        row,
    } = parts;
    let TcpCongestionControl::Reno(r) = t.control else {
        panic!("expected Reno")
    };
    let s = &row.state;
    assert_eq!(
        (r.mss_bytes, r.duplicate_acks),
        (t.mss_bytes, t.duplicate_acks)
    );
    assert_eq!(r.recovery_high_sequence, t.recovery_high_sequence);
    assert_eq!(g.feedback.outstanding_bytes, t.bytes_in_flight);
    let status = match g.next_emission.status {
        GeneratorStatus::Scheduled => 0,
        GeneratorStatus::Blocked => 1,
        GeneratorStatus::Finished => 2,
        GeneratorStatus::Stopped => 3,
    };
    let ranges = (0..b.ranges.len()).map(|i| {
        let range = b.ranges.get(i);
        words!(range.start, range.end)
    });
    let packets = row.records().into_iter().map(|p| {
        words!(
            p.send_time,
            p.first_send_time,
            p.delivered_time,
            p.delivered,
            p.lost,
            p.tx_in_flight(),
            u8::from(p.app_limited()),
            u8::from(p.is_delivered()),
            u8::from(p.is_lost()),
            u8::from(p.again())
        )
    });
    joined([
        words!(
            status,
            g.packets_emitted,
            g.bytes_emitted,
            g.feedback.arrivals
        ),
        words!(t.next_sequence, t.highest_ack, t.bytes_in_flight),
        words!(t.srtt_ns, t.rtt_var_ns, t.rto_ns, t.last_attempt.0),
        or_dash(t.active_timer.map(|timer| timer.deadline_ns)),
        or_dash(t.active_timer.map(|timer| timer.attempt.0)),
        words!(r.cwnd_bytes, r.ssthresh_bytes, r.phase as u8),
        words!(r.duplicate_acks, r.recovery_high_sequence, r.ca_credit),
        words!(
            b.again, b.high_rxt, b.rescue, b.limited, b.by_timer, b.marked
        ),
        words!(row.armed_ns, row.first, row.end),
        words!(s.delivered, s.delivered_time, s.first_send_time, s.lost),
        words!(s.inflight, s.app_limited, s.cwnd_limited),
        words!(s.lifetime_min_rtt, s.next_send, s.pacing_rate),
        words!(s.send_quantum, s.waiting, s.examined, s.round_count),
        words!(s.next_round_delivered, s.drain_start_round, s.max_bw),
        words!(s.bw_previous, s.bw_current, s.bw_shortterm, s.bw),
        words!(s.min_rtt, s.min_rtt_stamp, s.inflight_longterm),
        words!(s.inflight_shortterm, s.bw_latest, s.inflight_latest),
        words!(s.loss_round_delivered, s.loss_events_in_round),
        words!(s.extra_acked_start, s.extra_acked_delivered, s.extra_acked),
        words!(s.full_bw, s.bw_probe_up_acked, s.probe_up_acked_per_inc),
        words!(s.rounds_since_probe_up, s.bw_probe_wait, s.cycle_stamp),
        words!(s.picks, s.prior_cwnd, s.probe_rtt_done_stamp),
        words!(s.probe_rtt_cwnd, s.full_bw_count, s.bw_probe_up_rounds),
        (s.phase as u8).to_string(),
        joined(
            [
                s.round_start,
                s.idle_restart,
                s.loss_round_start,
                s.is_loss_in_round,
                s.full_bw_reached,
                s.full_bw_now,
                s.is_bw_probe_stopping,
                s.check_probe_loss,
                s.prev_probe_too_high,
                s.prev_probe_precautionary,
                s.min_rtt_expired,
                s.probe_rtt_timed,
                s.probe_rtt_round_done,
            ]
            .map(|flag| u8::from(flag).to_string()),
        ),
        joined(s.extra_acked_filter.map(|x| x.to_string())),
        b.ranges.len().to_string(),
        joined(ranges),
        row.records().len().to_string(),
        joined(packets),
    ])
}

/// What travels beside an ACK with blocks, at each place where it can be.
fn options(run: &RunResult, known: &mut BTreeMap<PayloadId, SackReply>) {
    let hosts = run
        .host_states
        .iter()
        .filter_map(|h| h.tcp_receivers.sack());
    let queues = run.switch_states.iter().flat_map(|s| &s.queues);
    let ports = queues.filter_map(|q| match &q.pfc {
        Some(SwitchLinkControl::Sack(port)) => Some(&port.live),
        _ => None,
    });
    for rows in hosts.map(|h| &h.live).chain(ports) {
        known.extend(rows.iter().map(|(&id, &row)| (id, row)));
    }
}

/// The ACK as the sender reads it.
fn ack(p: &PacketDescriptor, known: &BTreeMap<PayloadId, SackReply>) -> Option<String> {
    let blocks = |ranges: &[sack::Range]| joined(ranges.iter().map(|r| words!(r.start, r.end)));
    Some(match p.kind {
        PacketKind::TcpAck(h) => {
            words!(
                h.acknowledgment,
                h.echoed_sent_time_ns,
                u8::from(p.ecn_marked)
            )
        }
        PacketKind::TcpSackAck(h) => words!(
            h.acknowledgment,
            h.echoed_sent_time_ns,
            u8::from(p.ecn_marked),
            blocks(&known[&p.id].ranges[..h.block_count as usize])
        ),
        _ => return None,
    })
}

/// A departure event that withdraws the resend timer of its flow, as the rule of the run model reads it. The parts are: the
/// event with SND.UNA and SND.NXT, the timers of the host before and after, the packets in its queue and in service before,
/// the same after, the timeouts that wait before, those that the event adds, and the data packets with flow and sequence.
fn withdrawal(
    image: &SimulationImage,
    cut: &RunResult,
    node: &NodeDescriptor,
    event: &Event,
    packets: &BTreeMap<PayloadId, PacketDescriptor>,
) -> Option<String> {
    let [before, after] =
        [&image.host_states, &cut.host_states].map(|hosts| &hosts[node.state_slot as usize]);
    let own = senders(before).find(|old| old.row.token == event.payload)?;
    let timer = |host: &HostState, flow| {
        let mut generators = host.generators.iter().filter(|g| g.flow == flow);
        generators.find_map(|g| match &g.kind {
            FlowGeneratorKind::Tcp(t) => t.active_timer,
            _ => None,
        })
    };
    let flow = own.generator.flow;
    if own.tcp.active_timer.is_none() || own.tcp.active_timer == timer(after, flow) {
        return None;
    }
    let timers = |host: &HostState| {
        let rows = host.generators.iter().filter_map(|g| {
            timer(host, g.flow).map(|t| words!(g.flow.0, t.attempt.0, t.deadline_ns))
        });
        joined(rows.collect::<Vec<_>>())
    };
    let timeouts = |events: &[Event]| -> Vec<_> {
        let mut own: Vec<_> = events
            .iter()
            .filter(|e| e.target == node.id && e.kind == EventKind::RetransmissionTimeout)
            .copied()
            .collect();
        own.sort_by_key(|e| e.key);
        own
    };
    let written = |events: &[Event]| {
        joined(
            events
                .iter()
                .map(|e| words!(e.payload.0, e.key.time_ns, e.key.origin_seq)),
        )
    };
    let waiting = timeouts(&image.initial_events);
    let mut added = timeouts(&cut.pending_events);
    added.retain(|e| !waiting.contains(e));
    let ids = |ids: Vec<PayloadId>| joined(ids.iter().map(|id| id.0.to_string()));
    // The state is that at the end of the instant, so a packet of the queue can be in service.
    let held = |host: &HostState| {
        let queue = host.queue.iter().copied();
        ids(queue.chain(host.in_service).collect())
    };
    let all = packets.values().chain(
        cut.resident_packets
            .iter()
            .filter(|p| !packets.contains_key(&p.id)),
    );
    let data = all.filter_map(|p| match p.kind {
        PacketKind::TcpData(h) => Some(words!(p.id.0, p.flow.0, h.sequence)),
        _ => None,
    });
    Some(
        [
            words!(
                "rule",
                flow.0,
                event.key.time_ns,
                event.payload.0,
                own.tcp.highest_ack,
                own.tcp.next_sequence,
                image.stop_time_ns,
                node.id.0
            ),
            timers(before),
            timers(after),
            held(before),
            held(after),
            written(&waiting),
            written(&added),
            joined(data),
        ]
        .join(" | "),
    )
}

/// One run, from checkpoint to checkpoint.
fn capture(name: &str, mut image: SimulationImage) -> String {
    let whole = run(&image, None);
    let mut out = Vec::new();
    for host in &image.host_states {
        for parts in senders(host) {
            let (t, row) = (parts.tcp, parts.row);
            assert_eq!(t.control, initial_control(t.mss_bytes));
            out.push(format!(
                "{} | {}",
                words!(
                    "flow",
                    name,
                    parts.generator.flow.0,
                    row.seed,
                    row.key,
                    t.mss_bytes,
                    t.total_bytes,
                    or_dash(row.initial_rtt_ns)
                ),
                state(parts)
            ));
        }
    }
    let mut packets: BTreeMap<PayloadId, PacketDescriptor> = BTreeMap::new();
    let mut known = BTreeMap::new();
    while let Some(now) = image.initial_events.iter().map(|e| e.key.time_ns).min() {
        if now > image.stop_time_ns {
            break;
        }
        packets.extend(image.initial_packets.iter().map(|p| (p.id, *p)));
        let cut = run(&image, Some(now + 1));
        let mut events: Vec<_> = image
            .initial_events
            .iter()
            .filter(|e| e.key.time_ns == now)
            .collect();
        events.sort_by_key(|e| e.key);
        for node in image
            .nodes
            .iter()
            .filter(|node| node.kind == NodeKind::Host)
        {
            let [before, after] = [&image.host_states, &cut.host_states]
                .map(|hosts| &hosts[node.state_slot as usize]);
            let mut here = events.iter().filter(|event| event.target == node.id);
            if let (Some(event), None) = (here.next(), here.next()) {
                if event.kind == EventKind::PacingTimer {
                    out.extend(withdrawal(&image, &cut, node, event, &packets));
                }
            }
            for (old, new) in senders(before).zip(senders(after)) {
                let flow = old.generator.flow;
                let mut lines = Vec::new();
                for event in events.iter().filter(|event| event.target == node.id) {
                    let packet = packets.get(&event.payload).filter(|p| p.flow == flow);
                    match event.kind {
                        EventKind::PacketArrival => {
                            if packet.is_some_and(|p| matches!(p.kind, PacketKind::TcpData(_))) {
                                lines.push(words!("start", flow.0, now, event.payload.0));
                            }
                        }
                        EventKind::RemoteArrival => {
                            if let Some(ack) = packet.and_then(|p| ack(p, &known)) {
                                lines.push(words!("ack", flow.0, now, ack));
                            }
                        }
                        EventKind::RetransmissionTimeout => {
                            let live = old.tcp.active_timer.is_some_and(|timer| {
                                (timer.attempt, timer.deadline_ns) == (event.payload, now)
                            });
                            if live {
                                lines.push(words!("timeout", flow.0, now));
                            }
                        }
                        EventKind::PacingTimer if event.payload == old.row.token => {
                            lines.push(words!("tick", flow.0, now));
                        }
                        _ => {}
                    }
                }
                if lines.is_empty() && old.tcp.next_sequence == 0 && new.tcp.next_sequence != 0 {
                    lines.push(words!("start", flow.0, now, "-"));
                }
                if lines.is_empty() {
                    assert_eq!(state(old), state(new));
                    continue;
                }
                let ticks = cut
                    .pending_events
                    .iter()
                    .filter(|e| e.kind == EventKind::PacingTimer && e.payload == new.row.token);
                let made = cut
                    .resident_packets
                    .iter()
                    .filter(|p| p.flow == flow && !packets.contains_key(&p.id));
                let made = made.filter_map(|p| match p.kind {
                    PacketKind::TcpData(h) => Some(words!(
                        p.id.0,
                        h.sequence,
                        p.size_bytes,
                        u8::from(h.retransmission),
                        h.sent_time_ns
                    )),
                    _ => None,
                });
                let last = lines.len() - 1;
                out.extend(lines.drain(..last).map(|line| format!("{line} | | |")));
                out.push(format!(
                    "{} | {} | {} | {}",
                    lines[0],
                    state(new),
                    joined(ticks.map(|e| e.key.time_ns.to_string())),
                    joined(made)
                ));
            }
        }
        packets.extend(cut.resident_packets.iter().map(|p| (p.id, *p)));
        options(&cut, &mut known);
        resume(&mut image, &cut);
    }
    assert_eq!(image.host_states, whole.host_states);
    assert_eq!(image.switch_states, whole.switch_states);
    assert_eq!(image.initial_events, whole.pending_events);
    assert_eq!(image.initial_packets, whole.resident_packets);
    out.join("\n")
}

fn stored(name: &str) -> String {
    capture(
        name,
        compile_config(format!("tests/bbr/witness_{name}.toml")).unwrap(),
    )
}

#[test]
fn bbr_capture() {
    for name in RUNS {
        println!("{name} {}", stored(name).lines().count());
    }
}

#[test]
#[ignore = "run with the Lean proof package"]
fn bbr_witness() {
    let input = tempfile::NamedTempFile::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    std::fs::write(input.path(), RUNS.map(stored).join("\n")).unwrap();
    let result = std::process::Command::new("lake")
        .env("CI", "true")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckBbr.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
}
