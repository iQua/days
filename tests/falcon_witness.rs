//! Every event of the Falcon pairs in three small runs, with the state of the end after it, for
//! `tests/CheckFalcon.lean`. The run goes on from a checkpoint at each instant, so every step
//! starts from a state that was written down and loaded.

use days::scenario::compile_config;
use days_executor::*;
use std::collections::BTreeMap;
use std::fmt::Write;

const RUNS: [&str; 3] = ["incast", "slow_receiver", "plb"];

type Packets = BTreeMap<PayloadId, PacketDescriptor>;

/// Everything as decimal numbers with one space between them. `None` is a dash.
macro_rules! words {
    ($($x:expr),* $(,)?) => { [$($x.to_string()),*].join(" ") };
}

fn or_dash(x: Option<u64>) -> String {
    x.map_or("-".into(), |v| v.to_string())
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
    if let Some(plan) = &mut image.spray {
        let cut = run.spray.as_ref().unwrap();
        plan.flows.clone_from(&cut.flows);
        plan.packet_choices.clone_from(&cut.packet_choices);
    }
}

fn generator(host: &HostState, flow: FlowId) -> (&FlowGeneratorState, FalconHandle) {
    let g = host.generators.iter().find(|g| g.flow == flow).unwrap();
    let FlowGeneratorKind::Falcon(handle) = g.kind else {
        panic!("expected Falcon")
    };
    (g, handle)
}

fn sender(host: &HostState, flow: FlowId) -> String {
    let (g, handle) = generator(host, flow);
    let s = &host.falcon().unwrap().senders[&flow];
    let (c, w) = (&s.control, &s.window);
    let status = match g.next_emission.status {
        GeneratorStatus::Scheduled => 0,
        GeneratorStatus::Blocked => 1,
        GeneratorStatus::Finished => 2,
        GeneratorStatus::Stopped => 3,
    };
    [
        words!(
            status,
            u8::from(handle.pacer_armed),
            g.next_emission.departure_time_ns
        ),
        words!(g.packets_emitted, g.bytes_emitted),
        words!(
            g.feedback.outstanding_bytes,
            g.feedback.unacknowledged_bytes
        ),
        words!(g.feedback.arrivals, or_dash(handle.timer_ns)),
        words!(w.base, w.next, w.unacknowledged, w.lost, w.repeated),
        words!(s.departures, u8::from(s.failed), u8::from(s.probed)),
        words!(s.rack_xmit_ns, s.tlp_pto_ns, s.last_activity_ns),
        words!(
            c.last_send_ns,
            u8::from(c.has_sent),
            c.fcwnd_q16,
            c.ncwnd_q16
        ),
        words!(c.fabric_marker_ns, c.nic_marker_ns, c.ncwnd_direction),
        words!(
            c.inter_packet_gap_ns,
            u8::from(c.has_sample),
            c.smoothed_rtt_ns
        ),
        words!(c.smoothed_delay_ns, c.rto_ns, u8::from(s.probe)),
    ]
    .join(" ")
}

fn receiver(host: &HostState, flow: FlowId) -> String {
    let r = &host.falcon().unwrap().receivers[&flow];
    [
        words!(r.base),
        r.arrived.map(|w| w.to_string()).join(" "),
        words!(r.t1_ns, r.t2_ns, r.label, u8::from(r.own)),
        words!(or_dash(r.ack_due_ns), u8::from(r.ack_timer_armed)),
        words!(
            r.pool.used_bytes,
            r.pool.packets_ema_q16,
            r.pool.bytes_ema_q16
        ),
        words!(r.pool.last_finish_ns, r.pool.held),
    ]
    .join(" ")
}

/// The configuration of a pair and its first state.
fn pair(name: &str, image: &SimulationImage, host: &HostState, flow: FlowId) -> String {
    let s = &host.falcon().unwrap().senders[&flow];
    let (c, f) = (&s.control, &s.config);
    let row = image.spray.as_ref().map(|p| &p.flows[flow.0 as usize]);
    let plb = row
        .and_then(|r| r.plb.as_deref().map(|p| (r.flow_key, p.config)))
        .map_or("- - - -".into(), |(key, p)| {
            words!(
                key,
                p.target_multiplier_q16,
                p.congestion_threshold_q16,
                p.attempt_threshold
            )
        });
    let rack = f.recovery == falcon::FalconRecovery::RackTlp;
    [
        words!(
            "pair",
            name,
            flow.0,
            c.mtu_bytes,
            c.total_bytes,
            c.min_rto_ns
        ),
        words!(c.base_target_ns, c.hop_ns, c.forward_hops, c.flow_scale_ns),
        words!(c.min_cwnd_q16, c.max_cwnd_packets, c.ai_q16, c.beta_q16),
        words!(c.max_cut_q16, c.ema_q16, c.rx_target),
        words!(f.first_fcwnd_q16, f.first_ncwnd_q16, u8::from(rack)),
        words!(
            f.ooo_threshold,
            f.rack_factor_q16,
            f.tlp_factor_q16,
            f.min_tlp_ns
        ),
        words!(f.tx_window, f.rx_window, f.ar_threshold_q16, f.ar_rate),
        words!(f.ack_timeout_ns, f.max_timeouts, f.max_early),
        words!(f.rx_packets, f.rx_bytes, f.rx_service_bps),
        plb,
        words!(
            image.seed,
            image.stop_time_ns,
            u8::from(image.spray.is_some()),
            0
        ),
        words!("|", sender(host, flow)),
    ]
    .join(" ")
}

fn reply(p: &PacketDescriptor) -> Option<(u8, SwiftAckHeader)> {
    match p.kind {
        PacketKind::FalconAck(h) => Some((0, h)),
        PacketKind::FalconExtendedAck(h) => Some((1, h)),
        PacketKind::FalconNack(h) => Some((2, h)),
        _ => None,
    }
}

/// The bitmap of a reply. It goes with the packet, so it can be at the next switch already.
fn bitmap(run: &RunResult, id: PayloadId) -> [u64; 2] {
    let hosts = run.host_states.iter().filter_map(|h| h.falcon());
    let queues = run.switch_states.iter().flat_map(|s| &s.queues);
    let ports = queues.filter_map(|q| match &q.pfc {
        Some(SwitchLinkControl::Sack(port)) => Some(&port.live),
        _ => None,
    });
    let mut rows = hosts
        .map(|h| &h.live)
        .chain(ports)
        .filter_map(|rows| rows.get(&id));
    rows.next().map_or([0, 0], |row| row.bitmap())
}

/// The times of the timers of one kind that `run` has and `other` does not have.
fn timers(run: &[Event], other: &[Event], kind: EventKind, token: PayloadId) -> Vec<u64> {
    let is = |e: &&Event| e.kind == kind && e.payload == token;
    let old: Vec<_> = other.iter().filter(is).map(|e| e.key.time_ns).collect();
    let new = run.iter().filter(is).map(|e| e.key.time_ns);
    new.filter(|t| !old.contains(t)).collect()
}

/// What one instant did to one host.
struct Step<'a> {
    now: u64,
    image: &'a SimulationImage,
    /// The timers that were pending before it, and those after it.
    old: &'a [Event],
    cut: &'a RunResult,
    /// The packets before it, and those that it has made.
    packets: &'a Packets,
    new: Vec<&'a PacketDescriptor>,
}

impl Step<'_> {
    fn comes(&self, kind: EventKind, token: PayloadId) -> bool {
        let is = |e: &Event| e.kind == kind && e.payload == token && e.key.time_ns == self.now;
        self.old.iter().any(is)
    }

    fn arrived(&self, flow: FlowId) -> impl Iterator<Item = &PacketDescriptor> {
        let arrivals = self.cut.arrivals.iter();
        let ends = arrivals.filter(|a| {
            matches!(
                a.disposition,
                ArrivalDisposition::Delivered | ArrivalDisposition::Feedback
            )
        });
        let packets = ends.filter_map(|a| self.packets.get(&a.payload));
        packets.filter(move |p| p.flow == flow)
    }

    fn sender(&self, host: &HostState, flow: FlowId, out: &mut Vec<String>) {
        let (now, id) = (self.now, flow.0);
        let (_, handle) = generator(host, flow);
        let token = handle.pacing_timer_payload;
        let mut events = Vec::new();
        if self.comes(EventKind::PacingTimer, token) {
            events.push(words!("tick", id, now));
        }
        for p in self.arrived(flow) {
            if let Some((kind, h)) = reply(p) {
                events.push(words!(
                    "reply",
                    id,
                    now,
                    p.id.0,
                    kind,
                    h.acknowledgment,
                    h.t1_ns,
                    h.meta
                ));
            }
        }
        if self.comes(EventKind::RetransmissionTimeout, token) {
            events.push(words!("timeout", id, now));
        }
        for p in self.new.iter().filter(|p| p.flow == flow) {
            let PacketKind::FalconData(d) = p.kind else {
                continue;
            };
            let link = &self.image.links[host.egress_link.0 as usize];
            let end = now + serialization_time_ns(p.size_bytes, link.rate_bps).unwrap();
            let choices = self.cut.spray.iter().flat_map(|s| &s.packet_choices);
            let label = choices
                .clone()
                .find(|c| c.payload == p.id)
                .map(|c| u64::from(c.value));
            events.push(words!(
                "frame",
                id,
                now,
                p.id.0,
                end,
                d.psn,
                p.size_bytes,
                d.t1_ns,
                u8::from(d.ack_request),
                u8::from(d.eack_request),
                or_dash(label)
            ));
        }
        let after = &self.cut.pending_events;
        let mut asked = String::new();
        for (kind, letter) in [
            (EventKind::PacingTimer, 'P'),
            (EventKind::RetransmissionTimeout, 'T'),
        ] {
            for t in timers(after, self.old, kind, token) {
                write!(asked, " {letter} {t}").unwrap();
            }
        }
        let gone = timers(self.old, after, EventKind::RetransmissionTimeout, token);
        let gone: Vec<_> = gone
            .iter()
            .filter(|&&t| t != now)
            .map(u64::to_string)
            .collect();
        shown(events, &sender(host, flow), &asked, &gone.join(" "), out);
    }

    fn receiver(&self, host: &HostState, flow: FlowId, out: &mut Vec<String>) {
        let (now, id) = (self.now, flow.0);
        let ends = host.falcon().unwrap();
        let token = ends.receivers[&flow].ack_timer_payload;
        let mut events = Vec::new();
        for p in self.arrived(flow) {
            if let PacketKind::FalconData(d) = p.kind {
                events.push(words!(
                    "data",
                    id,
                    now,
                    p.id.0,
                    d.psn,
                    p.size_bytes,
                    d.t1_ns,
                    u8::from(d.ack_request),
                    u8::from(d.eack_request)
                ));
            }
        }
        if self.comes(EventKind::PacingTimer, token) {
            events.push(words!("held", id, now));
        }
        let set = timers(
            &self.cut.pending_events,
            self.old,
            EventKind::PacingTimer,
            token,
        );
        let set: Vec<_> = set.iter().map(u64::to_string).collect();
        let mut answers = Vec::new();
        for p in self.new.iter().filter(|p| p.flow == flow) {
            if let Some((kind, h)) = reply(p) {
                let bits = bitmap(self.cut, p.id);
                // A reply that leaves in the instant in which it is made has `T3 - T2` already.
                let mut made = h.meta;
                if swift::ack_meta_departed(made) {
                    let t2 = now - swift::ack_meta_time(made);
                    made = swift::pack_ack_meta(t2, swift::ack_meta_level(made), false);
                }
                answers.push(words!(
                    p.id.0,
                    kind,
                    h.acknowledgment,
                    h.t1_ns,
                    made,
                    p.size_bytes,
                    bits[0],
                    bits[1]
                ));
            }
        }
        shown(
            events,
            &receiver(host, flow),
            &set.join(" "),
            &answers.join(" "),
            out,
        );
    }
}

/// The state belongs to the last event of the instant.
fn shown(events: Vec<String>, state: &str, extra: &str, last: &str, out: &mut Vec<String>) {
    let n = events.len();
    for (i, event) in events.into_iter().enumerate() {
        out.push(if i + 1 == n {
            format!("{event} | {state} | {extra} | {last}")
        } else {
            format!("{event} | | |")
        });
    }
}

/// The premise `tick` of `start_first` in `Proof/Accept/FalconStart.lean`: the compiler sets the
/// first tick of a pair if it is within the run, and else stops the sender.
fn first_tick(image: &SimulationImage, host: &HostState, flow: FlowId) {
    let (g, handle) = generator(host, flow);
    let within = g.next_emission.departure_time_ns <= image.stop_time_ns;
    assert_eq!(handle.pacer_armed, within);
    assert!(within || g.next_emission.status == GeneratorStatus::Stopped);
}

/// One run, from checkpoint to checkpoint.
fn capture(name: &str) -> String {
    let mut image = compile_config(format!("tests/falcon/{name}.toml")).unwrap();
    let whole = run(&image, None);
    let mut out = Vec::new();
    for host in &image.host_states {
        for &flow in host.falcon().iter().flat_map(|ends| ends.senders.keys()) {
            first_tick(&image, host, flow);
            out.push(pair(name, &image, host, flow));
        }
    }
    for host in &image.host_states {
        for &flow in host.falcon().iter().flat_map(|ends| ends.receivers.keys()) {
            out.push(format!("sink {} 0 | {}", flow.0, receiver(host, flow)));
        }
    }
    let mut packets = Packets::new();
    let mut serving: Vec<_> = image.host_states.iter().map(|h| h.in_service).collect();
    while let Some(now) = image.initial_events.iter().map(|e| e.key.time_ns).min() {
        if now > image.stop_time_ns {
            break;
        }
        let cut = run(&image, Some(now + 1));
        let seen = |p: &&PacketDescriptor| !packets.contains_key(&p.id);
        let step = Step {
            now,
            image: &image,
            old: &image.initial_events,
            cut: &cut,
            packets: &packets,
            new: cut.resident_packets.iter().filter(seen).collect(),
        };
        for host in &cut.host_states {
            let Some(ends) = host.falcon() else { continue };
            for &flow in ends.senders.keys() {
                step.sender(host, flow, &mut out);
            }
            for &flow in ends.receivers.keys() {
                step.receiver(host, flow, &mut out);
            }
        }
        packets.extend(cut.resident_packets.iter().map(|p| (p.id, *p)));
        for (host, serving) in cut.host_states.iter().zip(&mut serving) {
            if *serving == host.in_service {
                continue;
            }
            *serving = host.in_service;
            let Some(p) = serving.map(|id| packets[&id]) else {
                continue;
            };
            if let Some((_, h)) = reply(&p) {
                out.push(words!("leave", p.flow.0, now, p.id.0, h.meta));
            }
        }
        resume(&mut image, &cut);
    }
    assert_eq!(image.host_states, whole.host_states);
    assert_eq!(image.switch_states, whole.switch_states);
    assert_eq!(image.initial_events, whole.pending_events);
    assert_eq!(image.initial_packets, whole.resident_packets);
    out.join("\n")
}

#[test]
fn falcon_capture() {
    for (name, events) in RUNS.into_iter().zip([651, 590, 989]) {
        let lines = capture(name);
        let count = lines.lines().filter(|l| !l.starts_with("leave")).count();
        assert_eq!(count, events, "{name}");
    }
}

#[test]
#[ignore = "run with the Lean proof package"]
fn falcon_witness() {
    let input = tempfile::NamedTempFile::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    std::fs::write(input.path(), RUNS.map(capture).join("\n")).unwrap();
    let result = std::process::Command::new("lake")
        .env("CI", "true")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckFalcon.lean"])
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
