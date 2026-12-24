//! When an HPCC sender sends its frames.
//!
//! A frame leaves when the time of a full frame at the present rate has passed since the last one.
//! A sender without a tick gets one as soon as it may send again: after a reply that opens its
//! window, a pause, a link credit or a timeout. Every engine must give the same result.

use std::collections::{BTreeSet, HashSet};

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, FlowGeneratorKind, FlowGeneratorState, GeneratorStatus, HpccGenerator,
    ObservationMode, PacketKind, RunResult, SimulationImage, run_cpu_with_observations, run_scalar,
    run_scalar_with_observations, validate,
};

const PLAIN: &str = r#"mode = "None""#;
const PFC: &str = r#"mode = "Pfc"

[link.pfc]
host_links = true
buffer_capacity = [640000, 0, 0, 0, 0, 0, 0, 0]
xoff = [20000, 0, 0, 0, 0, 0, 0, 0]
xon = [10000, 0, 0, 0, 0, 0, 0, 0]"#;
const CREDIT: &str = r#"mode = "Credit"

[link.credit]
initial_credits = 24
unit_bytes = 1024
coalesce_units = 2"#;

/// Bits in a byte times nanoseconds in a second.
const BYTE_NS: u128 = 8_000_000_000;
const MTU: u64 = 9_000;
const T: u64 = 10_000;

/// HPCC flows `(start, bytes)` from hosts 0, 1, ... to one more host, through one switch at
/// 100 Gb/s.
fn fan_in(
    flows: &[(u64, u64)],
    capacity: u64,
    link: &str,
    timeout_ns: u64,
    stop_ns: u64,
) -> SimulationImage {
    let (target, switch) = (flows.len(), flows.len() + 1);
    let edges: Vec<_> = (0..=target)
        .map(|host| format!("[{host}, {switch}]"))
        .collect();
    let hosts: Vec<_> = (0..=target).map(|host| host.to_string()).collect();
    let mut text = format!(
        r#"seed = 41
edges = [{}]
hosts = [{}]
duration = 0.{stop_ns:09}

[switch]
port_rate = 100000000000
capacity = {capacity}
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 1000
{link}
"#,
        edges.join(", "),
        hosts.join(", ")
    );
    for (source, (start_ns, bytes)) in flows.iter().enumerate() {
        text += &format!(
            r#"
[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[{source}, {target}]]

[flow.traffic]
initial_delay = 0.{start_ns:09}
size = {bytes}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {MTU}, high = {MTU} }}

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = {timeout_ns}
nack_interval_ns = 1000

[flow.traffic.hpcc]
base_rtt_ns = {T}
ai_bytes = 40
int_bytes_per_hop = 42
"#
        );
    }
    let file = tempfile::NamedTempFile::new().expect("a temporary file");
    std::fs::write(file.path(), text).expect("write the scenario");
    compile_config(file.path()).expect("the scenario lowers")
}

fn hpcc(generator: &FlowGeneratorState) -> HpccGenerator {
    let FlowGeneratorKind::Hpcc(sender) = generator.kind else {
        panic!("every flow is an HPCC queue pair");
    };
    sender
}

/// The time of a full frame at `rate`, rounded up.
fn frame_ns(sender: &HpccGenerator, rate: u64) -> u64 {
    let wire = u128::from(sender.pacer.mtu_bytes + sender.int_wire_bytes);
    u64::try_from((wire * BYTE_NS).div_ceil(u128::from(rate))).expect("the time fits")
}

/// The state just before the events at `time`.
fn before(image: &SimulationImage, time: u64) -> RunResult {
    run_scalar(image, Some(time)).expect("the prefix runs")
}

/// A run in steps: each one continues from the checkpoint at which the step before it ended.
struct Steps(SimulationImage);

impl Steps {
    fn of(image: &SimulationImage) -> Self {
        Self(image.clone())
    }

    /// The state just before the events at `time`.
    fn before(&mut self, time: u64) -> RunResult {
        let cut = before(&self.0, time);
        self.0 = continued(&self.0, cut.clone());
        cut
    }
}

fn full(image: &SimulationImage) -> RunResult {
    run_scalar_with_observations(image, None, ObservationMode::Full).expect("the run succeeds")
}

/// The frames of a flow in the order in which they leave the sender: time, first byte, bytes.
fn frames(full: &RunResult, flow: u64) -> Vec<(u64, u64, u64)> {
    let mut frames: Vec<_> = full
        .observed_packets
        .iter()
        .filter(|packet| packet.flow.0 == flow)
        .filter_map(|packet| match packet.kind {
            PacketKind::HpccData(data) => {
                Some((data.sent_time_ns, data.psn, u64::from(data.payload_bytes)))
            }
            _ => None,
        })
        .collect();
    frames.sort_unstable();
    frames
}

fn continued(image: &SimulationImage, cut: RunResult) -> SimulationImage {
    SimulationImage {
        host_states: cut.host_states,
        switch_states: cut.switch_states,
        initial_packets: cut.resident_packets,
        initial_events: cut.pending_events,
        ..image.clone()
    }
}

/// The Scalar result, after checking that every other engine gives the same one.
fn run_everywhere(label: &str, image: &SimulationImage, horizon: Option<u64>) -> RunResult {
    let mode = ObservationMode::Summary;
    validate(image, Backend::Scalar).unwrap_or_else(|error| panic!("{label}: {error}"));
    let scalar = run_scalar(image, horizon).unwrap_or_else(|error| panic!("{label}: {error}"));
    for workers in [1, 4] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let cpu = run_cpu_with_observations(image, horizon, config, mode)
            .unwrap_or_else(|error| panic!("{label}: CPU with {workers} workers: {error}"));
        assert!(
            cpu.result == scalar,
            "{label}: CPU with {workers} workers differs from Scalar"
        );
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    for streams_enabled in [true, false] {
        let config = days_executor::metal::MetalConfig {
            streams_enabled,
            ..days_executor::metal::MetalConfig::default()
        };
        let run = days_executor::metal::run_metal_with_observations(image, horizon, config, mode)
            .unwrap_or_else(|error| panic!("{label}: Metal: {error}"));
        assert!(
            run.result == scalar,
            "{label}: Metal (streams {streams_enabled}) differs from Scalar"
        );
    }
    #[cfg(feature = "cuda")]
    for streams_enabled in [true, false] {
        let config = days_executor::cuda::CudaConfig {
            streams_enabled,
            ..days_executor::cuda::CudaConfig::default()
        };
        let run = days_executor::cuda::run_cuda_with_observations(image, horizon, config, mode)
            .unwrap_or_else(|error| panic!("{label}: CUDA: {error}"));
        assert!(
            run.result == scalar,
            "{label}: CUDA (streams {streams_enabled}) differs from Scalar"
        );
    }
    scalar
}

/// Two hosts send to a third one. The second flow starts later, and from then on both get half of
/// the link. (On a grid of ticks that were one frame at line rate apart, the first flow got 14%.)
#[test]
fn a_flow_that_starts_later_gets_an_equal_share() {
    let image = fan_in(
        &[(0, 9_000_000), (100_000, 9_000_000)],
        4096,
        PLAIN,
        0,
        3_000_000,
    );
    let acknowledged = |time| {
        let cut = before(&image, time);
        [0, 1].map(|host: usize| hpcc(&cut.host_states[host].generators[0]).snd_una)
    };
    let (from, to) = (acknowledged(300_000), acknowledged(1_100_000));
    let [first, second] = [0, 1].map(|flow| to[flow] - from[flow]);
    assert!(
        first.abs_diff(second) * 20 < first + second,
        "in 800 us the first flow sent {first} bytes and the second {second}"
    );
    let done = run_everywhere("two flows", &image, None);
    for host in &done.host_states[..2] {
        assert_eq!(
            host.generators[0].next_emission.status,
            GeneratorStatus::Finished
        );
    }
}

/// Sixty-four hosts send to one. Each gets the same share, and a sender whose rate is a small part
/// of the line rate has few ticks that send nothing.
#[test]
fn sixty_four_flows_share_a_link_with_few_ticks() {
    let image = fan_in(&[(0, 900_000); 64], 65_536, PLAIN, 0, 20_000_000);
    let done = run_everywhere("64 to 1", &image, None);
    let mut ends = Vec::new();
    for host in &done.host_states[..64] {
        let generator = &host.generators[0];
        assert_eq!(generator.next_emission.status, GeneratorStatus::Finished);
        assert_eq!(generator.packets_emitted, 100);
        // Each frame costs its host three events, and each tick one.
        let ticks = host.next_origin_seq - 300;
        assert!(ticks < 1_000, "{ticks} ticks for 100 frames");
        ends.push(generator.next_emission.departure_time_ns);
    }
    let (first, last) = (ends.iter().min().unwrap(), ends.iter().max().unwrap());
    assert!(
        first * 4 > *last,
        "the last frames leave from {first} to {last} ns"
    );
}

/// A frame leaves when its turn comes at the rate of that moment. While the rate is far below the
/// line rate, the sender looks again once per base round-trip time.
#[test]
fn a_frame_leaves_when_its_turn_comes() {
    let image = fan_in(&[(0, 900_000); 4], 65_536, PLAIN, 0, 10_000_000);
    let run = full(&image);
    let (mut exact, mut late) = (0, 0);
    for flow in [0_u64, 3] {
        let mut steps = Steps::of(&image);
        for pair in frames(&run, flow).windows(2) {
            let (last, now) = (pair[0].0, pair[1].0);
            // The replies of an instant come before its ticks.
            let sender = hpcc(&steps.before(now + 1).host_states[flow as usize].generators[0]);
            assert_eq!(sender.pacer.first_pacing_time_ns, now);
            let turn = last + frame_ns(&sender, sender.current_rate_bps);
            assert!(
                now >= turn,
                "a frame at {now} ns, but its turn comes at {turn}"
            );
            if now == turn {
                exact += 1;
            } else {
                late += 1;
            }
        }
    }
    assert!(exact > 50, "{exact} on time, {late} late");
}

/// Every time up to `until` at which a packet of the kind arrives.
fn arrivals(image: &SimulationImage, until: u64, kind: fn(PacketKind) -> bool) -> BTreeSet<u64> {
    let mut times = BTreeSet::new();
    // Every link takes 1,000 ns, so an arrival is pending at some step.
    for time in (0..until).step_by(500) {
        let cut = before(image, time);
        let matching: HashSet<_> = cut
            .resident_packets
            .iter()
            .filter(|packet| kind(packet.kind))
            .map(|packet| packet.id)
            .collect();
        times.extend(
            cut.pending_events
                .iter()
                .filter(|event| matching.contains(&event.payload))
                .map(|event| event.key.time_ns),
        );
    }
    times
}

/// A sender that a pause or missing credit holds back starts again with the RESUME or the credit:
/// at once if its turn has come, else when it comes. The time of the wait counts as pacing time.
fn restarts_with_the_link(label: &str, link: &str, kind: fn(PacketKind) -> bool) {
    let flows = [(0, 900_000); 3];
    let image = fan_in(&flows, 4096, link, 0, 3_000_000);
    run_everywhere(label, &image, None);
    let (mut at_once, mut waits) = (0, 0);
    for time in arrivals(&image, 100_000, kind) {
        let held = before(&image, time);
        let after = before(&image, time + 1);
        for host in 0..flows.len() {
            let link = held.host_states[host].pfc.as_deref().expect("a link");
            if link.pause_parked[0].is_empty() {
                continue;
            }
            let was = &held.host_states[host].generators[0];
            let is = &after.host_states[host].generators[0];
            let link = after.host_states[host].pfc.as_deref().expect("a link");
            if !link.pause_parked[0].is_empty() {
                continue;
            }
            let sender = hpcc(was);
            assert!(!sender.pacer_armed && !sender.window_parked);
            let turn =
                sender.pacer.first_pacing_time_ns + frame_ns(&sender, hpcc(is).current_rate_bps);
            if turn <= time {
                assert_eq!(
                    is.packets_emitted,
                    was.packets_emitted + 1,
                    "{label} at {time}"
                );
                at_once += 1;
            } else {
                assert_eq!(is.packets_emitted, was.packets_emitted, "{label} at {time}");
                let tick = is.next_emission.departure_time_ns;
                assert_eq!(tick, turn.min(time + T), "{label} at {time}");
                waits += 1;
            }
        }
    }
    assert!(at_once > 0, "{label}: {at_once} at once, {waits} later");
}

#[test]
fn a_sender_restarts_after_a_pause() {
    restarts_with_the_link("PFC", PFC, |kind| matches!(kind, PacketKind::Pfc(_)));
}

#[test]
fn a_sender_restarts_after_a_credit() {
    restarts_with_the_link("credits", CREDIT, |kind| {
        matches!(kind, PacketKind::CreditReturn(_))
    });
}

/// A NACK comes right after the last frame of a flow, which is a short one. The next frame waits the
/// time of a full frame, so frames are always one interval apart.
#[test]
fn a_rewind_after_a_short_last_frame_waits_for_a_full_one() {
    let image = |bytes, capacity| {
        let other = (0, 900_000);
        let flows = [(0, bytes), other, other, other];
        fan_in(&flows, capacity, PLAIN, 200_000, 9_000_000)
    };
    let mut rewinds = 0;
    for capacity in 5..12 {
        for pair in frames(&full(&image(900_000, capacity)), 0).windows(2) {
            let ((last, psn, _), (_, next, _)) = (pair[0], pair[1]);
            if next > psn {
                continue;
            }
            // The same run up to this frame, but the flow ends with it.
            let image = image(psn + 100, capacity);
            let frames = frames(&full(&image), 0);
            let position = frames.iter().position(|frame| *frame == (last, psn, 100));
            let Some(position) = position else {
                continue;
            };
            let now = frames[position + 1].0;
            // The replies of an instant come before its ticks.
            let sender = hpcc(&before(&image, now + 1).host_states[0].generators[0]);
            let turn = last + frame_ns(&sender, sender.current_rate_bps);
            assert!(
                now >= turn,
                "a frame at {now} ns, but its turn comes at {turn}"
            );
            if now == turn {
                run_everywhere("rewind", &image, None);
                rewinds += 1;
            }
        }
    }
    assert!(rewinds > 0, "no NACK comes right after a short frame");
}

/// The simulation ends between two frames. The sender stops, and no reply starts it again.
#[test]
fn a_sender_stops_between_its_last_frame_and_the_end() {
    let image = fan_in(&[(0, 900_000); 4], 65_536, PLAIN, 0, 10_000_000);
    let sent = frames(&full(&image), 0);
    let mut stopped = 0;
    for pair in sent.windows(2).step_by(3) {
        let (last, next) = (pair[0].0, pair[1].0);
        let sender = hpcc(&before(&image, last + 1).host_states[0].generators[0]);
        if !sender.pacer_armed {
            continue;
        }
        let mut short = image.clone();
        short.stop_time_ns = last + (next - last) / 2;
        let done = run_everywhere("stop", &short, None);
        let generator = &done.host_states[0].generators[0];
        assert_eq!(
            generator.packets_emitted,
            sent.iter().filter(|f| f.0 <= last).count() as u64
        );
        if generator.next_emission.status == GeneratorStatus::Stopped {
            assert!(!hpcc(generator).pacer_armed);
            assert!(generator.next_emission.departure_time_ns > short.stop_time_ns);
            stopped += 1;
        }
    }
    assert!(stopped > 2, "{stopped}");
}

/// A checkpoint between two frames keeps the time of the last one: the run that continues from it
/// ends in the same state. The scenarios have senders that wait for their turn, for their window
/// and for the link.
#[test]
fn a_run_continues_between_two_frames() {
    for (label, link, capacity) in [
        ("plain", PLAIN, 65_536),
        ("loss", PLAIN, 12),
        ("PFC", PFC, 4096),
        ("credits", CREDIT, 4096),
    ] {
        let image = fan_in(&[(0, 450_000); 8], capacity, link, 300_000, 3_000_000);
        let whole = run_everywhere(label, &image, None);
        let sent = frames(&full(&image), 0);
        for pair in sent.windows(2).step_by(sent.len() / 6) {
            let cut_ns = pair[0].0 + (pair[1].0 - pair[0].0) / 2;
            let label = format!("{label}, cut at {cut_ns} ns");
            let cut = run_everywhere(&label, &image, Some(cut_ns));
            let resumed = run_everywhere(&label, &continued(&image, cut), None);
            assert!(
                resumed.host_states == whole.host_states
                    && resumed.switch_states == whole.switch_states
                    && resumed.resident_packets == whole.resident_packets
                    && resumed.pending_events == whole.pending_events,
                "{label}: the continued run ends in another state"
            );
        }
    }
}

/// While its link is paused, a sender can get an ACK that closes its window. It then waits for the
/// window and leaves the list of the link. Every checkpoint after an ACK must be valid.
#[test]
fn an_ack_can_close_the_window_of_a_sender_on_a_paused_link() {
    let mut moved = 0;
    for (label, link) in [("PFC", PFC), ("credits", CREDIT)] {
        let image = fan_in(&[(0, 900_000); 8], 4096, link, 0, 5_000_000);
        for time in arrivals(&image, 100_000, |kind| {
            matches!(kind, PacketKind::HpccAck(_))
        }) {
            let held = before(&image, time);
            let after = before(&image, time + 1);
            for host in 0..8 {
                let listed = |run: &RunResult| {
                    let link = run.host_states[host].pfc.as_deref().expect("a link");
                    !link.pause_parked[0].is_empty()
                };
                let sender = hpcc(&after.host_states[host].generators[0]);
                if listed(&held) && sender.window_parked {
                    assert!(!listed(&after), "{label}: host {host} at {time} ns");
                    moved += 1;
                }
            }
            validate(&continued(&image, after), Backend::Scalar)
                .unwrap_or_else(|error| panic!("{label} at {time} ns: {error}"));
        }
    }
    assert!(
        moved > 0,
        "no ACK closes the window of a sender on a paused link"
    );
}

/// A checkpoint in which a switch port is paused keeps the port paused: the run that continues from
/// it serves the waiting packets in the same order.
#[test]
fn a_run_continues_with_a_paused_switch_port() {
    let image = fan_in(&[(0, 180_000); 6], 4096, PFC, 0, 3_000_000);
    let whole = run_everywhere("PFC", &image, None);
    let mut paused = 0;
    for cut_ns in (5_000..60_000).step_by(2_000) {
        let cut = before(&image, cut_ns);
        let queues = cut.switch_states.iter().flat_map(|state| &state.queues);
        if !queues
            .filter(|queue| !queue.queue.is_empty())
            .filter_map(|queue| queue.pfc_state())
            .any(|pfc| pfc.paused_by_controller.iter().any(|set| !set.is_empty()))
        {
            continue;
        }
        paused += 1;
        let label = format!("PFC, cut at {cut_ns} ns");
        let resumed = run_everywhere(&label, &continued(&image, cut), None);
        assert!(
            resumed.host_states == whole.host_states
                && resumed.switch_states == whole.switch_states
                && resumed.pending_events == whole.pending_events,
            "{label}: the continued run ends in another state"
        );
    }
    assert!(paused > 0, "no switch port is paused at a cut");
}
