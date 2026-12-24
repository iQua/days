//! How the card of a host chooses among the RoCE senders of the host.
//!
//! A sender whose turn has come waits at the card and builds no frame. The free card takes a control
//! packet first, then the waiting senders in turn, by their position. A plain or TCP packet has one
//! place in this round, after all senders. The tests look at the frames that leave the host, so they
//! do not depend on how the state of the card is stored. Every engine must give the same result.

use std::collections::{BTreeMap, HashMap};

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, DcqcnController, DcqcnControllerConfig, EventKind, FlowGeneratorKind,
    GeneratorStatus, ObservationMode, PacketDescriptor, PacketKind, RoceCongestionControl,
    RunResult, SimulationImage, run_cpu_with_observations, run_scalar,
    run_scalar_with_observations, validate,
};

const PLAIN: &str = r#"mode = "None""#;
/// One frame of 1,000 bytes at 100 Gb/s.
const FRAME: u64 = 80;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Sender {
    None,
    Dcqcn,
    Selective,
    Swift,
    Hpcc,
    Tcp,
    /// Frames of 1,000 bytes, one each 80 ns.
    Datagrams,
}

const ROCE: [Sender; 5] = [
    Sender::None,
    Sender::Dcqcn,
    Sender::Selective,
    Sender::Swift,
    Sender::Hpcc,
];

#[derive(Clone, Copy, Debug)]
struct Flow {
    sender: Sender,
    source: usize,
    target: usize,
    start_ns: u64,
    bytes: u64,
    mtu: u64,
    priority: u8,
}

fn flow(sender: Sender, source: usize, target: usize, start_ns: u64, bytes: u64) -> Flow {
    Flow {
        sender,
        source,
        target,
        start_ns,
        bytes,
        mtu: 1000,
        priority: 0,
    }
}

fn traffic(flow: &Flow, timeout_ns: u64) -> String {
    let roce = |control: &str| {
        format!(
            "\n[flow.traffic.roce]\ncongestion_control = \"{control}\"\nretransmit_timeout_ns = {timeout_ns}\nfeedback_priority = 7\n"
        )
    };
    match flow.sender {
        Sender::None => roce("none"),
        Sender::Dcqcn => roce("dcqcn") + "\n[flow.traffic.dcqcn]\nmax_rate_gbps = 100.0\n",
        Sender::Selective => {
            roce("none").replace(
                "retransmit_timeout_ns = 0\n",
                "retransmit_timeout_ns = 1000000\n",
            ) + "recovery = \"selective\"\nreorder_packets = 32640\nretry_limit = 7\n"
        }
        Sender::Swift => {
            roce("swift")
                + "\n[flow.traffic.swift]\nbase_target_ns = 25000\nhop_ns = 1000\nflow_scale_ns = 1000\nmin_cwnd_packets = 0.1\nmax_cwnd_packets = 512\ninitial_cwnd_packets = 512\nai = 1.0\nbeta = 0.8\nmax_cut = 0.5\nema_alpha = 1.0\nrx_packets = 4096\nrx_bytes = 8000000\nrx_service_gbps = 400\nrx_target = 16\n"
        }
        Sender::Hpcc => {
            roce("hpcc")
                + "nack_interval_ns = 1000\n\n[flow.traffic.hpcc]\nbase_rtt_ns = 10000\nai_bytes = 40\nint_bytes_per_hop = 42\n"
        }
        Sender::Tcp => "\n[flow.traffic.tcp]\ncc_algorithm = \"Reno\"\n".to_owned(),
        Sender::Datagrams => String::new(),
    }
}

/// `hosts` hosts at one switch with links of 100 Gb/s that take 1,000 ns. The flows come in the order
/// of their source and target, so their ids and the places at a host follow this order.
fn star(
    hosts: usize,
    link: &str,
    timeout_ns: u64,
    stop_ns: u64,
    flows: &[Flow],
) -> SimulationImage {
    let edges: Vec<_> = (0..hosts)
        .map(|host| format!("[{host}, {hosts}]"))
        .collect();
    let names: Vec<_> = (0..hosts).map(|host| host.to_string()).collect();
    let mut text = format!(
        r#"seed = 41
edges = [{}]
hosts = [{}]
duration = 0.{stop_ns:09}

[switch]
port_rate = 100000000000
capacity = 65536
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 1000
{link}
"#,
        edges.join(", "),
        names.join(", ")
    );
    for flow in flows {
        let (kind, gap) = match flow.sender {
            Sender::Tcp => ("TCP", "1"),
            Sender::Datagrams => ("PacketDistribution", "0.00000008"),
            _ => ("RoCE", "1"),
        };
        text += &format!(
            r#"
[[flow]]
flow_type = "{kind}"
priority = {}
graph = [[{}, {}]]

[flow.traffic]
initial_delay = 0.{:09}
size = {}
arr_dist = {{ type = "Uniform", low = {gap}, high = {gap} }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {mtu}, high = {mtu} }}
{}"#,
            flow.priority,
            flow.source,
            flow.target,
            flow.start_ns,
            flow.bytes,
            traffic(flow, timeout_ns),
            mtu = flow.mtu,
        );
    }
    let file = tempfile::NamedTempFile::new().expect("a temporary file");
    std::fs::write(file.path(), &text).expect("write the scenario");
    compile_config(file.path()).unwrap_or_else(|error| panic!("{error}\n{text}"))
}

fn full(image: &SimulationImage) -> RunResult {
    run_scalar_with_observations(image, None, ObservationMode::Full).expect("the run succeeds")
}

fn before(image: &SimulationImage, time: u64) -> RunResult {
    run_scalar(image, Some(time)).expect("the prefix runs")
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

/// The packets that leave a host, in order: the time at which the transmission starts, and the packet.
fn departures(
    image: &SimulationImage,
    run: &RunResult,
    host: usize,
) -> Vec<(u64, PacketDescriptor)> {
    let packets: HashMap<_, _> = run.observed_packets.iter().map(|p| (p.id, *p)).collect();
    // The source of a packet is the first LP that it leaves.
    let mut first = BTreeMap::new();
    for departure in &run.departures {
        let time = first.entry(departure.payload).or_insert(departure.time_ns);
        *time = departure.time_ns.min(*time);
    }
    let rate = image.links[0].rate_bps;
    let node = image.nodes[host].id;
    let mut leaving: Vec<_> = first
        .iter()
        .map(|(id, end)| (*end, packets[id]))
        .filter(|(_, packet)| {
            let flow = &image.flows[packet.flow.0 as usize];
            let source = if packet.kind.is_data() || packet.kind == PacketKind::Data {
                flow.source
            } else {
                flow.target
            };
            source == node
        })
        .map(|(end, packet)| {
            (
                end - (packet.size_bytes * 8_000_000_000).div_ceil(rate),
                packet,
            )
        })
        .collect();
    leaving.sort_by_key(|(start, packet)| (*start, packet.id));
    leaving
}

fn order(image: &SimulationImage, run: &RunResult, host: usize, from: u64, to: u64) -> Vec<u64> {
    departures(image, run, host)
        .iter()
        .filter(|(start, _)| (from..to).contains(start))
        .map(|(_, packet)| packet.flow.0)
        .collect()
}

/// Whether the order repeats one round, in which each of `places` occurs once and in this order.
fn in_turn(order: &[u64], places: &[u64]) -> bool {
    let start = places.iter().position(|flow| Some(flow) == order.first());
    start.is_some_and(|start| {
        order
            .iter()
            .enumerate()
            .all(|(i, flow)| *flow == places[(start + i) % places.len()])
    })
}

/// A flow of 100 kB starts beside four long ones that have no window. It gets a fifth of the link at
/// once: 100 frames take 5 * 100 * 80 ns = 40 us. Nothing is lost, so nothing is sent twice.
#[test]
fn a_short_flow_does_not_wait_behind_the_windows_of_others() {
    for sender in [Sender::None, Sender::Dcqcn, Sender::Selective] {
        let mut flows: Vec<_> = (1..5)
            .map(|target| flow(sender, 0, target, 0, 4_000_000))
            .collect();
        flows.push(flow(sender, 0, 5, 100_000, 100_000));
        let image = star(6, PLAIN, 200_000, 2_500_000, &flows);
        let run = full(&image);
        let frames: Vec<_> = departures(&image, &run, 0)
            .into_iter()
            .filter(|(_, packet)| packet.flow.0 == 4)
            .collect();
        let last = frames.last().expect("the short flow sends").0;
        assert!(
            last <= 100_000 + 100 * 5 * FRAME,
            "{sender:?}: the last frame of the short flow leaves after {} ns",
            last - 100_000
        );
        assert_eq!(frames.len(), 100, "{sender:?}: a frame leaves twice");
    }
}

/// The senders of one host start at different times. As soon as all of them have started, the card
/// serves them in turn, by position, with and without credits. With credits, one credit return per
/// packet sets the pace, and no sender may win every credit.
#[test]
fn senders_that_start_at_different_times_are_served_in_turn() {
    let credit = "mode = \"Credit\"\n\n[link.credit]\ninitial_credits = 16\nunit_bytes = 1000\ncoalesce_units = 1";
    for (label, link) in [("no control", PLAIN), ("credits", credit)] {
        for sender in ROCE {
            let bytes = if sender == Sender::Swift || sender == Sender::Hpcc {
                200_000
            } else {
                1_000_000
            };
            // The last position starts first.
            let flows = [
                flow(sender, 0, 1, 2_170, bytes),
                flow(sender, 0, 2, 1_090, bytes),
                flow(sender, 0, 3, 0, bytes),
            ];
            let image = star(4, link, 0, 1_000_000, &flows);
            let run = full(&image);
            let order = order(&image, &run, 0, 3_000, 20_000);
            assert!(
                order.len() > 60,
                "{label}, {sender:?}: {} frames",
                order.len()
            );
            assert!(
                in_turn(&order, &[0, 1, 2]),
                "{label}, {sender:?}: {:?}",
                &order[..30]
            );
        }
    }
}

/// The host queue never holds a frame of a RoCE sender: the frame is built when the card is free.
/// Here two hosts send to one, and the switch pauses their class again and again.
#[test]
fn no_frame_of_a_roce_sender_waits_in_the_host_queue() {
    let pfc = "mode = \"Pfc\"\n\n[link.pfc]\nhost_links = true\nbuffer_capacity = [640000, 0, 0, 0, 0, 0, 0, 0]\nxoff = [20000, 0, 0, 0, 0, 0, 0, 0]\nxon = [10000, 0, 0, 0, 0, 0, 0, 0]";
    for sender in ROCE {
        let flows = [
            flow(sender, 0, 2, 0, 300_000),
            flow(sender, 0, 2, 0, 300_000),
            flow(sender, 1, 2, 0, 300_000),
            flow(sender, 1, 2, 0, 300_000),
        ];
        let image = star(3, pfc, 0, 1_000_000, &flows);
        for time in (0..60_000).step_by(1_999) {
            let cut = before(&image, time);
            let waiting: usize = cut.host_states[..2].iter().map(|h| h.queue.len()).sum();
            assert_eq!(waiting, 0, "{sender:?} at {time} ns");
        }
        run_everywhere("pauses", &image, None);
    }
}

/// While class 0 is paused, the card goes on with the sender of class 1. After the RESUME the round
/// goes on after the place served last.
#[test]
fn the_card_skips_a_paused_class() {
    let pfc = "mode = \"Pfc\"\n\n[link.pfc]\nhost_links = true\nbuffer_capacity = [640000, 0, 0, 0, 0, 0, 0, 0]\nxoff = [20000, 0, 0, 0, 0, 0, 0, 0]\nxon = [10000, 0, 0, 0, 0, 0, 0, 0]";
    let bytes = 4_000_000;
    let mut other = flow(Sender::None, 0, 3, 0, bytes);
    other.priority = 1;
    let flows = [
        flow(Sender::None, 0, 2, 0, bytes),
        other,
        flow(Sender::None, 0, 4, 0, bytes),
        flow(Sender::None, 1, 2, 0, bytes),
        flow(Sender::None, 5, 2, 0, bytes),
    ];
    let image = star(6, pfc, 0, 2_000_000, &flows);
    let run = full(&image);
    // All three senders wait all the time, so the place served last and the pauses decide alone.
    let (mut next, mut paused, mut open) = (0, 0, 0);
    for (start, packet) in departures(&image, &run, 0) {
        if start > 100_000 {
            break;
        }
        // The arrivals of an instant come before the choice of the card.
        let link = before(&image, start + 1).host_states[0].pfc.clone();
        let chosen = if link.expect("the link has PFC").is_paused(0) {
            paused += 1;
            1
        } else {
            open += 1;
            next
        };
        assert_eq!(packet.flow.0, chosen, "at {start} ns");
        next = (chosen + 1) % 3;
    }
    assert!(paused > 20 && open > 20, "{paused} paused, {open} open");
}

/// The first sender has frames of 1,000 bytes and the second one of 4,000. If the credits are too few
/// for the large frame whose turn it is, the card waits and does not take a small one instead.
#[test]
fn the_card_waits_for_the_credits_of_the_frame_it_has_chosen() {
    let credit = "mode = \"Credit\"\n\n[link.credit]\ninitial_credits = 5\nunit_bytes = 1000\ncoalesce_units = 1";
    for sender in ROCE {
        let mut large = flow(sender, 0, 2, 0, 400_000);
        large.mtu = 4_000;
        let flows = [flow(sender, 0, 1, 0, 100_000), large];
        let image = star(3, credit, 0, 1_000_000, &flows);
        let run = full(&image);
        let order = order(&image, &run, 0, 0, 60_000);
        assert!(order.len() > 20, "{sender:?}: {} frames", order.len());
        assert!(in_turn(&order, &[0, 1]), "{sender:?}: {:?}", &order[..20]);
        run_everywhere("credits", &image, None);
    }
}

/// Plain and TCP packets wait in the host queue. The queue has one place in the round, after all
/// senders.
#[test]
fn the_host_queue_has_one_place_in_the_round() {
    for other in [Sender::Datagrams, Sender::Tcp] {
        let flows = [
            flow(Sender::None, 0, 1, 0, 1_000_000),
            flow(other, 0, 2, 0, 200_000),
            flow(Sender::None, 0, 3, 0, 1_000_000),
        ];
        let image = star(4, PLAIN, 0, 2_000_000, &flows);
        let run = full(&image);
        let order = order(&image, &run, 0, 0, 200_000);
        // TCP sends its packets in groups, so its place is empty at times.
        let last = order
            .iter()
            .rposition(|flow| *flow == 1)
            .expect("the queue is served");
        let mut rounds = 0;
        for four in order[..last].windows(4) {
            if four[0] == 1 && four[3] == 1 {
                rounds += 1;
            }
        }
        assert!(
            order.windows(2).all(|pair| pair != [1, 1]),
            "{other:?}: the queue is served twice in a row"
        );
        assert!(rounds > 10, "{other:?}: {:?}", &order[..30]);
        run_everywhere("a mixed host", &image, None);
    }
}

/// ACKs leave before every frame of a sender.
#[test]
fn a_control_packet_leaves_first() {
    for sender in ROCE {
        let flows = [
            flow(sender, 0, 1, 0, 200_000),
            flow(sender, 0, 2, 0, 200_000),
            flow(sender, 1, 0, 0, 200_000),
        ];
        let image = star(3, PLAIN, 0, 1_000_000, &flows);
        let run = full(&image);
        let mut replies = 0;
        for (start, packet) in departures(&image, &run, 0) {
            if packet.kind.is_roce_control() {
                // The frame that caused the reply came while at most one other packet was on its way.
                let arrival = run
                    .arrivals
                    .iter()
                    .filter(|a| a.time_ns <= start)
                    .map(|a| a.time_ns)
                    .max()
                    .expect("a frame came before its reply");
                assert!(start - arrival <= FRAME * 2, "{sender:?} at {start} ns");
                replies += 1;
            }
        }
        assert!(replies > 100, "{sender:?}: {replies}");
    }
}

/// A sender whose next turn comes before the card is free again waits there and has no tick.
#[test]
fn a_sender_at_line_rate_has_no_tick() {
    for sender in [
        Sender::None,
        Sender::Dcqcn,
        Sender::Selective,
        Sender::Swift,
    ] {
        let image = star(2, PLAIN, 0, 1_000_000, &[flow(sender, 0, 1, 0, 100_000)]);
        for time in [1_001, 2_039, 5_000] {
            let cut = before(&image, time);
            assert_eq!(
                cut.host_states[0].generators[0].next_emission.status,
                GeneratorStatus::Scheduled
            );
            let ticks = cut
                .pending_events
                .iter()
                .filter(|e| e.kind == EventKind::PacingTimer && e.target == image.nodes[0].id)
                .count();
            assert_eq!(ticks, 0, "{sender:?} at {time} ns");
        }
        let run = full(&image);
        let starts: Vec<_> = departures(&image, &run, 0).iter().map(|d| d.0).collect();
        let expected: Vec<_> = (0..100).map(|frame| frame * FRAME).collect();
        assert_eq!(starts, expected, "{sender:?}");
    }
}

/// The next frame may leave one frame time, at the present rate, after the last one: at 40 Gb/s a
/// frame of 1,000 bytes each 200 ns.
#[test]
fn the_rate_sets_the_time_between_two_frames() {
    let mut image = star(
        2,
        PLAIN,
        0,
        1_000_000,
        &[flow(Sender::Dcqcn, 0, 1, 0, 100_000)],
    );
    let FlowGeneratorKind::Roce(sender) = &mut image.host_states[0].generators[0].kind else {
        panic!("a RoCE sender");
    };
    let rate = 40_000_000_000;
    sender.controller.config.initial_rate_bps = rate;
    sender.controller.current_rate_bps = rate;
    sender.controller.target_rate_bps = rate;
    let run = full(&image);
    let starts: Vec<_> = departures(&image, &run, 0).iter().map(|d| d.0).collect();
    let expected: Vec<_> = (0..100).map(|frame| frame * 200).collect();
    assert_eq!(starts, expected);
}

/// The window follows the rate. The first sender waits at the card when a cut by a timer comes due at
/// 120 ns, which halves its window from 2,000 to 1,000 bytes. The card has chosen it at 160 ns, with
/// 1,000 bytes on their way, so it sends that frame. The cut counts from then on: the sender rests
/// until its first ACK.
#[test]
fn a_chosen_sender_sends_although_a_timer_has_closed_its_window() {
    let flows = [
        flow(Sender::Dcqcn, 0, 1, 0, 100_000),
        flow(Sender::None, 0, 2, 0, 1_000_000),
    ];
    let mut image = star(3, PLAIN, 0, 1_000_000, &flows);
    let FlowGeneratorKind::Roce(sender) = &mut image.host_states[0].generators[0].kind else {
        panic!("a RoCE sender");
    };
    sender.window_bytes = 2_000;
    sender.variable_window = true;
    sender.controller.config.decrease_interval_ns = 119;
    sender.controller.on_feedback(0);
    let run = full(&image);
    let starts: Vec<_> = departures(&image, &run, 0)
        .iter()
        .filter(|(start, packet)| packet.flow.0 == 0 && *start < 2_000)
        .map(|(start, _)| *start)
        .collect();
    assert_eq!(starts, [0, 160]);
    run_everywhere("a cut while the sender waits", &image, None);
}

/// A selective sender whose retries are used up freezes its controller at the last timeout. A tick of
/// alpha at this very time still counts, like every other change that was due by then. The frame
/// starts at 0 ns and its repair at 1,000 ns, so the last timeout is at 2,000 ns. The first ACK comes
/// later.
#[test]
fn a_sender_that_gives_up_counts_the_tick_of_alpha_at_that_time() {
    let mut image = star(
        2,
        PLAIN,
        0,
        3_000,
        &[flow(Sender::Selective, 0, 1, 0, 1_000)],
    );
    let host = &mut image.host_states[0];
    let id = host.generators[0].flow;
    let FlowGeneratorKind::Roce(sender) = &mut host.generators[0].kind else {
        panic!("a RoCE sender");
    };
    let rate = sender.controller.current_rate_bps;
    sender.rto_ns = 1_000;
    sender.congestion_control = RoceCongestionControl::Dcqcn;
    sender.controller = DcqcnController::pristine(DcqcnControllerConfig {
        initial_rate_bps: rate,
        minimum_rate_bps: 1_000_000,
        maximum_rate_bps: rate,
        additive_rate_bps: 1_000_000,
        hyper_rate_bps: 1_000_000,
        g_q63: 1 << 59,
        alpha_interval_ns: 2_000,
        decrease_interval_ns: 1_000_000,
        increase_interval_ns: 1_000_000,
        fast_recovery_steps: 1,
        clamp_target_rate: false,
    });
    sender.controller.on_feedback(0);
    let selective = host
        .roce_selective
        .as_deref_mut()
        .expect("a selective host");
    selective.senders[0].retry_limit = 1;

    let run = run_everywhere("a tick of alpha at the last timeout", &image, None);
    let host = &run.host_states[0];
    assert!(host.selective_sender(id).expect("the sender").exhausted);
    let FlowGeneratorKind::Roce(sender) = &host.generators[0].kind else {
        panic!("a RoCE sender");
    };
    assert_eq!(sender.controller.next_alpha_ns, 4_000);
    assert_eq!(sender.controller.alpha_q63, (1 << 63) - (1 << 59));
}

/// A run that is cut and continued ends in the same state, also while senders wait at the card.
#[test]
fn a_run_continues_while_senders_wait() {
    let credit = "mode = \"Credit\"\n\n[link.credit]\ninitial_credits = 8\nunit_bytes = 1000\ncoalesce_units = 2";
    for (label, link) in [("plain", PLAIN), ("credits", credit)] {
        for sender in ROCE {
            let flows = [
                flow(sender, 0, 1, 300, 100_000),
                flow(sender, 0, 2, 0, 100_000),
                flow(sender, 0, 2, 100, 100_000),
            ];
            let image = star(3, link, 0, 1_000_000, &flows);
            let whole = run_everywhere(label, &image, None);
            for cut_ns in [333, 1_760, 5_001, 12_345] {
                let label = format!("{label}, {sender:?}, cut at {cut_ns} ns");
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
}

/// The devices keep one bit per sender. With 140 senders in two classes at one host the bits of a
/// class take three words, and the choice goes over their borders, past a paused class and from the
/// last sender to the first. Checkpoints during the pauses start from waiting senders.
#[test]
fn a_host_with_many_senders_in_two_classes_gives_one_result() {
    let pfc = "mode = \"Pfc\"\n\n[link.pfc]\nhost_links = true\nbuffer_capacity = [640000, 640000, 0, 0, 0, 0, 0, 0]\nxoff = [20000, 20000, 0, 0, 0, 0, 0, 0]\nxon = [10000, 10000, 0, 0, 0, 0, 0, 0]";
    for sender in ROCE {
        let mut flows = Vec::new();
        for i in 0..140 {
            let mut flow = flow(sender, 0, 2 + i % 2, i as u64 * 40, 5_000);
            flow.priority = u8::from(i % 5 == 0);
            flows.push(flow);
        }
        for (source, target) in [(1, 2), (1, 3), (4, 2), (4, 3)] {
            flows.push(flow(sender, source, target, 0, 300_000));
        }
        let image = star(5, pfc, 0, 2_000_000, &flows);
        let run = run_everywhere("many senders", &image, None);
        let finished = run.host_states[0].generators.iter();
        assert_eq!(
            finished
                .filter(|g| g.next_emission.status == GeneratorStatus::Finished)
                .count(),
            140,
            "{sender:?}"
        );
        let mut waiting_behind_a_pause = 0;
        for cut_ns in [6_000, 20_000, 40_001] {
            let cut = run_everywhere("many senders, cut", &image, Some(cut_ns));
            let pfc = cut.host_states[0].pfc.as_ref().expect("PFC");
            waiting_behind_a_pause += (0..2)
                .filter(|class| pfc.is_paused(*class) && pfc.waiting[*class].len() > 1)
                .count();
            run_everywhere("many senders, continued", &continued(&image, cut), None);
        }
        assert!(waiting_behind_a_pause > 0, "{sender:?}: no pause at a cut");
    }
}
