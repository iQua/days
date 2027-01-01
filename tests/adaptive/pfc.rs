//! Priority flow control with adaptive routing. A monitor belongs to a port, a pause to a switch.
use super::*;
use std::collections::BTreeSet;

const DISCIPLINES: [&str; 5] = ["FIFO", "SP", "DRR", "WRR", "WFQ"];

fn switch(discipline: &str) -> String {
    let params = match discipline {
        "FIFO" => "",
        "SP" => "priorities = [7, 3]",
        "DRR" => "weights = [1500, 1500]",
        "WRR" => "weights = [1, 1]",
        "WFQ" => "weights = [2, 1]",
        _ => unreachable!(),
    };
    format!("discipline = \"{discipline}\"\ndrop = \"TailDrop\"\ncapacity = 0\n{params}\n")
}

#[track_caller]
fn lossless(net: Net<'_>, host_links: bool, flows: &[String]) -> SimulationImage {
    let mut text = net
        .text(flows)
        .replace("duration = 20.0", "duration = 0.02");
    if !text.contains("[link]") {
        text += "\n[link]\n";
    }
    text = text.replace("[link]\n", "[link]\nmode = \"Pfc\"\n");
    text += &format!(
        "\n[link.pfc]\nhost_links = {host_links}\n\
         xoff = [1500, 1500, 0, 0, 0, 0, 0, 0]\n\
         xon = [1000, 1000, 0, 0, 0, 0, 0, 0]\n\
         buffer_capacity = [200000, 200000, 0, 0, 0, 0, 0, 0]\n"
    );
    lower(&text).unwrap()
}

fn burst(from: u32, to: u32, packets: u64, gap: u64, at: u64, priority: u8) -> String {
    flow("PacketDistribution", (from, to), packets * 1000, at, "")
        .replace("0.000001", &format!("0.{gap:09}"))
        .replace(
            &format!("priority = {}", from % 2),
            &format!("priority = {priority}"),
        )
}

fn fast_hosts(uplink_bps: u64) -> String {
    rail(8, 4, uplink_bps, 500).replace("nic_rate_bps = 8000000000", "nic_rate_bps = 100000000000")
}

fn records(run: &RunResult) -> &[MechanismTransitionRecord] {
    &run.diagnostics.as_ref().unwrap().mechanism_transitions
}

pub(super) fn host_incast() -> SimulationImage {
    lower(include_str!("pfc.toml")).unwrap()
}

pub(super) fn switch_incast(discipline: &str) -> SimulationImage {
    let flows: Vec<_> = (0..8)
        .map(|i| burst(i, 8 + i % 2, 12, 1000, i.into(), u8::from(i < 6)))
        .collect();
    lossless(
        Net {
            seed: 7,
            topology: &rail(8, 2, 100_000_000_000, 500),
            delay_ns: 500,
            switch: &switch(discipline),
        },
        true,
        &flows,
    )
}

#[derive(Default)]
struct Counts {
    silent_host: usize,
    silent_switch: usize,
    bypass: usize,
}

/// Replay the threshold rows independently. Check every received frame, including its delay and
/// controller. A silent crossing is still a request in pfc.csv.
fn audit(image: &SimulationImage, run: &RunResult) -> Counts {
    use MechanismTransitionRecord::{PfcControl, PfcThreshold};
    use PfcControlAction::{Pause, Resume};
    let mut counts = Counts::default();
    let mut asking = BTreeMap::<_, BTreeSet<_>>::new();
    let mut expected = BTreeMap::<_, Vec<_>>::new();
    let mut frames = BTreeMap::<_, Vec<_>>::new();
    let mut paused = BTreeSet::new();
    let mut crossings = 0;
    for r in records(run) {
        match r {
            PfcThreshold(t) => {
                if t.action == PfcOccupancyAction::Drain {
                    let node = image.nodes[t.node.0 as usize];
                    let q =
                        &image.switch_states[node.state_slot as usize].queues[t.queue_id as usize];
                    let link = q.egress_link.unwrap();
                    assert!(!paused.contains(&(link, t.priority)), "{t:?}");
                    if t.priority == 0 && paused.contains(&(link, 1)) {
                        counts.bypass += 1;
                    }
                }
                let Some(action) = t.emitted else { continue };
                crossings += 1;
                let key = (t.node, t.controlled_link, t.priority);
                let ports = asking.entry(key).or_default();
                let was = !ports.is_empty();
                assert_eq!(ports.contains(&t.queue_id), t.before_asserted);
                match action {
                    Pause => assert!(ports.insert(t.queue_id)),
                    Resume => assert!(ports.remove(&t.queue_id)),
                }
                assert_eq!(ports.contains(&t.queue_id), t.after_asserted);
                let link = image.links[t.controlled_link.0 as usize];
                if was == ports.is_empty() {
                    let due = t.key.time_ns + link.delay_ns(64).unwrap();
                    expected.entry(key).or_default().push((due, action));
                } else if image.nodes[link.source.0 as usize].kind == NodeKind::Host {
                    counts.silent_host += 1;
                } else {
                    counts.silent_switch += 1;
                }
            }
            PfcControl(c) => {
                assert_eq!(c.node, image.links[c.controlled_link.0 as usize].source);
                assert_eq!(c.key.origin_node, c.controller);
                let entry = (c.controlled_link, c.priority);
                match c.action {
                    Pause => assert!(paused.insert(entry), "{c:?}"),
                    Resume => assert!(paused.remove(&entry), "{c:?}"),
                }
                frames
                    .entry((c.controller, c.controlled_link, c.priority))
                    .or_default()
                    .push((c.key.time_ns, c.action));
            }
            _ => {}
        }
    }
    assert_eq!(frames, expected);
    assert!(asking.values().all(BTreeSet::is_empty) && paused.is_empty());
    let csv = pfc_transitions_csv(records(run)).unwrap();
    let requests = csv
        .lines()
        .filter(|line| {
            line.contains(",threshold,") && (line.contains(",pause,") || line.contains(",resume,"))
        })
        .count();
    assert_eq!(requests, crossings);
    assert_eq!(run.summary.dropped_packets, 0);
    counts
}

#[test]
fn first_and_last_port_hold_a_host() {
    let image = host_incast();
    let run = check(&image, None);
    let counts = audit(&image, &run);
    assert!(counts.silent_host >= 2);
    let link = image.host_states[0].egress_link;
    let monitors: Vec<_> = image.switch_states[0]
        .queues
        .iter()
        .filter_map(SwitchQueueState::pfc_state)
        .flat_map(|p| &p.ingresses)
        .filter(|i| i.controlled_link == link)
        .collect();
    assert_eq!(monitors.len(), 4);
    assert!(
        monitors
            .iter()
            .all(|i| i.control_channel_index == monitors[0].control_channel_index)
    );
}

#[test]
fn first_and_last_port_hold_a_switch_and_open_class_bypasses() {
    for discipline in DISCIPLINES {
        let image = switch_incast(discipline);
        let run = check(&image, None);
        let counts = audit(&image, &run);
        assert!(counts.silent_switch >= 2, "{discipline}");
        assert!(counts.bypass > 0, "{discipline}");
    }
}

/// Cases 1a–1e. Start the switch in the worked example's blocked state and give it the two
/// releases. The two full network tests above obtain both states by traffic alone.
#[test]
fn six_packets_choose_paused_ports_and_two_ports_ask() {
    let mut image = lossless(
        Net {
            seed: 7,
            topology: &fast_hosts(100_000_000_000),
            delay_ns: 500,
            switch: &switch("FIFO"),
        },
        true,
        &[burst(0, 9, 6, 80, 0, 0)],
    );
    let count = image.nodes.len() as u64;
    for q in &mut image.switch_states[0].queues {
        let link = image.links[q.egress_link.unwrap().0 as usize];
        let peer = image.nodes[link.target.0 as usize];
        if peer.kind != NodeKind::Switch {
            continue;
        }
        q.pfc_state_mut().unwrap().paused_by_controller[0].insert(peer.id);
        // The example steps only the first start on port 5. Pause it again during
        // that transmission (2b), so the automatic completion cannot start packet 4.
        let frames: &[(u64, bool)] = match peer.state_slot {
            5 => &[(2000, false), (2040, true)],
            2 => &[(3000, false)],
            _ => continue,
        };
        for (seq, &(time_ns, pause)) in frames.iter().enumerate() {
            let id = PayloadId::from_node_sequence(peer.id, count, seq as u64).unwrap();
            image.initial_packets.push(PacketDescriptor {
                id,
                flow: FlowId(0),
                size_bytes: 64,
                ecn_marked: false,
                kind: PacketKind::Pfc(PfcHeader {
                    controlled_link: link.id,
                    priority: 0,
                    pause,
                }),
            });
            image.initial_events.push(Event {
                key: EventKey {
                    time_ns,
                    phase: 0,
                    origin_node: peer.id,
                    origin_seq: seq as u64,
                },
                kind: EventKind::RemoteArrival,
                target: link.source,
                payload: id,
            });
        }
    }
    image.initial_packets.sort_by_key(|p| p.id);
    image.initial_events.sort_by_key(|e| e.key);
    image.switch_states[5].next_origin_seq = 2;
    image.switch_states[2].next_origin_seq = 1;
    let six = run_scalar_with_observations(&image, Some(1000), ObservationMode::Full).unwrap();
    let ports: Vec<_> = six
        .observed_packets
        .iter()
        .filter(|p| !matches!(p.kind, PacketKind::Pfc(_)))
        .map(|p| switch_behind(&image, route(&image, &six, p)[1]).unwrap())
        .collect();
    assert_eq!(ports, [4, 2, 5, 5, 3, 2]);
    let full = run_scalar_with_observations(&image, Some(3507), ObservationMode::Full).unwrap();
    let controls: Vec<_> = records(&full)
        .iter()
        .filter_map(|r| match r {
            MechanismTransitionRecord::PfcControl(c) if c.node == NodeId(0) => {
                Some((c.key.time_ns, c.key.origin_seq, c.priority, c.action))
            }
            _ => None,
        })
        .collect();
    use PfcControlAction::{Pause, Resume};
    assert_eq!(controls, [(1326, 0, 0, Pause), (3506, 5, 0, Resume)]);
    assert!(
        full.host_states[0]
            .pfc_state()
            .unwrap()
            .paused_by_controller
            .iter()
            .all(BTreeSet::is_empty)
    );
}

/// Case 4 / C11. Four long transmissions keep three uplinks more heavily loaded than the fourth.
/// The first fifteen packets of host 0 all choose the fourth, before the PAUSE holds back #16.
#[test]
fn one_port_needs_the_whole_reserve() {
    let mut flows = vec![burst(0, 9, 16, 80, 9520, 0)];
    for i in 1..=5 {
        let bytes = if i == 5 { 18000 } else { 40000 };
        let start = 10000 + u64::from(i) - 500 - bytes * 8 / 100;
        flows.push(
            flow("PacketDistribution", (i, 9), bytes, start, "")
                .replace(
                    "low = 1000, high = 1000",
                    &format!("low = {bytes}, high = {bytes}"),
                )
                .replace("priority = 0", "priority = 1"),
        );
    }
    let image = lossless(
        Net {
            seed: 7,
            topology: &fast_hosts(100_000_000_000),
            delay_ns: 500,
            switch: &switch("FIFO"),
        },
        true,
        &flows,
    );
    for (capacity, lost) in [(16074, 0), (15000, 0), (14999, 1)] {
        let mut trial = image.clone();
        let link = trial.host_states[0].egress_link;
        for q in &mut trial.switch_states[0].queues {
            if let Some(p) = q.pfc_state_mut() {
                for m in p.ingresses.iter_mut().filter(|m| m.controlled_link == link) {
                    m.buffer_capacity_bytes[0] = capacity;
                }
            }
        }
        // The two deliberately inadequate reserves test the admission boundary below validation.
        assert_eq!(validate(&trial, Backend::Scalar).is_ok(), capacity == 16074);
        let run = run_scalar(&trial, Some(11221)).unwrap();
        let peak = run.switch_states[0]
            .queues
            .iter()
            .filter_map(SwitchQueueState::pfc_state)
            .flat_map(|p| &p.ingresses)
            .filter(|m| m.controlled_link == link)
            .map(|m| m.occupancy_bytes[0])
            .max();
        assert_eq!(peak, Some(if lost == 0 { 15000 } else { 14000 }));
        assert_eq!(run.summary.dropped_packets, lost);
    }
}

/// No holder table in the packet, event, queue, switch or monitor.
#[test]
#[cfg(target_pointer_width = "64")]
fn no_extra_state_per_port_or_event() {
    use std::mem::size_of;
    assert!(size_of::<Event>() <= 56);
    assert!(size_of::<PacketDescriptor>() <= 64);
    assert!(size_of::<SwitchState>() <= 64);
    assert!(size_of::<SwitchQueueState>() <= 496);
    assert!(size_of::<PfcIngressState>() <= 344);
}

#[test]
fn lane_is_shared_only_across_ports_of_the_same_controller_and_link() {
    let image = host_incast();
    let link = image.host_states[0].egress_link;
    let mut duplicate = image.clone();
    let mut split = image.clone();
    let lane = split.channels.len() as u32;
    let mut ports = 0;
    for (i, q) in image.switch_states[0].queues.iter().enumerate() {
        let Some(pfc) = q.pfc_state() else { continue };
        let Some(j) = pfc.ingresses.iter().position(|m| m.controlled_link == link) else {
            continue;
        };
        let m = &pfc.ingresses[j];
        ports += 1;
        if ports == 2 {
            duplicate.switch_states[0].queues[i]
                .pfc_state_mut()
                .unwrap()
                .ingresses
                .push(m.clone());
            split
                .channels
                .push(image.channels[m.control_channel_index as usize]);
            split.switch_states[0].queues[i]
                .pfc_state_mut()
                .unwrap()
                .ingresses[j]
                .control_channel_index = lane;
        }
    }
    assert_eq!(ports, 4);
    for edited in [duplicate, split] {
        let error = validate(&edited, Backend::Scalar).unwrap_err().to_string();
        assert!(error.contains("duplicate PFC controller"), "{error}");
    }
}

#[path = "pfc_cuts.rs"]
mod cuts;

/// C7–C9. A transfer on each output keeps it busy until the handoff. With
/// `tie`, the next port asks at the same instant the first starts service.
/// A later isolated frame asks and releases in one nanosecond.
#[test]
fn same_time_crossings_keep_the_pause_until_the_last_start() {
    use MechanismTransitionRecord::{PfcControl, PfcThreshold};
    use PfcControlAction::{Pause, Resume};
    for tie in [false, true] {
        let one = |from, to, size, at| {
            flow("PacketDistribution", (from, to), size, at, "").replace(
                "low = 1000, high = 1000",
                &format!("low = {size}, high = {size}"),
            )
        };
        let busy = if tie { 0 } else { 8 };
        let image = lossless(
            Net {
                seed: 7,
                topology: &fast_hosts(100_000_000_000),
                delay_ns: 500,
                switch: &switch("FIFO"),
            },
            true,
            &[
                one(3, 1, 2000, busy),
                one(4, 2, 2000, 24),
                one(0, 1, 1600, 64),
                one(0, 2, 1600, 192),
                one(0, 1, 1600, 2000),
            ],
        );
        let whole = check(&image, None);
        assert_eq!(audit(&image, &whole).silent_host, 2);
        let mut requests = Vec::new();
        let mut frames = Vec::new();
        let link = image.host_states[0].egress_link;
        for record in records(&whole) {
            match record {
                PfcThreshold(t) if t.controlled_link == link => {
                    requests.push((t.key.time_ns, t.emitted.unwrap()));
                }
                PfcControl(c) if c.controlled_link == link => {
                    frames.push((c.key.time_ns, c.action));
                }
                _ => {}
            }
        }
        assert_eq!(
            requests,
            [
                (692, Pause),
                (820, Pause),
                (820 + busy, Resume),
                (844, Resume),
                (2628, Pause),
                (2628, Resume)
            ]
        );
        assert_eq!(
            frames,
            [(1198, Pause), (1350, Resume), (3134, Pause), (3134, Resume)]
        );
    }
}

#[path = "pfc_sweep.rs"]
mod sweep;

/// At 3580 ns the first reverse packet starts service on the same LP that
/// sends a PAUSE to host 0. Data and control need two distinct delay bounds.
pub(super) fn bidirectional() -> SimulationImage {
    lossless(
        Net {
            seed: 7,
            topology: &fast_hosts(8_000_000_000),
            delay_ns: 500,
            switch: &switch("FIFO"),
        },
        true,
        &[burst(0, 9, 10, 80, 2360, 0), burst(9, 0, 10, 80, 0, 1)],
    )
}

#[test]
fn data_and_pause_to_the_same_host_in_one_instant() {
    let image = bidirectional();
    let prefix = check(&image, Some(3581));
    let arrivals: Vec<_> = prefix
        .pending_events
        .iter()
        .filter(|e| e.target == NodeId(0) && e.key.origin_node == NodeId(16))
        .map(|e| {
            let packet = prefix
                .resident_packets
                .iter()
                .find(|p| p.id == e.payload)
                .unwrap();
            (e.key.time_ns, packet.kind.is_control_frame())
        })
        .collect();
    assert_eq!(arrivals, [(4086, true), (4160, false)]);
    let whole = check(&image, None);
    assert!(audit(&image, &whole).silent_host >= 2);
}

/// The port directory is paid for only with switch PFC. It never displaces
/// the class words already read by host cards (including RoCE reply classes).
#[cfg(all(
    feature = "test",
    any(
        all(feature = "metal", target_vendor = "apple"),
        feature = "cuda",
        feature = "cuda-planner-test"
    )
))]
#[test]
fn adaptive_pfc_planes_agree_with_the_size_report() {
    let net = || Net {
        seed: 7,
        topology: TREE,
        delay_ns: 500,
        switch: FIFO,
    };
    let selective = roce((1, 12), 12000, 0, "dcqcn");
    let sack = tcp((0, 12), 12000, 0, "DCTCP", true);
    let plain = net().image(std::slice::from_ref(&sack));
    let card = net().image(std::slice::from_ref(&selective));
    let joint = |flow| lossless(net(), true, &[flow]);
    for (image, pfc) in [
        (plain, false),
        (card, false),
        (bidirectional(), true),
        (switch_incast("WRR"), true),
        (joint(selective), true),
        (joint(sack), true),
    ] {
        let projected = size_default_device_plan(&image).unwrap();
        let verify = |packed: DeviceSizingReport, words: MechanismPlaneWords| {
            let scheduler = |plan: &DeviceSizingReport| {
                plan.planes
                    .iter()
                    .find(|p| p.name == "scheduler_state")
                    .unwrap()
                    .words
            };
            assert_eq!(scheduler(&projected), scheduler(&packed));
            assert_eq!(
                projected.channel_stream_capacity_distribution,
                packed.channel_stream_capacity_distribution
            );
            if !pfc && !image.has_selective_roce() {
                assert_eq!(words.pfc_region_words, 0);
                assert!(words.pfc_class_words.is_empty());
                return;
            }
            assert_eq!(words.pfc_class_words.len(), image.flows.len());
            for (flow, word) in image.flows.iter().zip(words.pfc_class_words) {
                assert_eq!(word as u8, flow.priority);
                assert_eq!((word ^ (word >> 8)) as u8, flow.feedback_priority);
            }
        };
        let mode = ObservationMode::Summary;
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let config = MetalConfig::default();
            verify(
                size_metal_plan_for_testing(&image, None, config, mode).unwrap(),
                mechanism_plane_words_metal_for_testing(&image, config).unwrap(),
            );
        }
        #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
        {
            let config = CudaConfig::default();
            verify(
                size_cuda_plan_for_testing(&image, None, config, mode).unwrap(),
                mechanism_plane_words_cuda_for_testing(&image, config).unwrap(),
            );
            let scans = pfc_state_scans_cuda_plan_for_testing(&image, config).unwrap();
            let debug_layout = cfg!(debug_assertions) && (pfc || image.has_selective_roce());
            assert_eq!(scans, 1 + usize::from(debug_layout), "pfc={pfc}");
        }
    }
}
