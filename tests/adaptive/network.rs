//! Whole networks: every discipline, transport and way to lose a packet that the policy admits.
use super::*;

const TRIM: &str = "[switch.trim]\ntrimmed_capacity_bytes = 2000\n";

fn tree(delay_ns: u64, switch: &str, flows: &[String]) -> SimulationImage {
    let net = Net {
        seed: 11,
        topology: TREE,
        delay_ns,
        switch,
    };
    // The timers of DCQCN go on after the last packet.
    lower(&net.text(flows).replace("duration = 20.0", "duration = 3.0")).unwrap()
}

fn dropped(run: &RunResult) -> usize {
    let lost = |a: &&PacketArrivalObservation| a.disposition == ArrivalDisposition::Dropped;
    run.arrivals.iter().filter(lost).count()
}

/// Everything has arrived, and no packet is on its way.
#[track_caller]
pub(super) fn finished(run: &RunResult) {
    for sender in run.host_states.iter().flat_map(|host| &host.generators) {
        let (left, status) = match &sender.kind {
            FlowGeneratorKind::Tcp(tcp) => (tcp.total_bytes - tcp.highest_ack, None),
            FlowGeneratorKind::Roce(pair) => (pair.pacer.total_bytes - pair.snd_una, None),
            _ => (0, Some(sender.next_emission.status)),
        };
        assert_eq!(
            (left, status.unwrap_or(GeneratorStatus::Finished)),
            (0, GeneratorStatus::Finished)
        );
    }
    assert!(run.spray.as_deref().unwrap().packet_choices.is_empty());
}

/// A cross-pod burst of single packets fills short queues. With no delay the next switch reads a
/// packet in the nanosecond in which its last bit leaves, also when it drops it.
#[test]
fn drops_at_an_aggregation_switch_without_delay() {
    for delay in [0, 500] {
        let flows: Vec<_> = (0..12)
            .flat_map(|i| {
                let ends = (i % 7, 7 + i % 2 * 8);
                [0, 1000].map(|gap| {
                    flow("PacketDistribution", ends, 6000, i.into(), "")
                        + &{ flow("PacketDistribution", (ends.1, ends.0), 700, gap + 1, "") }
                })
            })
            .collect();
        let image = tree(delay, &FIFO.replace("64", "1"), &flows);
        let run = check(&image, None);
        finished(&run);
        assert!(
            run.switch_states[8..16]
                .iter()
                .any(|s| s.dropped_packets > 0)
        );
        assert!(run.switch_states[..8].iter().any(|s| s.dropped_packets > 0));
    }
}

#[test]
fn incast_of_sixteen() {
    let topology = TREE
        .replace("k = 4", "k = 6")
        .replace("hosts_per_edge = 2", "hosts_per_edge = 1");
    for delay_ns in [0, 500] {
        let flows: Vec<_> = (0..16)
            .map(|i| match i % 4 {
                0 => tcp((i, 17), 12_000, 0, "TCPReno", false),
                1 => tcp((i, 17), 12_000, 0, "TCPCubic", true),
                2 => tcp((i, 17), 12_000, 0, "DCTCP", true),
                _ => roce((i, 17), 12_000, 0, "none"),
            })
            .collect();
        for flows in forms(&flows) {
            let image = Net {
                seed: 3,
                topology: &topology,
                delay_ns,
                switch: &FIFO.replace("64", "4"),
            }
            .image(&flows);
            let run = check(&image, None);
            finished(&run);
            assert!(dropped(&run) > 0);
        }
    }
}

/// A long packet starts first and a short one at another port ends first. Then a packet arrives in
/// the nanosecond in which the long one has left: it still counts.
#[test]
fn ports_finish_in_the_other_order() {
    let topology = rail(4, 2, 8_000_000_000, 100);
    let at = 5000;
    let image = Net {
        seed: 1,
        topology: &topology,
        delay_ns: 100,
        switch: FIFO,
    }
    .image(&[
        packet((0, 4), 1000, at, 100),
        packet((1, 5), 100, at + 10, 100),
        packet((2, 6), 300, at + 1000, 100),
        packet((3, 7), 300, at + 1000, 100),
    ]);
    let run = check(&image, None);
    let left_leaf = |packet: usize| {
        let id = run.observed_packets[packet].id;
        let mut times = run.departures.iter().filter(|d| d.payload == id);
        times.nth(1).unwrap().time_ns
    };
    assert_eq!((left_leaf(0), left_leaf(1)), (at + 1000, at + 110));
    assert_eq!(run.spray.as_deref().unwrap().switches[0].decisions, 4);
}

/// Data from hosts and from an aggregation switch reaches a leaf in the same nanoseconds.
#[test]
fn hosts_and_switches_at_one_nanosecond() {
    for delay in [0, 500] {
        let mut flows = Vec::new();
        for i in 0..4 {
            flows.push(flow("PacketDistribution", (i, 15 - i), 8000, 0, ""));
            flows.push(flow("PacketDistribution", (15 - i, i), 8000, 0, ""));
            flows.push(flow("PacketDistribution", (i, (i + 2) % 4), 8000, 0, ""));
        }
        let run = check(&tree(delay, FIFO, &flows), None);
        finished(&run);
        let mut shared = 0;
        for pair in run.arrivals.windows(2) {
            shared += usize::from(pair[0].time_ns == pair[1].time_ns);
        }
        assert!(shared > 50, "{shared} equal times");
    }
}

fn mixed(control: &str) -> Vec<String> {
    vec![
        tcp((0, 14), 30_000, 0, "DCTCP", false),
        tcp((1, 15), 30_000, 0, "DCTCP", true),
        tcp((2, 12), 20_000, 500, "TCPReno", true),
        tcp((3, 14), 20_000, 0, "TCPCubic", false),
        roce((4, 14), 20_000, 0, control),
        roce((5, 15), 20_000, 0, control),
        tcp((14, 1), 20_000, 0, "TCPReno", false),
        roce((15, 2), 20_000, 300, control),
    ]
}

#[test]
fn disciplines_and_marks() {
    let ramp = "ecn_capacity_bytes = 9000\n\
                ecn = { kmin_bytes = 1000, kmax_bytes = 8000, pmax = 0.5 }\n";
    let mut marks = 0;
    for (i, discipline) in ["FIFO", "SP", "DRR", "WRR", "WFQ"].into_iter().enumerate() {
        let weights = match discipline {
            "FIFO" => "",
            "SP" => "priorities = [1, 2]\n",
            "WRR" | "WFQ" => "weights = [1, 2]\n",
            _ => "weights = [1000, 2000]\n",
        };
        for (limit, control) in [
            ("capacity = 3\n".to_owned(), "none"),
            (format!("capacity = 0\n{ramp}"), "dcqcn"),
            (
                format!("capacity = 0\n{ramp}ecn_mark = \"departure\"\n"),
                "nscc",
            ),
        ] {
            let switch =
                format!("discipline = \"{discipline}\"\n{weights}drop = \"TailDrop\"\n{limit}");
            let delay = 500 * ((i + control.len()) as u64 % 2);
            for flows in forms(&mixed(control)) {
                let run = check(&tree(delay, &switch, &flows), None);
                finished(&run);
                marks += run.observed_packets.iter().filter(|p| p.ecn_marked).count();
            }
        }
    }
    assert!(marks > 100, "{marks} marks");
}

#[test]
fn trimmed_packets_choose_and_count() {
    let ramp = "ecn_capacity_bytes = 3000\n\
                ecn = { kmin_bytes = 1000, kmax_bytes = 3000, pmax = 0.5 }\n";
    for discipline in [
        "discipline = \"FIFO\"",
        "discipline = \"DRR\"\nweights = [1000, 2000]",
    ] {
        for point in ["arrival", "departure"] {
            let switch = format!(
                "{discipline}\ndrop = \"TailDrop\"\ncapacity = 0\n{ramp}ecn_mark = \"{point}\"\n{TRIM}"
            );
            for delay in [0, 500] {
                let mut flows = mixed("nscc");
                flows.push(roce((6, 14), 20_000, 0, "none"));
                flows.push(roce((7, 14), 20_000, 0, "none"));
                flows.push(roce((0, 13), 20_000, 0, "none"));
                for flows in forms(&flows) {
                    let image = tree(delay, &switch, &flows);
                    let run = check(&image, None);
                    finished(&run);
                    let mut first = 0;
                    for state in &run.switch_states[..16] {
                        let ports = state.queues.iter().filter_map(SwitchQueueState::trim_state);
                        first += ports.map(|port| port.trimmed_packets).sum::<u64>();
                    }
                    assert!(first > 0);
                }
            }
        }
    }
}

/// Leaf 0 trims a packet in the nanosecond in which the host has sent it,
/// and is sending the short form when the next packet chooses.
#[test]
fn a_switch_sends_what_it_has_trimmed() {
    let packet = |ends, bytes, start| flow("PacketDistribution", ends, bytes, start, "");
    let flows = [
        packet((0, 6), 1000, 5),
        roce((0, 6), 900, 1098, "none"),
        packet((8, 14), 902, 198),
        packet((8, 14), 600, 1100),
        packet((8, 14), 200, 1700),
        packet((8, 14), 100, 1910),
        packet((1, 8), 64, 1739),
    ];
    let switch = format!(
        "{}[switch.trim]\nsize_bytes = 64\ntrimmed_capacity_bytes = 256\n\
         control_capacity_bytes = 256\n",
        FIFO.replace("64", "1")
    );
    let image = tree(0, &switch, &flows);
    let run = check(&image, None);
    let trimmed = run.switch_states[0].queues.iter();
    let trimmed = trimmed.filter_map(SwitchQueueState::trim_state);
    assert_eq!(trimmed.map(|port| port.trimmed_packets).sum::<u64>(), 1);
}

/// Processing the header completion at 1917 before the upstream completion
/// at 1884 changes the load seen by packet 92 and sends it to a full queue.
#[test]
fn scalar_rounds_refuse_trimming_with_adaptive_routing() {
    let image = lower(include_str!("timing.toml")).unwrap();
    for cut in [Some(1917), Some(1918), None] {
        let run = check(&image, cut);
        assert!(run.arrivals.contains(&PacketArrivalObservation {
            payload: PayloadId(115),
            time_ns: 1885,
            disposition: ArrivalDisposition::Trimmed,
        }));
        if cut.is_none() {
            assert!(run.arrivals.contains(&PacketArrivalObservation {
                payload: PayloadId(92),
                time_ns: 2537,
                disposition: ArrivalDisposition::Delivered,
            }));
        }
        for mode in [ObservationMode::Summary, ObservationMode::Full] {
            let Err(error) = run_scalar_rounds_with_observations(&image, cut, mode) else {
                panic!(
                    "Scalar rounds accepted adaptive routing with trimming at {cut:?} in {mode:?}"
                );
            };
            let message = error.to_string();
            assert!(message.contains("trimming"), "{message}");
            assert!(message.contains("adaptive routing"), "{message}");
            assert!(
                message.contains("run_scalar_with_observations"),
                "{message}"
            );
        }
    }
}

/// The switches of a rail fabric with slow uplinks and short queues.
#[test]
fn rails() {
    for spines in [1, 2, 3, 4] {
        for delay_ns in [1, 300] {
            let topology = rail(4, spines, 2_000_000_000, delay_ns);
            let flows: Vec<_> = (0..4)
                .flat_map(|i| {
                    [
                        roce((i, 7 - i), 12_000, 0, "none"),
                        tcp((7 - i, i), 12_000, 100, "TCPReno", i % 2 == 0),
                    ]
                })
                .collect();
            for flows in forms(&flows) {
                let image = Net {
                    seed: 9,
                    topology: &topology,
                    delay_ns,
                    switch: &FIFO.replace("64", "3"),
                }
                .image(&flows);
                let run = check(&image, None);
                finished(&run);
                // With one spine there is no choice.
                let decisions = run.spray.as_deref().unwrap().switches[0].decisions;
                assert_eq!(decisions > 0, spines > 1);
            }
        }
    }
}

/// A fat tree given as edges, with host numbers that leave gaps.
#[test]
fn sparse_hosts_of_a_custom_fat_tree() {
    let mut edges = Vec::new();
    for pod in 0..4 {
        for a in 0..2 {
            for b in 0..2 {
                edges.push([2 * pod + a, 8 + 2 * pod + b]);
                edges.push([8 + 2 * pod + b, 16 + 2 * b + a]);
            }
        }
    }
    let flows = [
        roce((1, 6), 20_000, 0, "none"),
        roce((3, 6), 20_000, 0, "none"),
        tcp((6, 1), 20_000, 0, "DCTCP", true),
        tcp((4, 3), 20_000, 0, "TCPReno", false),
    ];
    for flows in forms(&flows) {
        let text = format!(
            "seed = 4\nedges = {edges:?}\nhosts = [1, 3, 4, 6]\nduration = 3.0\n[routing]\n\
         policy = \"Adaptive\"\n[link]\npropagation_ns = 500\n[switch]\nport_rate = 8000000000\n\
         {}{}",
            FIFO.replace("64", "3"),
            flows.concat()
        );
        let image = lower(&text).unwrap();
        assert_eq!(
            (image.host_states.len(), image.switch_states.len()),
            (4, 20)
        );
        let run = check(&image, None);
        finished(&run);
    }
}

/// A ring with clear-to-send beside a tree, over TCP and over RoCE.
#[test]
fn collectives_with_clear_to_send() {
    for (kind, keys) in [
        (
            "TCP",
            "[collective.traffic.tcp]\ncc_algorithm = \"TCPReno\"\n",
        ),
        (
            "RoCE",
            "[collective.traffic.roce]\ncongestion_control = \"none\"\nrecovery = \"selective\"\n\
             reorder_packets = 64\nretry_limit = 1000\nretransmit_timeout_ns = 200000\n",
        ),
    ] {
        let collective = |name: &str, algorithm: &str, ordinal: u32, more: &str| {
            format!(
                r#"
[[collective]]
name = "{name}"
issue_ordinal = {ordinal}
after = "start"
collective_type = "{algorithm}"
{more}
flow_type = "{kind}"
flow_count = 4
sources = [0, 5, 8, 14]
[collective.rendezvous]
slots = 2
chunk_bytes = 4096
consume_ns = 700
[collective.traffic]
initial_delay = 0.0
size = 24000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
{keys}"#
            )
        };
        let parts = [
            "\n[[compute]]\nname = \"start\"\nhosts = [0, 5, 8, 14]\nduration_ns = 1\n".to_owned(),
            collective("tree", "TreeAllReduce", 0, "tree_channels = 2"),
            collective("ring", "RingAllReduce", 1, "sinks = [5, 8, 14, 0]"),
        ];
        for delay in [0, 500] {
            let run = check(&tree(delay, FIFO, &parts), None);
            finished(&run);
        }
    }
}

/// Hosts come first, then one process per switch with a port for each of its links, ascending.
#[test]
fn one_process_per_switch() {
    let image = tree(500, FIFO, &mixed("none"));
    assert_eq!((image.nodes.len(), image.switch_states.len()), (36, 20));
    for (i, state) in image.switch_states.iter().enumerate() {
        assert_eq!(state.physical_switch, i as u64);
        assert_eq!(state.queues.len(), 4);
        let links: Vec<_> = state
            .queues
            .iter()
            .map(|q| q.egress_link.unwrap())
            .collect();
        assert!(links.is_sorted());
        for link in links {
            assert_eq!(image.links[link.0 as usize].source, NodeId(16 + i as u64));
        }
    }
    for (node, i) in image.nodes[16..].iter().zip(0..) {
        assert_eq!((node.kind, node.state_slot), (NodeKind::Switch, i));
    }
}
