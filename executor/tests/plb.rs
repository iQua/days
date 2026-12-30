//! PLB (R29): the worked cases of `proofs/Proof/Plb/Examples.lean`, then random events against a
//! plain reference.

use std::fs;
use std::path::Path;
use std::process::{self, Command};

use days_executor::plb::{
    AckEvent, DIR_FEEDBACK, KIND_HAS_LABEL, KIND_LABEL_SHIFT, LABEL_COUNT, PlbConfig, PlbPair,
    PlbRefusal, PlbState, TAG_LABEL, accept, compute_plb, config_valid, feedback_key, label_in,
    label_of, path_of_label, state_valid, with_label,
};
use days_executor::spray::{
    DIR_FORWARD, TAG_FLOW_KEY, TAG_HOP, TAG_OFFSET, TAG_RANDOM, TAG_STRIDE,
    collect_pair_forward_hops, ecmp_rank, fabric_shape_valid, flow_key,
};
use days_executor::{LinkId, SprayFabric, SprayFabricKind};

/// 1.5, 0.5 and 3 rounds.
const CONFIG: PlbConfig = PlbConfig {
    target_multiplier_q16: 98_304,
    congestion_threshold_q16: 32_768,
    attempt_threshold: 3,
};

/// An ACK of `packets` packets. The target is 1000 ns, so with `CONFIG` a delay above 1500 ns is
/// congested.
fn ack(packets: u64, delay: u64, window_q16: u64) -> AckEvent {
    AckEvent {
        packets_acked: packets,
        smoothed_delay_ns: delay,
        delay_target_ns: 1000,
        old_window_q16: window_q16,
    }
}

type Row = (u32, u32, u32, u64);

fn state(row: Row) -> PlbState {
    PlbState {
        acked: row.0,
        congested: row.1,
        congested_rounds: row.2,
        moves: row.3,
    }
}

fn row(state: PlbState) -> Row {
    (
        state.acked,
        state.congested,
        state.congested_rounds,
        state.moves,
    )
}

fn step(config: PlbConfig, before: Row, event: AckEvent) -> (Row, bool) {
    let (after, moved) = compute_plb(config, state(before), event);
    (row(after), moved)
}

/* 1. Is the ACK congested? */

#[test]
fn a_delay_at_the_bound_is_not_congested() {
    let after = step(CONFIG, (0, 0, 0, 0), ack(2, 1500, 524_288));
    assert_eq!(after, ((2, 0, 0, 0), false));
}

#[test]
fn one_nanosecond_more_is_congested_and_all_packets_count() {
    let after = step(CONFIG, (0, 0, 0, 0), ack(2, 1501, 524_288));
    assert_eq!(after, ((2, 2, 0, 0), false));
}

#[test]
fn the_default_multiplier_is_rounded_to_q16() {
    for (delay, congested) in [(25_249, 0), (25_250, 1)] {
        let event = AckEvent {
            packets_acked: 1,
            smoothed_delay_ns: delay,
            delay_target_ns: 25_000,
            old_window_q16: 131_072,
        };
        let after = step(PlbConfig::DEFAULT, (0, 0, 0, 0), event);
        assert_eq!(after, ((1, congested, 0, 0), false), "{delay} ns");
    }
}

/* 2. Does the round end? */

#[test]
fn a_full_window_ends_the_round_and_a_clean_round_clears_the_row() {
    let after = step(CONFIG, (3, 0, 2, 0), ack(1, 100, 262_144));
    assert_eq!(after, ((0, 0, 0, 0), false));
}

#[test]
fn a_window_with_a_fraction_needs_the_next_whole_packet() {
    let after = step(CONFIG, (3, 0, 2, 0), ack(1, 100, 294_912));
    assert_eq!(after, ((4, 0, 2, 0), false));
    let after = step(CONFIG, (4, 0, 2, 0), ack(1, 100, 294_912));
    assert_eq!(after, ((0, 0, 0, 0), false));
}

#[test]
fn below_a_window_of_one_packet_each_packet_is_a_round() {
    let after = step(CONFIG, (0, 0, 0, 0), ack(1, 2000, 16_384));
    assert_eq!(after, ((0, 0, 1, 0), false));
}

#[test]
fn a_repeated_ack_ends_no_empty_round() {
    let after = step(CONFIG, (0, 0, 1, 0), ack(0, 9000, 16_384));
    assert_eq!(after, ((0, 0, 1, 0), false));
}

#[test]
fn a_repeated_ack_can_end_a_round_whose_window_has_shrunk() {
    let after = step(CONFIG, (4, 4, 1, 0), ack(0, 100, 196_608));
    assert_eq!(after, ((0, 0, 2, 0), false));
}

/* 3. Is the round congested? */

#[test]
fn a_round_at_the_threshold_is_congested() {
    let after = step(CONFIG, (2, 2, 0, 0), ack(2, 100, 262_144));
    assert_eq!(after, ((0, 0, 1, 0), false));
}

#[test]
fn a_round_below_the_threshold_breaks_the_row() {
    let after = step(CONFIG, (2, 2, 2, 0), ack(3, 100, 262_144));
    assert_eq!(after, ((0, 0, 0, 0), false));
}

/* 4. Does the flow move? */

#[test]
fn the_third_congested_round_in_a_row_moves_the_flow() {
    let after = step(CONFIG, (0, 0, 2, 7), ack(4, 2000, 262_144));
    assert_eq!(after, ((0, 0, 0, 8), true));
}

#[test]
fn the_second_congested_round_does_not() {
    let after = step(CONFIG, (0, 0, 1, 7), ack(4, 2000, 262_144));
    assert_eq!(after, ((0, 0, 2, 7), false));
}

#[test]
fn with_a_threshold_of_one_each_congested_round_moves_the_flow() {
    let config = PlbConfig {
        attempt_threshold: 1,
        ..CONFIG
    };
    let after = step(config, (0, 0, 0, 0), ack(4, 2000, 262_144));
    assert_eq!(after, ((0, 0, 0, 1), true));
}

#[test]
fn one_clean_round_starts_the_row_again() {
    let mut now = PlbState::default();
    let moves = [2000, 2000, 100, 2000, 2000, 2000].map(|delay| {
        let (next, moved) = compute_plb(CONFIG, now, ack(4, delay, 262_144));
        now = next;
        moved
    });
    assert_eq!(moves, [false, false, false, false, false, true]);
}

/* 5. The case that the authors of Falcon test */

#[test]
fn the_case_of_the_simulator_of_the_authors_of_falcon() {
    let config = PlbConfig {
        target_multiplier_q16: 78_643,
        congestion_threshold_q16: 32_768,
        attempt_threshold: 5,
    };
    let mut now = PlbState::default();
    let events = [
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
    ];
    for (packets, delay, expected) in events {
        now = compute_plb(config, now, ack(packets, delay, 4_194_304)).0;
        assert_eq!(row(now), expected);
    }
}

/* 6. PLB beside Swift: which event runs it */

mod swift {
    use super::*;
    use days_executor::swift::{
        SwiftFeedbackKind, SwiftScaleTable, build_scale_table, div_ceil_u64, effective_cwnd_q16,
        emit, fabric_delay_target, on_feedback, on_timeout, pack_ack_meta,
    };
    use days_executor::{PayloadId, SwiftAckHeader, SwiftGenerator};

    /// The rule of `PlbSpec.onFeedback`: Swift's step, then PLB. This is what the engines will do.
    fn feedback(
        config: PlbConfig,
        swift: &mut SwiftGenerator,
        plb: &mut PlbState,
        emitted: u64,
        kind: SwiftFeedbackKind,
        acknowledgment: u64,
    ) -> bool {
        let table = scale_table(swift);
        let before = swift.snd_una;
        let delay_target_ns = fabric_delay_target(swift, &table);
        let old_window_q16 = effective_cwnd_q16(swift);
        let header = SwiftAckHeader {
            acknowledgment,
            t1_ns: 1000,
            meta: pack_ack_meta(500, 0, true),
        };
        on_feedback(swift, emitted, &table, kind, header, 5000).unwrap();
        // A NACK for the receive buffer is no ACK event, nor is feedback behind the first
        // unacknowledged byte or the feedback that ends the flow.
        if kind == SwiftFeedbackKind::ResourceNack
            || acknowledgment < before
            || acknowledgment >= swift.total_bytes
        {
            return false;
        }
        let event = AckEvent {
            packets_acked: div_ceil_u64(swift.snd_una - before, swift.mtu_bytes),
            smoothed_delay_ns: swift.smoothed_delay_ns,
            delay_target_ns,
            old_window_q16,
        };
        let (next, moved) = compute_plb(config, *plb, event);
        *plb = next;
        moved
    }

    fn scale_table(swift: &SwiftGenerator) -> SwiftScaleTable {
        build_scale_table(
            swift.min_cwnd_q16,
            swift.max_cwnd_packets * 65_536,
            swift.flow_scale_ns,
        )
    }

    /// 10 packets of 1000 bytes. 4 have left, none is acknowledged, both windows are 2 packets and
    /// the target is 1000 ns. The feedback has a delay of 3500 ns, so it is congested.
    fn sender() -> SwiftGenerator {
        SwiftGenerator {
            mtu_bytes: 1000,
            total_bytes: 10_000,
            pacing_timer_payload: PayloadId(0),
            next_psn: 4000,
            snd_una: 0,
            rto_ns: 100_000,
            min_rto_ns: 100_000,
            rto_deadline_ns: 101_000,
            base_target_ns: 1000,
            hop_ns: 0,
            flow_scale_ns: 0,
            smoothed_rtt_ns: 0,
            smoothed_delay_ns: 0,
            fcwnd_q16: 131_072,
            ncwnd_q16: 131_072,
            fabric_marker_ns: 0,
            nic_marker_ns: 0,
            inter_packet_gap_ns: 0,
            last_send_ns: 1000,
            min_cwnd_q16: 66,
            max_cwnd_packets: 1000,
            ai_q16: 65_536,
            beta_q16: 52_429,
            max_cut_q16: 32_768,
            ema_q16: 65_536,
            retransmit_count: 0,
            forward_hops: 4,
            rx_target: 16,
            ncwnd_direction: 0,
            has_sample: false,
            has_sent: true,
            in_retransmit: false,
            pacer_armed: false,
        }
    }

    /// First unacknowledged byte, network window, PLB state and move after one feedback packet.
    /// One congested round stands before it, and two move the flow.
    fn after(
        mut swift: SwiftGenerator,
        kind: SwiftFeedbackKind,
        acknowledgment: u64,
    ) -> (u64, u64, Row, bool) {
        let config = PlbConfig {
            attempt_threshold: 2,
            ..PlbConfig::DEFAULT
        };
        let mut plb = state((0, 0, 1, 0));
        let emitted = swift.next_psn;
        let moved = feedback(config, &mut swift, &mut plb, emitted, kind, acknowledgment);
        (swift.snd_una, swift.fcwnd_q16, row(plb), moved)
    }

    #[test]
    fn an_ack_that_fills_the_window_moves_the_flow() {
        let result = after(sender(), SwiftFeedbackKind::Ack, 2000);
        assert_eq!(result, (2000, 65_536, (0, 0, 0, 1), true));
    }

    #[test]
    fn the_window_before_the_ack_counts() {
        let result = after(sender(), SwiftFeedbackKind::Ack, 1000);
        assert_eq!(result, (1000, 65_536, (1, 1, 1, 0), false));
    }

    #[test]
    fn a_nack_for_a_lost_packet_runs_the_rule() {
        let result = after(sender(), SwiftFeedbackKind::Nack, 2000);
        assert_eq!(result, (2000, 65_536, (0, 0, 0, 1), true));
        let result = after(sender(), SwiftFeedbackKind::Nack, 0);
        assert_eq!(result, (0, 65_536, (0, 0, 1, 0), false));
    }

    #[test]
    fn a_nack_for_the_receive_buffer_does_not() {
        let result = after(sender(), SwiftFeedbackKind::ResourceNack, 2000);
        assert_eq!(result, (2000, 65_536, (0, 0, 1, 0), false));
    }

    #[test]
    fn stale_feedback_changes_nothing() {
        let mut swift = SwiftGenerator {
            snd_una: 2000,
            ..sender()
        };
        let before = swift;
        let mut plb = state((2, 2, 1, 0));
        let config = PlbConfig {
            attempt_threshold: 2,
            ..PlbConfig::DEFAULT
        };
        assert!(!feedback(
            config,
            &mut swift,
            &mut plb,
            before.next_psn,
            SwiftFeedbackKind::Ack,
            1000
        ));
        assert_eq!(swift, before);
        assert_eq!(row(plb), (2, 2, 1, 0));
    }

    #[test]
    fn the_ack_that_ends_the_flow_does_not_run_the_rule() {
        let swift = SwiftGenerator {
            next_psn: 10_000,
            ..sender()
        };
        let result = after(swift, SwiftFeedbackKind::Ack, 10_000);
        assert_eq!(result, (10_000, 131_072, (0, 0, 1, 0), false));
    }

    /// The timeout leaves the label, and the packet that is sent again takes the present one.
    #[test]
    fn a_packet_that_is_sent_again_takes_the_present_label() {
        let mut swift = sender();
        on_timeout(&mut swift, 101_000).unwrap();
        assert_eq!(swift.next_psn, 0);
        let (sent, _) = emit(&mut swift, &mut 4000, &mut 4, 101_000).unwrap();
        assert_eq!((sent.psn, sent.retransmission), (0, true));
        assert_eq!(label_of(42, pair().data_key, 1), 884_988);
    }

    #[test]
    fn the_target_is_that_of_the_window_before_the_ack() {
        let swift = SwiftGenerator {
            flow_scale_ns: 1000,
            min_cwnd_q16: 65_536,
            max_cwnd_packets: 4,
            ..sender()
        };
        let target = |fcwnd_q16| {
            let swift = SwiftGenerator { fcwnd_q16, ..swift };
            fabric_delay_target(&swift, &scale_table(&swift))
        };
        assert_eq!((target(65_536), target(262_144)), (2000, 1000));

        // The ACK doubles the window. With the target of the new window its delay of 1990 ns would
        // be congested, with that of the old one it is not.
        let mut swift = SwiftGenerator {
            fcwnd_q16: 65_536,
            ncwnd_q16: 65_536,
            ..swift
        };
        let table = scale_table(&swift);
        let old = fabric_delay_target(&swift, &table);
        let header = SwiftAckHeader {
            acknowledgment: 1000,
            t1_ns: 1000,
            meta: pack_ack_meta(0, 0, true),
        };
        on_feedback(
            &mut swift,
            4000,
            &table,
            SwiftFeedbackKind::Ack,
            header,
            2990,
        )
        .unwrap();
        assert_eq!((swift.smoothed_delay_ns, old), (1990, 2000));
        assert!(fabric_delay_target(&swift, &table) < 1900);
    }
}

/* 7. Labels and paths */

/// A fabric with one host at each leaf, and the two nodes of each link. Switches are numbered from
/// 0 and hosts from 1000.
struct Fabric {
    table: SprayFabric,
    ends: Vec<(u64, u64)>,
}

const HOST: u64 = 1000;

impl Fabric {
    fn new(kind: SprayFabricKind, param_a: u32, param_b: u32) -> Self {
        let mut ends = Vec::new();
        let mut link = |from, to| {
            ends.push((from, to));
            LinkId(ends.len() as u64 - 1)
        };
        let (a, b) = (u64::from(param_a), u64::from(param_b));
        let mut table = SprayFabric {
            kind,
            param_a,
            param_b,
            host_switch: (0..param_a).collect(),
            host_uplink: (0..a).map(|leaf| link(HOST + leaf, leaf)).collect(),
            host_downlink: (0..a).map(|leaf| link(leaf, HOST + leaf)).collect(),
            link_a: Vec::new(),
            link_b: Vec::new(),
            link_c: Vec::new(),
            link_d: Vec::new(),
        };
        let all = |n: u64, m: u64| (0..n).flat_map(move |i| (0..m).map(move |j| (i, j)));
        match kind {
            SprayFabricKind::FatTree => {
                let agg = |pod: u64, group: u64| a + pod * b + group;
                let core = |group: u64, index: u64| 2 * a + group * b + index;
                for (leaf, group) in all(a, b) {
                    table.link_a.push(link(leaf, agg(leaf / b, group)));
                }
                for ((pod, group), index) in all(2 * b, b).flat_map(|x| (0..b).map(move |y| (x, y)))
                {
                    table.link_b.push(link(agg(pod, group), pod * b + index));
                    table.link_c.push(link(agg(pod, group), core(group, index)));
                }
                for ((group, index), pod) in all(b, b).flat_map(|x| (0..2 * b).map(move |y| (x, y)))
                {
                    table.link_d.push(link(core(group, index), agg(pod, group)));
                }
            }
            SprayFabricKind::Rail => {
                for (leaf, spine) in all(a, b) {
                    table.link_a.push(link(leaf, a + spine));
                }
                for (spine, leaf) in all(b, a) {
                    table.link_b.push(link(a + spine, leaf));
                }
            }
        }
        assert!(fabric_shape_valid(&table));
        Self { table, ends }
    }

    /// The links of a packet and its nodes, from host to host.
    fn walk(&self, pair: PlbPair, feedback: bool, label: u32) -> (Vec<LinkId>, Vec<u64>) {
        let path = path_of_label(&self.table, pair, feedback, label).unwrap();
        let links = path.links[..usize::from(path.len)].to_vec();
        let mut nodes = vec![self.ends[links[0].0 as usize].0];
        for link in &links {
            let (from, to) = self.ends[link.0 as usize];
            assert_eq!(nodes.last(), Some(&from), "a gap in the path");
            nodes.push(to);
        }
        (links, nodes)
    }
}

/// Fat tree with `k = 4`: edge switches 0 to 7, aggregation 8 to 15, core 16 to 19.
fn tree() -> Fabric {
    Fabric::new(SprayFabricKind::FatTree, 8, 2)
}

/// 8 access switches (0 to 7) and 4 spine switches (8 to 11).
fn rail() -> Fabric {
    Fabric::new(SprayFabricKind::Rail, 8, 4)
}

/// Seed 42, flow seed 7, host 0 to host 5.
fn pair() -> PlbPair {
    pair_of(42, 7, 0, 5)
}

fn pair_of(seed: u64, semantic_seed: u64, src: u32, dst: u32) -> PlbPair {
    let (src_host, dst_host) = (u64::from(src), u64::from(dst));
    PlbPair {
        seed,
        data_key: flow_key(seed, semantic_seed, DIR_FORWARD, src_host, dst_host),
        feedback_key: feedback_key(seed, semantic_seed, src_host, dst_host),
        src_slot: src,
        dst_slot: dst,
    }
}

const LABELS: [u32; 4] = [643_263, 884_988, 783_371, 356_510];

#[test]
fn the_first_labels_of_a_flow() {
    let labels = [0, 1, 2, 3].map(|moves| label_of(42, pair().data_key, moves));
    assert_eq!(labels, LABELS);
}

#[test]
fn the_paths_of_data_and_feedback_on_the_fat_tree() {
    let tree = tree();
    // Rank 2 g + c: aggregation switch g of the pod, core switch 16 + 2 g + c.
    let nodes = |feedback| LABELS.map(|label| tree.walk(pair(), feedback, label).1);
    let data = |g: u64, c: u64| vec![HOST, 0, 8 + g, 16 + 2 * g + c, 12 + g, 5, HOST + 5];
    assert_eq!(
        nodes(false),
        [data(0, 0), data(1, 0), data(1, 0), data(1, 1)]
    );
    let back = |g: u64, c: u64| vec![HOST + 5, 5, 12 + g, 16 + 2 * g + c, 8 + g, 0, HOST];
    assert_eq!(
        nodes(true),
        [back(0, 1), back(1, 1), back(0, 0), back(0, 1)]
    );
}

#[test]
fn the_paths_of_data_and_feedback_on_the_rail_fabric() {
    let rail = rail();
    let spines = |feedback| LABELS.map(|label| rail.walk(pair(), feedback, label).1[2] - 8);
    assert_eq!(spines(false), [2, 3, 1, 3]);
    assert_eq!(spines(true), [0, 3, 0, 2]);
    assert_eq!(
        rail.walk(pair(), false, 884_988).1,
        [HOST, 0, 11, 5, HOST + 5]
    );
}

/* 8. Admission */

#[test]
fn which_flows_can_have_plb() {
    let rail = rail().table;
    let default = PlbConfig::DEFAULT;
    assert_eq!(accept(default, true, Some(&rail), 0, 5), Ok(()));
    let refused =
        |config, transport, fabric, dst| accept(config, transport, fabric, 0, dst).unwrap_err();
    assert_eq!(
        refused(default, false, Some(&rail), 5),
        PlbRefusal::Transport
    );
    assert_eq!(refused(default, true, None, 5), PlbRefusal::Fabric);
    assert_eq!(refused(default, true, Some(&rail), 8), PlbRefusal::Fabric);
    let mut non_leaf = rail.clone();
    non_leaf.host_switch[5] = non_leaf.param_a;
    assert_eq!(
        refused(default, true, Some(&non_leaf), 5),
        PlbRefusal::Fabric
    );
    for config in [
        PlbConfig {
            congestion_threshold_q16: 65_537,
            ..default
        },
        PlbConfig {
            congestion_threshold_q16: 0,
            ..default
        },
        PlbConfig {
            attempt_threshold: 0,
            ..default
        },
        PlbConfig {
            target_multiplier_q16: 0,
            ..default
        },
    ] {
        assert_eq!(
            refused(config, true, Some(&rail), 5),
            PlbRefusal::InvalidConfig
        );
    }
}

/* Random events against a plain reference */

/// A small generator, so that a failure can be repeated.
struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn of<T: Copy>(&mut self, values: &[T]) -> T {
        values[self.below(values.len() as u64) as usize]
    }
}

/// Page 97 of Falcon 1.2.0, without its counters: it keeps the packets of the round and the
/// rounds. It divides where the code multiplies.
#[derive(Default)]
struct Reference {
    /// One entry for each packet of the round: did it see congestion?
    round: Vec<bool>,
    /// One entry for each round since the last move: was it congested?
    rounds: Vec<bool>,
    moves: u64,
}

impl Reference {
    fn ack(&mut self, config: PlbConfig, event: AckEvent) -> bool {
        // The delay is an integer, so it is above the bound iff it is above its whole part.
        let bound =
            u128::from(event.delay_target_ns) * u128::from(config.target_multiplier_q16) / 65_536;
        let long = u128::from(event.smoothed_delay_ns) > bound;
        for _ in 0..event.packets_acked {
            self.round.push(long);
        }
        let packets = self.round.len() as u64;
        if packets < event.old_window_q16.div_ceil(65_536) {
            return false;
        }
        let share = (packets * u64::from(config.congestion_threshold_q16)).div_ceil(65_536);
        let congested = self.round.iter().filter(|&&long| long).count() as u64;
        self.rounds.push(congested >= share);
        self.round.clear();
        let limit = config.attempt_threshold as usize;
        let moved = self.rounds.len() >= limit
            && self.rounds[self.rounds.len() - limit..].iter().all(|&c| c);
        if moved {
            self.rounds.clear();
            self.moves += 1;
        }
        moved
    }

    fn state(&self) -> PlbState {
        let row = self.rounds.iter().rev().take_while(|&&c| c).count();
        PlbState {
            acked: self.round.len() as u32,
            congested: self.round.iter().filter(|&&long| long).count() as u32,
            congested_rounds: row as u32,
            moves: self.moves,
        }
    }
}

/// Delays around the bound, windows around whole packets and thresholds whose ties occur.
#[test]
fn random_events_agree_with_the_reference() {
    let mut draws = Draws(29);
    let (mut moves, mut ties) = (0_u64, 0_u64);
    for _ in 0..2000 {
        let config = PlbConfig {
            target_multiplier_q16: draws.of(&[1, 32_768, 65_536, 66_191, 98_304, u32::MAX]),
            congestion_threshold_q16: draws.of(&[1, 16_384, 32_768, 49_152, 65_536]),
            attempt_threshold: draws.of(&[1, 2, 3, 5]),
        };
        let mut reference = Reference::default();
        let mut now = PlbState::default();
        for _ in 0..60 {
            let target = draws.of(&[1, 1000, 25_000, 25_003, (1 << 56) - 1]);
            let bound = u128::from(target) * u128::from(config.target_multiplier_q16) / 65_536;
            let bound = u64::try_from(bound).unwrap_or(u64::MAX - 2);
            let whole = 1 + draws.below(8);
            let event = AckEvent {
                packets_acked: draws.of(&[0, 1, 1, 1, 2, 3, 7]),
                smoothed_delay_ns: (bound + draws.below(3)).saturating_sub(draws.below(2)),
                delay_target_ns: target,
                old_window_q16: (whole << 16) + draws.below(3) - 1,
            };
            ties += u64::from(event.smoothed_delay_ns == bound);
            let (next, moved) = compute_plb(config, now, event);
            assert_eq!(moved, reference.ack(config, event), "{config:?} {event:?}");
            assert_eq!(next, reference.state(), "{config:?} {event:?}");
            assert!(state_valid(config, next));
            now = next;
        }
        moves += now.moves;
    }
    assert!(moves > 5000 && ties > 20_000, "{moves} moves, {ties} ties");
}

/// The largest values that a field can have: nothing overflows.
#[test]
fn the_largest_values_do_not_overflow() {
    let config = PlbConfig {
        target_multiplier_q16: u32::MAX,
        congestion_threshold_q16: 65_536,
        attempt_threshold: u32::MAX,
    };
    let event = AckEvent {
        packets_acked: u64::MAX,
        smoothed_delay_ns: u64::MAX,
        delay_target_ns: u64::MAX,
        old_window_q16: u64::MAX,
    };
    let most = state((u32::MAX, u32::MAX, u32::MAX - 1, 0));
    let (after, moved) = compute_plb(config, most, event);
    assert_eq!((row(after), moved), ((0, 0, 0, 0), false));
    let event = AckEvent {
        delay_target_ns: 0,
        ..event
    };
    let (after, moved) = compute_plb(config, most, event);
    assert_eq!((row(after), moved), ((0, 0, 0, 1), true));
}

/// Each packet of a flow with PLB reaches its host over links whose channels are declared, in both
/// directions, and the labels use every path.
#[test]
fn every_label_has_a_path_over_declared_links() {
    let mut draws = Draws(92);
    let fabrics = [
        Fabric::new(SprayFabricKind::FatTree, 2, 1),
        tree(),
        Fabric::new(SprayFabricKind::FatTree, 18, 3),
        Fabric::new(SprayFabricKind::Rail, 5, 3),
        rail(),
    ];
    for fabric in &fabrics {
        let hosts = u64::from(fabric.table.param_a);
        for _ in 0..200 {
            let (src, dst) = (draws.below(hosts) as u32, draws.below(hosts) as u32);
            let pair = pair_of(draws.next(), draws.next(), src, dst);
            for feedback in [false, true] {
                let (from, to) = if feedback { (dst, src) } else { (src, dst) };
                let mut hops = Vec::new();
                assert!(collect_pair_forward_hops(
                    &fabric.table,
                    from as usize,
                    to as usize,
                    &mut hops
                ));
                let mut used = std::collections::BTreeSet::new();
                for moves in 0..200 {
                    let label = label_of(pair.seed, pair.data_key, moves);
                    assert!(label < LABEL_COUNT);
                    let (links, nodes) = fabric.walk(pair, feedback, label);
                    assert_eq!(nodes[0], HOST + u64::from(from));
                    assert_eq!(nodes[nodes.len() - 1], HOST + u64::from(to));
                    for (index, &link) in links.iter().enumerate() {
                        let hop = (link, links.get(index + 1).copied());
                        assert!(hops.contains(&hop));
                        used.insert(hop);
                    }
                }
                let declared: std::collections::BTreeSet<_> = hops.into_iter().collect();
                assert_eq!(used, declared, "{src} to {dst}, feedback {feedback}");
            }
        }
    }
}

#[test]
fn a_host_that_does_not_exist_has_no_path() {
    let pair = PlbPair {
        dst_slot: 8,
        ..pair()
    };
    assert_eq!(path_of_label(&rail().table, pair, false, 0), None);
    assert_eq!(path_of_label(&rail().table, pair, true, 0), None);
}

/* The label in the kind word of a device record */

#[test]
fn a_kind_word_keeps_its_other_bits_beside_the_label() {
    let mut draws = Draws(7);
    let field = KIND_HAS_LABEL | (u64::from(u32::MAX) << KIND_LABEL_SHIFT);
    for _ in 0..10_000 {
        let word = draws.next();
        let label = draws.next() as u32;
        let with = with_label(word, label);
        assert_eq!(label_in(with), Some(label));
        assert_eq!(with & !field, word & !field);
        assert_eq!(label_in(word & !KIND_HAS_LABEL), None);
        assert_eq!(with_label(with, label), with);
    }
    // The largest label leaves 12 bits of the field free.
    assert_eq!(with_label(16, LABEL_COUNT - 1), 0x000f_ffff_8010);
}

#[test]
fn the_tags_and_directions_of_the_hashes_are_distinct() {
    let spray = [TAG_FLOW_KEY, TAG_RANDOM, TAG_OFFSET, TAG_STRIDE, TAG_HOP];
    assert!(!spray.contains(&TAG_LABEL));
    assert_eq!(TAG_LABEL.to_be_bytes(), *b"PLB_LABL");
    assert_ne!(DIR_FORWARD, DIR_FEEDBACK);
    assert!(config_valid(PlbConfig::DEFAULT));
}

/* The text of the kernels */

/// Compiles `kernels/plb.inc` as C++ behind the hashes of a kernel file, and compares each answer
/// with that of the Rust.
fn compare_kernel_text(name: &str, prelude: &str, kernels: &str) {
    let tag = "SPRAY_TAG_HOP = ";
    let start = kernels.find(tag).unwrap() + tag.len();
    let tag_hop = kernels[start..].split(';').next().unwrap();
    let start = kernels
        .find(&format!("{prelude} ulong spray_mix("))
        .unwrap();
    let end = kernels.find("uint spray_candidate_count(").unwrap() - prelude.len() - 1;
    let program = format!(
        r#"#include <cstdint>
#include <cstdio>
using uint = uint32_t;
using ulong = uint64_t;
#define __device__
#define __forceinline__ inline
#define SPRAY_TAG_HOP {tag_hop}
#define DAYS_PLB 1
#define PLB_FN {prelude}
{hashes}
{plb}
int main() {{
    unsigned long long v[11];
    char what;
    while (std::scanf(" %c", &what) == 1) {{
        for (auto &x : v)
            if (std::scanf("%llu", &x) != 1) return 1;
        if (what == 'a') {{
            PlbAck n = plb_ack(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10]);
            std::printf("%u %u %u %llu %d\n", n.acked, n.congested, n.congested_rounds,
                (unsigned long long)n.moves, n.moved);
        }} else {{
            uint label = plb_label(v[0], v[1], v[2]);
            std::printf("%u %u\n", label, plb_rank(v[3], v[4], v[5], v[0], v[6], v[7], v[8], label));
        }}
    }}
}}
"#,
        hashes = &kernels[start..end],
        plb = include_str!("../src/kernels/plb.inc"),
    );
    let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("plb_{name}_{}", process::id()));
    let source = base.with_extension("cpp");
    fs::write(&source, program).unwrap();
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_owned());
    let built = Command::new(&compiler)
        .args(["-std=c++17", "-O1", "-Wall", "-Werror", "-o"])
        .args([&base, &source])
        .status()
        .unwrap_or_else(|error| panic!("{compiler}: {error}"));
    assert!(built.success(), "{}", source.display());

    let (input, expected) = kernel_cases();
    let given = base.with_extension("in");
    fs::write(&given, input).unwrap();
    let output = Command::new(&base)
        .stdin(fs::File::open(&given).unwrap())
        .output()
        .unwrap();
    assert!(output.status.success());
    let output = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.lines().count(), expected.len());
    for (index, (line, expected)) in output.lines().zip(&expected).enumerate() {
        assert_eq!(line, expected, "{name}, case {index}");
    }
    for file in [&base, &source, &given] {
        fs::remove_file(file).unwrap();
    }
}

/// Lines for the program, and what the Rust answers.
fn kernel_cases() -> (String, Vec<String>) {
    let mut draws = Draws(4);
    let (mut input, mut expected) = (String::new(), Vec::new());
    // (2^24 - 1)(2^24 + 1) = 2^48 - 1. The low limb then carries
    // the bound past u64::MAX. Even the longest delay is clean.
    let target = ((1_u64 << 24) - 1) << 32 | u64::from(u32::MAX);
    input += &format!(
        "a {} 32768 1 0 0 0 0 1 {} {target} 65536\n",
        (1 << 24) + 1,
        u64::MAX
    );
    expected.push("0 0 0 0 0".to_string());
    input += &format!(
        "a 65536 32768 {} 0 0 {} 7 1 2 1 65536\n",
        u32::MAX,
        u32::MAX - 1
    );
    expected.push("0 0 0 8 1".to_string());
    for _ in 0..50_000 {
        let config = PlbConfig {
            target_multiplier_q16: draws.of(&[1, 32_768, 66_191, 98_304, u32::MAX]),
            congestion_threshold_q16: draws.of(&[1, 16_384, 32_768, 65_536]),
            attempt_threshold: draws.of(&[1, 2, 5, u32::MAX]),
        };
        let acked = draws.of(&[0, 1, 2, 7, 65_535]);
        let before = PlbState {
            acked,
            congested: draws.below(u64::from(acked) + 1) as u32,
            congested_rounds: draws.below(u64::from(config.attempt_threshold)) as u32,
            moves: draws.below(1 << 40),
        };
        // The bound can lie beyond 64 bits.
        let target = draws.next() >> draws.below(64);
        let bound = u128::from(target) * u128::from(config.target_multiplier_q16) / 65_536;
        let bound = u64::try_from(bound)
            .unwrap_or(u64::MAX - 2)
            .min(u64::MAX - 2);
        let event = AckEvent {
            packets_acked: draws.of(&[0, 1, 2, 65_536]),
            smoothed_delay_ns: (bound + draws.below(3)).saturating_sub(draws.below(2)),
            delay_target_ns: target,
            old_window_q16: ((1 + draws.below(10)) << draws.of(&[0, 16, 28])) - draws.below(2),
        };
        input += &format!(
            "a {} {} {} {} {} {} {} {} {} {} {}\n",
            config.target_multiplier_q16,
            config.congestion_threshold_q16,
            config.attempt_threshold,
            before.acked,
            before.congested,
            before.congested_rounds,
            before.moves,
            event.packets_acked,
            event.smoothed_delay_ns,
            event.delay_target_ns,
            event.old_window_q16,
        );
        let (next, moved) = compute_plb(config, before, event);
        expected.push(format!(
            "{} {} {} {} {}",
            next.acked,
            next.congested,
            next.congested_rounds,
            next.moves,
            u8::from(moved)
        ));
    }
    for _ in 0..50_000 {
        let (kind, a, b) = draws.of(&[
            (SprayFabricKind::FatTree, 8, 2),
            (SprayFabricKind::FatTree, 18, 3),
            (SprayFabricKind::Rail, 8, 4),
            (SprayFabricKind::Rail, 5, 3),
        ]);
        let (seed, data_key, key, moves) =
            (draws.next(), draws.next(), draws.next(), draws.next() >> 40);
        let (from, to) = (draws.below(a) as u32, draws.below(a) as u32);
        input += &format!(
            "l {seed} {data_key} {moves} {} {a} {b} {key} {from} {to} 0 0\n",
            kind as u8
        );
        let label = label_of(seed, data_key, moves);
        let rank = ecmp_rank(kind, a as u32, b, seed, key, from, to, label).unwrap();
        expected.push(format!("{label} {rank}"));
    }
    (input, expected)
}

#[test]
fn the_text_of_the_metal_kernels_agrees() {
    compare_kernel_text(
        "metal",
        "inline",
        include_str!("../src/metal_kernels.metal"),
    );
}

#[test]
fn the_text_of_the_cuda_kernels_agrees() {
    let kernels = include_str!("../src/cuda_kernels.cu");
    compare_kernel_text("cuda", "__device__ __forceinline__", kernels);
}
