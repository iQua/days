//! Scenarios for Proof/Sack/Examples.lean. Each cut is just after the
//! preloaded events, before any reply can return and change the sender.
use super::*;
use TcpCongestionControl as Control;
use days_executor::sack::{self, Mode, Range, SackAck, SackBlocks, SackSender};

const NOW: u64 = 1000;
const SECOND: u64 = 1_000_000_000;
const MSS: u64 = 1000;
type Sent = (u64, u64, bool);

fn source(i: &SimulationImage) -> usize {
    i.nodes[i.flows[0].source.0 as usize].state_slot as usize
}
fn sink(i: &SimulationImage) -> usize {
    i.nodes[i.flows[0].target.0 as usize].state_slot as usize
}

fn event(
    i: &mut SimulationImage,
    kind: EventKind,
    time_ns: u64,
    origin_node: NodeId,
    target: NodeId,
    payload: PayloadId,
) {
    let n = i.nodes[origin_node.0 as usize];
    let cursor = match n.kind {
        NodeKind::Host => &mut i.host_states[n.state_slot as usize].next_origin_seq,
        NodeKind::Switch => &mut i.switch_states[n.state_slot as usize].next_origin_seq,
    };
    let key = EventKey {
        time_ns,
        phase: event_phase(kind),
        origin_node,
        origin_seq: *cursor,
    };
    *cursor += 1;
    i.initial_events.push(Event {
        key,
        kind,
        target,
        payload,
    });
    i.initial_events.sort_by_key(|e| e.key);
}

fn wire(
    i: &mut SimulationImage,
    kind: PacketKind,
    size_bytes: u64,
    mark: bool,
    now: u64,
) -> PayloadId {
    let f = &i.flows[0];
    let (src, dst, path) = if matches!(kind, PacketKind::TcpData(_)) {
        (f.source, f.target, &f.route)
    } else {
        (f.target, f.source, &f.reverse_route)
    };
    let hop = i.links[path.last().unwrap().0 as usize].source;
    let seq = &mut i.host_states[i.nodes[src.0 as usize].state_slot as usize].next_payload_seq;
    let id = PayloadId::from_node_sequence(src, i.nodes.len() as u64, *seq).unwrap();
    *seq += 1;
    i.initial_packets.push(PacketDescriptor {
        id,
        flow: f.id,
        size_bytes,
        ecn_marked: mark,
        kind,
    });
    event(i, EventKind::RemoteArrival, now, hop, dst, id);
    id
}

#[derive(Clone)]
struct Sender {
    tcp: TcpGenerator,
    board: SackSender,
    deadline: u64,
}

fn reno(window: u64) -> Control {
    let mut c = Control::reno(MSS);
    if let Control::Reno(r) = &mut c {
        r.cwnd_bytes = window;
        r.phase = TcpPhase::SlowStart;
    }
    c
}

fn flow(una: u64, nxt: u64, control: Control) -> Sender {
    let mut tcp = TcpGenerator::new(100000, MSS, 40, control);
    tcp.srtt_ns = 1000;
    tcp.highest_ack = una;
    tcp.next_sequence = nxt;
    tcp.bytes_in_flight = nxt - una;
    tcp.duplicate_acks = control.duplicate_acks();
    tcp.recovery_high_sequence = control.recovery_high_sequence();
    Sender {
        tcp,
        board: SackSender::new(),
        deadline: SECOND,
    }
}

fn ack(edge: u64, blocks: &[(u64, u64)]) -> SackAck {
    let mut b = SackBlocks::default();
    for &(start, end) in blocks {
        b.ranges[b.count] = Range { start, end };
        b.count += 1;
    }
    SackAck {
        edge,
        blocks: b,
        echoed_sent_time_ns: 0,
        ece: false,
    }
}
fn marked(edge: u64) -> SackAck {
    SackAck {
        ece: true,
        ..ack(edge, &[])
    }
}

impl Sender {
    fn image(&self) -> SimulationImage {
        let mut i = lower(&single()).unwrap();
        i.initial_packets.clear();
        i.initial_events.clear();
        let mut tcp = self.tcp;
        let f = &mut i.flows[0];
        f.dctcp = matches!(tcp.control, Control::Dctcp(..));
        let node = f.source;
        let src = source(&i);
        let host = &mut i.host_states[src];
        host.tcp_receivers
            .sack_mut()
            .unwrap()
            .senders
            .insert(FlowId(0), self.board.clone());
        let g = &mut host.generators[0];
        let attempt = g.next_emission.payload;
        tcp.last_attempt = attempt;
        tcp.timer_generation = 1;
        tcp.active_timer = Some(TcpTimerState {
            attempt,
            sequence: tcp.highest_ack,
            deadline_ns: self.deadline,
            generation: 1,
            rto_ns: tcp.rto_ns,
        });
        g.next_emission.status = GeneratorStatus::Blocked;
        g.packets_emitted = tcp.next_sequence.div_ceil(tcp.mss_bytes);
        host.next_payload_seq = g.packets_emitted;
        g.bytes_emitted = tcp.next_sequence;
        g.feedback.outstanding_bytes = tcp.bytes_in_flight;
        g.feedback.unacknowledged_bytes = tcp.bytes_in_flight;
        g.kind = FlowGeneratorKind::Tcp(tcp);
        event(
            &mut i,
            EventKind::RetransmissionTimeout,
            self.deadline,
            node,
            node,
            attempt,
        );
        i
    }

    fn view(&self) -> (u64, u64, Mode, u64, u64) {
        let t = &self.tcp;
        (
            t.highest_ack,
            t.next_sequence,
            sack::mode(t),
            t.control.duplicate_acks(),
            t.control.cwnd_bytes(MSS),
        )
    }

    fn run(&mut self, acks: &[SackAck]) -> Vec<Sent> {
        let mut i = self.image();
        let now = if acks.is_empty() { self.deadline } else { NOW };
        for a in acks {
            let count = a.blocks.count;
            let kind = if count == 0 {
                PacketKind::TcpAck(TcpAckHeader {
                    acknowledgment: a.edge,
                    echoed_sent_time_ns: a.echoed_sent_time_ns,
                    acknowledged_bytes: MSS,
                })
            } else {
                PacketKind::TcpSackAck(TcpSackAckHeader {
                    acknowledgment: a.edge,
                    echoed_sent_time_ns: a.echoed_sent_time_ns,
                    block_count: count as u8,
                })
            };
            let id = wire(
                &mut i,
                kind,
                40 + sack::option_bytes(count as u64),
                a.ece,
                now,
            );
            if count != 0 {
                let s = source(&i);
                i.host_states[s]
                    .tcp_receivers
                    .sack_mut()
                    .unwrap()
                    .live
                    .insert(
                        id,
                        SackReply {
                            acknowledged_bytes: MSS,
                            ranges: a.blocks.ranges,
                        },
                    );
            }
        }
        // A second dispatch in the same fixture represents a new loss cut.
        // Omit wire packets from the previous cut. The sender keeps its board.
        let result = check(&i, Some(now + 1));
        let host = &result.host_states[source(&i)];
        let g = &host.generators[0];
        let FlowGeneratorKind::Tcp(t) = g.kind else {
            unreachable!()
        };
        assert_eq!(g.feedback.arrivals, acks.len() as u64);
        let attempts: Vec<_> = result
            .observed_packets
            .iter()
            .filter_map(|p| match p.kind {
                PacketKind::TcpData(h) => Some((h.sequence, p.size_bytes, h.retransmission)),
                _ => None,
            })
            .collect();
        assert_eq!(
            g.packets_emitted,
            self.tcp.next_sequence.div_ceil(MSS) + attempts.iter().filter(|p| !p.2).count() as u64
        );
        assert_eq!(g.bytes_emitted, t.next_sequence);
        self.deadline = t.active_timer.map_or(0, |t| t.deadline_ns);
        self.tcp = t;
        self.board = host.tcp_receivers.sack().unwrap().senders[&FlowId(0)].clone();
        assert_eq!(
            result
                .pending_events
                .iter()
                .filter(|e| e.kind == EventKind::RetransmissionTimeout)
                .count(),
            usize::from(t.active_timer.is_some())
        );
        validate(&checkpoint(&i, &result), Backend::Scalar).unwrap();
        attempts
    }
}

fn two_losses() -> Vec<SackAck> {
    let mut a: Vec<_> = (2..=4).map(|n| ack(0, &[(1000, n * MSS)])).collect();
    a.extend((6..=12).map(|n| ack(0, &[(5000, n * MSS), (1000, 4000)])));
    a.extend([ack(4000, &[(5000, 12000)]), ack(12000, &[])]);
    a
}

#[test]
fn two_losses_segments_and_views() {
    let a = two_losses();
    for (n, expected) in [
        (2, (0, 12000, Mode::Ordinary, 2, 10000)),
        (3, (0, 12000, Mode::Recovery, 3, 5000)),
        (11, (4000, 16000, Mode::Recovery, 0, 5000)),
        (12, (12000, 17000, Mode::Ordinary, 0, 5000)),
    ] {
        let mut s = flow(0, 10000, reno(10000));
        let sent = s.run(&a[..n]);
        assert_eq!(s.view(), expected);
        if n == 12 {
            assert_eq!(
                sent,
                [
                    (10000, 1000, false),
                    (11000, 1000, false),
                    (0, 1000, true),
                    (4000, 1000, true),
                    (12000, 1000, false),
                    (13000, 1000, false),
                    (14000, 1000, false),
                    (15000, 1000, false),
                    (16000, 1000, false)
                ]
            );
        }
    }
}

type Span = (u64, u64);
type Reply = (u64, Vec<Span>, u64);
fn replies(at: u64, held: &[Span], data: &[Span]) -> Vec<Reply> {
    let mut i = flow(0, 10000, reno(10000)).image();
    let dst = sink(&i);
    let table = i.host_states[dst].tcp_receivers.sack_mut().unwrap();
    let frontier = &mut table.rows[0].next_expected_sequence;
    *frontier = at;
    for &(a, b) in held.iter().rev() {
        table
            .receivers
            .get_mut(&FlowId(0))
            .unwrap()
            .receive(frontier, a, b);
    }
    for &(a, b) in data {
        wire(
            &mut i,
            PacketKind::TcpData(TcpDataHeader {
                sequence: a,
                sent_time_ns: 0,
                retransmission: false,
            }),
            b - a,
            false,
            NOW,
        );
    }
    let r = check(&i, Some(NOW + 1));
    validate(&checkpoint(&i, &r), Backend::Scalar).unwrap();
    let live = |id| {
        r.host_states
            .iter()
            .filter_map(|h| h.tcp_receivers.sack()?.live.get(&id))
            .chain(
                r.switch_states
                    .iter()
                    .filter_map(|s| match &s.queues[0].pfc {
                        Some(SwitchLinkControl::Sack(t)) => t.live.get(&id),
                        _ => None,
                    }),
            )
            .copied()
            .collect::<Vec<_>>()
    };
    let options: Vec<_> = r
        .observed_packets
        .iter()
        .filter_map(|p| match p.kind {
            PacketKind::TcpAck(h) => Some((h.acknowledgment, vec![], p.size_bytes)),
            PacketKind::TcpSackAck(h) => {
                let all = live(p.id);
                assert_eq!(all.len(), 1);
                Some((
                    h.acknowledgment,
                    all[0].ranges[..usize::from(h.block_count)]
                        .iter()
                        .map(|r| (r.start, r.end))
                        .collect(),
                    p.size_bytes,
                ))
            }
            _ => None,
        })
        .collect();
    assert_eq!(options.len(), data.len());
    options
}

#[test]
fn rfc_2018_cases() {
    assert_eq!(
        replies(
            5000,
            &[],
            &[(5000, 5500), (5500, 6000), (6000, 6500), (6500, 7000)]
        ),
        [5500, 6000, 6500, 7000].map(|n| (n, vec![], 40))
    );
    let ends = [6000, 6500, 7000, 7500, 8000, 8500, 9000];
    assert_eq!(
        replies(5000, &[], &ends.map(|n| (n - 500, n))),
        ends.map(|n| (5000, vec![(5500, n)], 52))
    );
    assert_eq!(
        replies(
            5000,
            &[],
            &[
                (5000, 5500),
                (6000, 6500),
                (7000, 7500),
                (8000, 8500),
                (6500, 7000),
                (5500, 6000)
            ]
        ),
        [
            (5500, vec![], 40),
            (5500, vec![(6000, 6500)], 52),
            (5500, vec![(7000, 7500), (6000, 6500)], 60),
            (5500, vec![(8000, 8500), (7000, 7500), (6000, 6500)], 68),
            (5500, vec![(6000, 7500), (8000, 8500)], 60),
            (7500, vec![(8000, 8500)], 52)
        ]
    );
}
#[test]
fn five_blocks_and_duplicate_segments() {
    let r = replies(
        0,
        &[],
        &[
            (9000, 9500),
            (7000, 7500),
            (5000, 5500),
            (3000, 3500),
            (1000, 1500),
            (0, 1000),
        ],
    );
    assert_eq!(
        r.iter().map(|x| x.2).collect::<Vec<_>>(),
        [52, 60, 68, 76, 76, 76]
    );
    assert_eq!(
        r[4],
        (
            0,
            vec![(1000, 1500), (3000, 3500), (5000, 5500), (7000, 7500)],
            76
        )
    );
    assert_eq!(
        r[5],
        (
            1500,
            vec![(3000, 3500), (5000, 5500), (7000, 7500), (9000, 9500)],
            76
        )
    );
    assert_eq!(
        replies(
            1000,
            &[(5000, 6000), (2000, 4000)],
            &[(3000, 4000), (0, 1000)]
        ),
        vec![(1000, vec![(2000, 4000), (5000, 6000)], 60); 2]
    );
}

fn recovering(nxt: u64, recover: u64, cwnd: u64, sacked: &[Span]) -> Sender {
    let mut c = reno(cwnd);
    if let Control::Reno(r) = &mut c {
        r.phase = TcpPhase::FastRecovery;
        r.recovery_high_sequence = recover;
        r.duplicate_acks = 3;
        r.ssthresh_bytes = cwnd;
    }
    let mut s = flow(0, nxt, c);
    for &(start, end) in sacked {
        s.board
            .ranges
            .insert(s.board.ranges.len(), Range { start, end });
    }
    s.board.again = 1000;
    s.board.high_rxt = 1000;
    s.board.rescue = 1000;
    s
}

#[test]
fn loss_by_octets_or_sequences_and_pipe() {
    for (n, lost) in [(3000, false), (3001, true)] {
        let mut s = flow(0, 10000, reno(10000));
        s.run(&[ack(0, &[(1000, n)])]);
        assert_eq!(sack::mode(&s.tcp) == Mode::Recovery, lost);
    }
    let blocks = [(1000, 1001), (2000, 2001), (3000, 3001)];
    for (una, lost) in [(0, true), (1500, false)] {
        let mut s = flow(una, 10000, reno(10000));
        s.run(&[ack(0, &blocks)]);
        assert_eq!(sack::mode(&s.tcp) == Mode::Recovery, lost);
    }
    for (cwnd, sends) in [(5999, false), (6000, true)] {
        let mut s = recovering(8000, 8000, cwnd, &[(1000, 4000), (5000, 6000)]);
        s.board.high_rxt = 5000;
        s.board.again = 2000;
        assert_eq!(!s.run(&[ack(0, &[])]).is_empty(), sends);
    }
}

#[test]
fn steps_one_and_two_copies_limited_transmit() {
    let mut s = flow(0, 5000, reno(8000));
    s.tcp.total_bytes = 5000;
    assert_eq!(
        s.run(&[1100, 1200, 1300].map(|end| ack(0, &[(1000, end)]))),
        [(0, 1000, true)]
    );
    assert_eq!(s.view(), (0, 5000, Mode::Recovery, 3, 2500));
    let mut s = flow(0, 10000, reno(10000));
    assert_eq!(s.run(&[ack(0, &[(1000, 4000)])]), [(0, 1000, true)]);
    assert_eq!(s.view(), (0, 10000, Mode::Recovery, 1, 5000));
    let mut s = flow(0, 10000, reno(10000));
    let copy = ack(1000, &[(2000, 3000)]);
    assert_eq!(
        s.run(&[copy]),
        [
            (10000, 1000, false),
            (11000, 1000, false),
            (12000, 1000, false)
        ]
    );
    assert_eq!(s.board.limited, 1000);
    assert_eq!(
        s.run(&[copy, ack(0, &[(4000, 5000), (2000, 3000)])]),
        [(13000, 1000, false)]
    );
    assert_eq!(s.view(), (1000, 14000, Mode::Ordinary, 2, 11000));
}

#[test]
fn next_seg_three_four_and_rescue_boundary() {
    let mut s = flow(0, 6000, reno(6000));
    s.tcp.total_bytes = 6000;
    let mut third = s.clone();
    assert_eq!(
        third.run(&[
            ack(0, &[(1000, 4000)]),
            ack(0, &[(5000, 6000), (1000, 4000)])
        ]),
        [(0, 1000, true), (4000, 1000, true)]
    );
    assert_eq!(third.board.again, 2000);
    assert_eq!(
        s.run(&[ack(0, &[(1000, 5000)]), ack(5000, &[])]),
        [(0, 1000, true), (5000, 1000, true)]
    );
    assert_eq!((s.board.high_rxt, s.board.rescue), (1000, 6000));
    let mut s = recovering(7500, 7500, 5000, &[(1000, 5000)]);
    s.tcp.total_bytes = 7500;
    assert!(s.run(&[ack(1000, &[])]).is_empty());
    let mut s = recovering(7500, 7500, 5000, &[(2000, 5000)]);
    s.tcp.total_bytes = 7500;
    assert_eq!(
        s.run(&[ack(1001, &[(2000, 5000)])]),
        [(1001, 999, true), (6500, 1000, true)]
    );
}

#[test]
fn step_c_and_recovery_exit() {
    for (w, sends) in [(6999, false), (7000, true)] {
        let mut s = recovering(10000, 10000, w, &[(1000, 5000)]);
        assert_eq!(!s.run(&[ack(0, &[])]).is_empty(), sends);
    }
    let mut s = recovering(7000, 5000, 5000, &[(1000, 4000)]);
    assert_eq!(
        s.run(&[ack(5000, &[(6000, 7000)])]),
        [
            (7000, 1000, false),
            (8000, 1000, false),
            (9000, 1000, false)
        ]
    );
    assert_eq!(s.view(), (5000, 10000, Mode::Ordinary, 0, 5000));
    assert_eq!(
        s.run(&[ack(5000, &[(6000, 8000)])]),
        [(10000, 1000, false), (11000, 1000, false)]
    );
    assert_eq!(s.view(), (5000, 12000, Mode::Ordinary, 1, 5000));
}

#[test]
fn timeout_in_a_recovery_refill_and_repeated_loss() {
    let mut s = flow(0, 10000, reno(10000));
    s.run(&two_losses()[..7]);
    assert_eq!(s.deadline, NOW + SECOND);
    assert_eq!(s.run(&[]), [(0, 1000, true)]);
    assert_eq!(s.view(), (0, 12000, Mode::AfterTimeout, 0, 1000));
    assert_eq!(s.tcp.control.recovery_high_sequence(), 12000);
    assert_eq!((s.tcp.rto_ns, s.deadline), (2 * SECOND, NOW + 3 * SECOND));
    assert_eq!(s.tcp.control.ssthresh_bytes(), 2500);
    let mut repeated = s.clone();
    assert_eq!(repeated.run(&[]), [(0, 1000, true)]);
    assert_eq!(repeated.tcp.control.ssthresh_bytes(), 2500);
    assert_eq!(
        s.run(&[ack(4000, &[(5000, 12000)]), ack(4000, &[(5000, 13000)])]),
        [
            (4000, 1000, true),
            (12000, 1000, false),
            (13000, 1000, false)
        ]
    );
    assert_eq!(s.view(), (4000, 14000, Mode::AfterTimeout, 2, 2000));
    let mut lost = s.clone();
    assert_eq!(lost.run(&[]), [(4000, 1000, true)]);
    assert_eq!(lost.tcp.control.ssthresh_bytes(), 2000);
    assert_eq!(
        s.run(&[ack(13000, &[])]),
        [(14000, 1000, false), (15000, 500, false)]
    );
    assert_eq!(s.view(), (13000, 15500, Mode::Ordinary, 0, 2500));
}

#[test]
fn stuck_and_timeout_thresholds() {
    let mut s = flow(0, 10000, reno(10000));
    s.run(&[4000, 10000, 14000, 18000, 22000, 26000].map(|end| ack(0, &[(1000, end)])));
    assert_eq!(s.view(), (0, 30000, Mode::Recovery, 1, 5000));
    assert_eq!(s.run(&[]), [(0, 1000, true)]);
    assert_eq!(s.tcp.control.ssthresh_bytes(), 2500);
    for (cwnd, nxt, recover, cut) in [(8000, 20000, 20000, 3000), (10000, 10000, 0, 5000)] {
        let mut c = reno(cwnd);
        if let Control::Reno(r) = &mut c {
            r.ssthresh_bytes = 3000;
            r.phase = TcpPhase::CongestionAvoidance;
            r.recovery_high_sequence = recover;
        }
        let mut s = flow(0, nxt, c);
        s.deadline = 777;
        s.run(&[]);
        assert_eq!(s.tcp.control.ssthresh_bytes(), cut);
    }
}

#[test]
fn recovery_at_the_recovery_point_and_reno_floor() {
    let mut c = reno(2000);
    if let Control::Reno(r) = &mut c {
        r.recovery_high_sequence = 12000;
    }
    let mut s = flow(10000, 16000, c);
    let mut below = s.clone();
    assert_eq!(
        s.run(&[ack(12000, &[(13000, 16000)])]),
        [(12000, 1000, true), (16000, 1000, false)]
    );
    assert_eq!(s.view(), (12000, 17000, Mode::Recovery, 1, 2000));
    assert_eq!(
        below.run(&[ack(11000, &[(13000, 16000)])]),
        [
            (11000, 1000, true),
            (16000, 1000, false),
            (17000, 1000, false)
        ]
    );
    assert_eq!(below.view(), (11000, 18000, Mode::AfterTimeout, 1, 3000));
    let mut s = flow(0, 3000, reno(3000));
    s.run(&[ack(0, &[(1000, 3000)])]);
    assert_eq!(s.tcp.control.cwnd_bytes(MSS), 3000);
    let mut s = flow(0, 3000, reno(3000));
    s.tcp.total_bytes = 3000;
    s.run(&[1500, 2000, 3000].map(|e| ack(0, &[(1000, e)])));
    assert_eq!(s.tcp.control.cwnd_bytes(MSS), 2000);
}

#[test]
fn cubic_enters_leaves_and_expires() {
    let mut c = Control::cubic(MSS);
    if let Control::Cubic(r) = &mut c {
        r.cwnd_scaled = 10 * CUBIC_WINDOW_SCALE;
        r.w_max_scaled = 12 * CUBIC_WINDOW_SCALE;
        r.phase = TcpPhase::CongestionAvoidance;
        r.epoch_start_ns = 0;
        r.srtt_ns = 1000;
    }
    let mut s = flow(0, 10000, c);
    assert_eq!(s.run(&[ack(0, &[(1000, 4000)])]), [(0, 1000, true)]);
    assert_eq!(s.view(), (0, 10000, Mode::Recovery, 1, 7000));
    let mut lost = s.clone();
    lost.run(&[]);
    assert_eq!(lost.tcp.control.ssthresh_bytes(), 4900);
    assert_eq!(
        s.run(&[ack(10000, &[])]),
        (10..17)
            .map(|k| (1000 * k, 1000, false))
            .collect::<Vec<_>>()
    );
}

fn cubic_start(total: u64) -> Sender {
    let mut s = flow(0, 0, Control::cubic(MSS));
    s.tcp.total_bytes = total;
    s.tcp.srtt_ns = 0;
    sack::fill(&mut s.tcp, &mut Vec::new());
    s
}

#[test]
fn cubic_two_windows_and_four_segments() {
    let mut s = cubic_start(29000);
    let mut a: Vec<_> = (1..=8).map(|n| ack(n * 1000, &[])).collect();
    a.extend((10..=17).map(|n| ack(8000, &[(9000, 1000 * n)])));
    a.extend([
        ack(8000, &[(18000, 19000), (9000, 17000)]),
        ack(17000, &[(18000, 19000)]),
    ]);
    a.extend((21..=25).map(|n| ack(17000, &[(20000, 1000 * n), (18000, 19000)])));
    a.push(ack(19000, &[(20000, 25000)]));
    s.run(&a);
    assert_eq!(s.view(), (19000, 29000, Mode::Ordinary, 0, 6300));
    assert_eq!(
        s.run(&[ack(19000, &[(20000, 26000)])]),
        [(19000, 1000, true)]
    );
    assert_eq!(s.view(), (19000, 29000, Mode::Recovery, 1, 4410));
    let Control::Cubic(c) = s.tcp.control else {
        unreachable!()
    };
    assert_eq!(
        (c.w_max_scaled, c.w_last_max_scaled),
        (5_355_000_000, 6_300_000_000)
    );

    let mut s = cubic_start(4000);
    s.run(&[
        ack(1000, &[]),
        ack(1000, &[(2000, 3000)]),
        ack(1000, &[(2000, 4000)]),
    ]);
    assert_eq!(s.view(), (1000, 4000, Mode::Ordinary, 2, 2000));
    s.run(&[]);
    assert_eq!(s.tcp.control.ssthresh_bytes(), 2000);
    s.run(&[]);
    let Control::Cubic(c) = s.tcp.control else {
        unreachable!()
    };
    assert_eq!(c.w_last_max_scaled, 2 * CUBIC_WINDOW_SCALE);
}

fn marking(cwnd: u64) -> Control {
    let Control::Reno(mut r) = reno(cwnd) else {
        unreachable!()
    };
    r.phase = TcpPhase::CongestionAvoidance;
    Control::Dctcp(
        r,
        DctcpWindow {
            alpha: DCTCP_SCALE,
            window_end: 0,
            bytes_acked: 0,
            bytes_marked: 0,
        },
    )
}

#[test]
fn marks_then_loss_and_expiry() {
    let mut s = flow(0, 10000, marking(10000));
    s.run(&[
        marked(1000),
        ack(2000, &[]),
        ack(3000, &[]),
        ack(4000, &[]),
        ack(5000, &[]),
        ack(5000, &[(6000, 7000)]),
        ack(5000, &[(6000, 8000)]),
        ack(5000, &[(6000, 9000)]),
    ]);
    assert_eq!(s.view(), (5000, 13000, Mode::Recovery, 3, 5000));
    assert_eq!(s.tcp.control.recovery_high_sequence(), 12000);
    assert_eq!((s.board.high_rxt, s.board.rescue), (6000, 6000));
    assert_eq!(s.run(&[]), [(5000, 1000, true)]);
    let mut s = flow(0, 20000, marking(20000));
    let mut a = vec![marked(1000), ack(11000, &[])];
    a.extend([22000, 32000, 42000, 52000, 62000, 70000].map(|e| ack(11000, &[(12000, e)])));
    s.run(&a);
    assert_eq!(s.view(), (11000, 80000, Mode::Recovery, 1, 11000));
    assert_eq!(s.tcp.control.ssthresh_bytes(), 10000);
    assert_eq!(s.run(&[]), [(11000, 1000, true)]);
    assert_eq!(s.tcp.control.ssthresh_bytes(), 5500);
}

#[test]
fn start_initial_window_and_short_tail() {
    for (size, tail) in [(100000, 1000), (1500, 500)] {
        let i = lower(
            &single()
                .replace("100_000", &size.to_string())
                .replace("delay = 0.0", "delay = 0.000000005"),
        )
        .unwrap();
        let r = check(&i, Some(6));
        assert_eq!(
            r.observed_packets
                .iter()
                .map(|p| p.size_bytes)
                .collect::<Vec<_>>(),
            [1000, tail]
        );
        let FlowGeneratorKind::Tcp(t) = r.host_states[source(&i)].generators[0].kind else {
            unreachable!()
        };
        assert_eq!(t.active_timer.unwrap().deadline_ns, 5 + SECOND);
    }
}

#[test]
fn update_in_any_order_clips_and_coalesces() {
    let mut s = flow(0, 9000, reno(10000));
    s.board.ranges.insert(
        0,
        Range {
            start: 1000,
            end: 3000,
        },
    );
    s.run(&[ack(2000, &[(8000, 9500), (4000, 5000), (5000, 6000)])]);
    let ranges = &s.board.ranges;
    assert_eq!(
        (0..ranges.len()).map(|i| ranges.get(i)).collect::<Vec<_>>(),
        [(2000, 3000), (4000, 6000), (8000, 9000)].map(|(start, end)| Range { start, end })
    );
}

#[test]
fn dctcp_partial_ack_ends_observation() {
    // Move the byte origin forward by 500 so the 500 previously
    // acknowledged octets are within the prefix required by Days.
    let Control::Dctcp(r, _) = marking(10000) else {
        unreachable!()
    };
    let start = DctcpWindow {
        alpha: 32768,
        window_end: 3500,
        bytes_acked: 500,
        bytes_marked: 0,
    };
    let mut s = flow(500, 10500, Control::Dctcp(r, start));
    s.tcp.total_bytes += 500;
    for (a, una, dups, window) in [
        (ack(500, &[(1500, 4500)]), 500, 1, start),
        (
            marked(4500),
            4500,
            0,
            DctcpWindow {
                alpha: 34360,
                window_end: 10500,
                bytes_acked: 0,
                bytes_marked: 0,
            },
        ),
    ] {
        s.run(&[a]);
        let Control::Dctcp(control, observed) = s.tcp.control else {
            unreachable!()
        };
        assert_eq!(observed, window);
        assert_eq!(
            (
                control.cwnd_bytes,
                control.ssthresh_bytes,
                control.recovery_high_sequence
            ),
            (5000, 5000, 10500)
        );
        assert_eq!(
            (s.tcp.highest_ack, control.phase, control.duplicate_acks),
            (una, TcpPhase::FastRecovery, dups)
        );
    }
}

#[test]
fn marks_then_loss_at_the_boundary() {
    for (marked, window) in [(5000, 5000), (5001, 10000)] {
        let mut c = marking(10000);
        // Days requires an observation end at or beyond UNA even though
        // this duplicate ACK does not advance the observation.
        if let Control::Dctcp(_, w) = &mut c {
            w.window_end = 5000;
        }
        let mut s = flow(5000, 15000, c);
        s.board.marked = marked;
        s.run(&[ack(5000, &[(6000, 9000)])]);
        assert_eq!(s.tcp.control.cwnd_bytes(MSS), window);
    }
}

#[test]
fn keep_restart_stop_and_stale_expiry() {
    let initial = flow(0, 10000, reno(10000));
    for (a, deadline) in [
        (ack(0, &[(1000, 2000)]), SECOND),
        (ack(0, &[(1000, 4000)]), NOW + SECOND),
        (ack(1000, &[]), NOW + SECOND),
    ] {
        let mut s = initial.clone();
        s.run(&[a]);
        assert_eq!(s.deadline, deadline);
    }
    let mut s = flow(9000, 10000, reno(10000));
    s.tcp.total_bytes = 10000;
    s.run(&[ack(10000, &[])]);
    assert!(s.tcp.active_timer.is_none());
    let mut s = initial;
    s.run(&two_losses()[..7]);
    let mut i = s.image();
    let node = i.flows[0].source;
    let attempt = i.initial_events[0].payload;
    event(
        &mut i,
        EventKind::RetransmissionTimeout,
        777,
        node,
        node,
        attempt,
    );
    let r = check(&i, Some(778));
    assert_eq!(r.host_states, i.host_states);
    assert!(r.observed_packets.is_empty());
    assert_eq!(r.pending_events, i.initial_events[1..]);
}

#[test]
fn restart_even_with_the_same_attempt_and_deadline() {
    for at in [NOW, NOW + SECOND] {
        let mut s = flow(0, 10000, reno(10000));
        s.deadline = at;
        s.tcp.total_bytes = 10000;
        assert!(s.run(&[ack(1000, &[])]).is_empty());
        let t = s.tcp.active_timer.unwrap();
        assert_eq!(
            (s.deadline, t.generation, t.sequence),
            (NOW + SECOND, 2, 1000)
        );
    }
}

#[test]
fn reject_invalid_sender_and_receiver_at_import() {
    let original = recovering(8000, 8000, 5000, &[(1000, 4000)]);
    check(&original.image(), Some(1));
    for (high_rxt, again, limited) in [(5000, 1000, 0), (8001, 5001, 0), (1000, 1000, 8001)] {
        let mut s = original.clone();
        s.board.high_rxt = high_rxt;
        s.board.again = again;
        s.board.limited = limited;
        refuse(&s.image(), "SACK");
    }
    let mut s = original.clone();
    s.board.ranges.insert(
        1,
        Range {
            start: 4000,
            end: 6000,
        },
    );
    refuse(&s.image(), "SACK");
    let mut bad = original.image();
    let src = source(&bad);
    let FlowGeneratorKind::Tcp(t) = &mut bad.host_states[src].generators[0].kind else {
        unreachable!()
    };
    t.active_timer.as_mut().unwrap().rto_ns += 1;
    refuse(&bad, "SACK");
    let mut bad = original.image();
    let dst = sink(&bad);
    bad.host_states[dst].tcp_receivers[0]
        .out_of_order
        .push(TcpReceiveRange { start: 10, end: 20 });
    refuse(&bad, "SACK");
    let mut bad = original.image();
    let table = bad.host_states[dst].tcp_receivers.sack_mut().unwrap();
    table.receivers.get_mut(&FlowId(0)).unwrap().receive(
        &mut table.rows[0].next_expected_sequence,
        2000,
        3000,
    );
    table.rows[0].next_expected_sequence = 2000;
    refuse(&bad, "SACK");
    let mut bad = original.image();
    bad.host_states[dst]
        .tcp_receivers
        .sack_mut()
        .unwrap()
        .receivers
        .clear();
    refuse(&bad, "SACK");
    let mut bad = original.image();
    let s = bad.host_states[src]
        .tcp_receivers
        .sack_mut()
        .unwrap()
        .senders
        .remove(&FlowId(0))
        .unwrap();
    bad.host_states[dst]
        .tcp_receivers
        .sack_mut()
        .unwrap()
        .senders
        .insert(FlowId(0), s);
    refuse(&bad, "SACK");
}

#[test]
fn reject_overflowing_sack_data_at_import() {
    let mut image = flow(0, 10000, reno(10000)).image();
    wire(
        &mut image,
        PacketKind::TcpData(TcpDataHeader {
            sequence: u64::MAX - 1,
            sent_time_ns: 0,
            retransmission: false,
        }),
        2,
        false,
        NOW,
    );
    assert!(validate(&image, Backend::Scalar).is_err());
}

#[test]
fn reject_corrupt_wire_records() {
    let mut i = flow(0, 10000, reno(10000)).image();
    let src = source(&i);
    let dst = sink(&i);
    let id = wire(
        &mut i,
        PacketKind::TcpSackAck(TcpSackAckHeader {
            block_count: 1,
            acknowledgment: 0,
            echoed_sent_time_ns: 0,
        }),
        52,
        false,
        NOW,
    );
    let reply = SackReply {
        acknowledged_bytes: 1000,
        ranges: ack(0, &[(1000, 4000)]).blocks.ranges,
    };
    i.host_states[src]
        .tcp_receivers
        .sack_mut()
        .unwrap()
        .live
        .insert(id, reply);
    check(&i, Some(NOW + 1));
    for (bytes, start, end, padding) in [
        (0, 1000, 4000, 0),
        (1001, 1000, 4000, 0),
        (1000, 0, 4000, 0),
        (1000, 1000, 1000, 0),
        (1000, 1000, 100001, 0),
        (1000, 1000, 4000, 1),
    ] {
        let mut bad = i.clone();
        let row = bad.host_states[src]
            .tcp_receivers
            .sack_mut()
            .unwrap()
            .live
            .get_mut(&id)
            .unwrap();
        row.acknowledged_bytes = bytes;
        row.ranges[0] = Range { start, end };
        row.ranges[1].start = padding;
        refuse(&bad, "SACK");
    }
    let mut bad = i.clone();
    bad.initial_packets[0].size_bytes = 40;
    refuse(&bad, "SACK");
    let mut bad = i.clone();
    bad.host_states[dst]
        .tcp_receivers
        .sack_mut()
        .unwrap()
        .live
        .insert(id, reply);
    refuse(&bad, "SACK");
    bad.host_states[src]
        .tcp_receivers
        .sack_mut()
        .unwrap()
        .live
        .remove(&id);
    refuse(&bad, "SACK");
    let mut bad = i.clone();
    bad.initial_packets[0].kind = PacketKind::TcpAck(TcpAckHeader {
        acknowledgment: 0,
        acknowledged_bytes: 1000,
        echoed_sent_time_ns: 0,
    });
    refuse(&bad, "SACK");
    let mut bad = i;
    bad.initial_packets[0].ecn_marked = true;
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 4 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        assert!(validate(&bad, backend).is_err());
    }
}

#[test]
fn refuse_too_large_a_byte_domain_without_starting() {
    let mut i = flow(0, 10000, reno(10000)).image();
    let src = source(&i);
    let FlowGeneratorKind::Tcp(t) = &mut i.host_states[src].generators[0].kind else {
        unreachable!()
    };
    t.total_bytes = u64::MAX / 2;
    refuse(&i, "SACK");
}

#[test]
fn ring_capacity_retries_and_warm_restart() {
    for sender in [false, true] {
        let mut image = flow(0, 10000, reno(10000)).image();
        for start in [5000, 1000, 7000, 3000, 9000] {
            let span = Range {
                start,
                end: start + 500,
            };
            if sender {
                let id = wire(
                    &mut image,
                    PacketKind::TcpSackAck(TcpSackAckHeader {
                        acknowledgment: 0,
                        echoed_sent_time_ns: 0,
                        block_count: 1,
                    }),
                    52,
                    false,
                    NOW,
                );
                let src = source(&image);
                image.host_states[src]
                    .tcp_receivers
                    .sack_mut()
                    .unwrap()
                    .live
                    .insert(
                        id,
                        SackReply {
                            acknowledged_bytes: 500,
                            ranges: [span, Range::default(), Range::default(), Range::default()],
                        },
                    );
            } else {
                wire(
                    &mut image,
                    PacketKind::TcpData(TcpDataHeader {
                        sequence: start,
                        sent_time_ns: 0,
                        retransmission: false,
                    }),
                    500,
                    false,
                    NOW,
                );
            }
        }
        let cut = Some(NOW + 1);
        let result = check_host(&image, cut);
        let owner = if sender { source(&image) } else { sink(&image) };
        let table = result.host_states[owner].tcp_receivers.sack().unwrap();
        let ranges = if sender {
            &table.senders[&FlowId(0)].ranges
        } else {
            table.receivers[&FlowId(0)].held()
        };
        assert_eq!(ranges.len(), 5);

        #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
        retry_from_one_cell(&image, cut);
    }
}

#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
fn retry_from_one_cell(image: &SimulationImage, cut: Option<u64>) {
    #[cfg(feature = "cuda")]
    use days_executor::{CudaArena as Arena, CudaConfig as Config, CudaError as Error};
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    use days_executor::{MetalArena as Arena, MetalConfig as Config, MetalError as Error};

    let mode = ObservationMode::Summary;
    let mut expected = run_scalar_with_observations(image, cut, mode).unwrap();
    expected.diagnostics = None;
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    let executor = MetalExecutor::for_image(image).unwrap();
    #[cfg(feature = "cuda")]
    let executor = CudaExecutor::new().unwrap();
    for streams_enabled in [false, true] {
        let mut config = Config {
            streams_enabled,
            ..Default::default()
        };
        config.capacity_caps.tcp_receiver_ranges_per_flow = Some(1);
        config.capacity_caps.tcp_ledger_segments_per_flow = Some(0);
        let refused = executor.run_with_observations(
            image,
            cut,
            Config {
                max_capacity_retries: 0,
                ..config
            },
            mode,
        );
        assert!(
            matches!(
                refused,
                Err(Error::CapacityExceeded {
                    arena: Arena::TcpReceiverRanges,
                    flow: Some(FlowId(0)),
                    capacity: 1,
                    demand: 2,
                    ..
                })
            ),
            "{refused:?}"
        );
        let run = executor
            .run_with_observations(image, cut, config, mode)
            .unwrap();
        same(&expected, &run.result);
        assert!(
            run.capacity_retry_trace
                .iter()
                .any(|r| r.arena == Arena::TcpReceiverRanges && r.flow == Some(FlowId(0)))
        );
        assert!(
            run.capacity_warm_start
                .tcp_ledger_segments_by_flow
                .is_empty()
        );
        let warm = executor
            .run_with_observations_warm_started(image, cut, config, mode, &run.capacity_warm_start)
            .unwrap();
        assert!(warm.capacity_retry_trace.is_empty());
        same(&expected, &warm.result);
    }
}
