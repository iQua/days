//! The cases of `proofs/Proof/Sack/Examples.lean`, with their numbers. The random tests are in
//! `reference.rs`.

mod reference;

use super::*;
use crate::tcp::{CUBIC_WINDOW_SCALE as SEG, DCTCP_SCALE, DctcpWindow, TcpCubic, TcpReno};

const SECOND: u64 = 1_000_000_000;

fn range(start: u64, end: u64) -> Range {
    Range { start, end }
}

fn ranges(pairs: &[(u64, u64)]) -> Vec<Range> {
    pairs
        .iter()
        .map(|&(start, end)| range(start, end))
        .collect()
}

fn pairs(ring: &RangeRing) -> Vec<(u64, u64)> {
    (0..ring.len())
        .map(|index| (ring.get(index).start, ring.get(index).end))
        .collect()
}

fn ring(pairs: &[(u64, u64)]) -> RangeRing {
    let mut ring = RangeRing::new();
    for (index, range) in ranges(pairs).into_iter().enumerate() {
        ring.insert(index, range);
    }
    ring
}

fn block_list(blocks: &[(u64, u64)]) -> SackBlocks {
    let mut list = SackBlocks::default();
    for range in ranges(blocks) {
        list.ranges[list.count] = range;
        list.count += 1;
    }
    list
}

fn block_pairs(blocks: &SackBlocks) -> Vec<(u64, u64)> {
    blocks.ranges[..blocks.count]
        .iter()
        .map(|range| (range.start, range.end))
        .collect()
}

// 1. The receiver

/// A receiver whose blocks were reported in the given order, the last one first.
fn receiver(held: &[(u64, u64)]) -> SackReceiver {
    let mut sorted = held.to_vec();
    sorted.sort_unstable();
    SackReceiver {
        sorted: ring(&sorted),
        recent: ring(held),
    }
}

type Reply = (u64, Vec<(u64, u64)>, u64);

fn replies(mut frontier: u64, held: &[(u64, u64)], segments: &[(u64, u64)]) -> Vec<Reply> {
    let mut receiver = receiver(held);
    segments
        .iter()
        .map(|&(start, stop)| {
            receiver.receive(&mut frontier, start, stop);
            let blocks = receiver.blocks();
            let size = 40 + option_bytes(blocks.count as u64);
            (frontier, block_pairs(&blocks), size)
        })
        .collect()
}

#[test]
fn rfc_2018_case_1() {
    assert_eq!(
        replies(
            5000,
            &[],
            &[(5000, 5500), (5500, 6000), (6000, 6500), (6500, 7000)]
        ),
        [
            (5500, vec![], 40),
            (6000, vec![], 40),
            (6500, vec![], 40),
            (7000, vec![], 40)
        ]
    );
}

#[test]
fn rfc_2018_case_2() {
    let segments: Vec<_> = (0..7).map(|k| (5500 + 500 * k, 6000 + 500 * k)).collect();
    let expected: Vec<Reply> = (0..7)
        .map(|k| (5000, vec![(5500, 6000 + 500 * k)], 52))
        .collect();
    assert_eq!(replies(5000, &[], &segments), expected);
}

#[test]
fn rfc_2018_case_3() {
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
fn five_blocks() {
    assert_eq!(
        replies(
            0,
            &[],
            &[
                (9000, 9500),
                (7000, 7500),
                (5000, 5500),
                (3000, 3500),
                (1000, 1500),
                (0, 1000)
            ]
        ),
        [
            (0, vec![(9000, 9500)], 52),
            (0, vec![(7000, 7500), (9000, 9500)], 60),
            (0, vec![(5000, 5500), (7000, 7500), (9000, 9500)], 68),
            (
                0,
                vec![(3000, 3500), (5000, 5500), (7000, 7500), (9000, 9500)],
                76
            ),
            (
                0,
                vec![(1000, 1500), (3000, 3500), (5000, 5500), (7000, 7500)],
                76
            ),
            (
                1500,
                vec![(3000, 3500), (5000, 5500), (7000, 7500), (9000, 9500)],
                76
            )
        ]
    );
}

#[test]
fn segment_that_arrives_twice() {
    let both = vec![(2000, 4000), (5000, 6000)];
    assert_eq!(
        replies(
            1000,
            &[(5000, 6000), (2000, 4000)],
            &[(3000, 4000), (0, 1000)]
        ),
        [(1000, both.clone(), 60), (1000, both, 60)]
    );
}

// 2. The scoreboard

fn scoreboard(sacked: &[(u64, u64)]) -> SackSender {
    SackSender {
        ranges: ring(sacked),
        ..SackSender::new()
    }
}

#[test]
fn update_in_any_order() {
    let mut sack = scoreboard(&[(1000, 3000)]);
    let blocks = block_list(&[(8000, 9500), (4000, 5000), (5000, 6000)]);
    assert!(sack.update(1000, 2000, 9000, &blocks));
    assert_eq!(
        pairs(&sack.ranges),
        [(2000, 3000), (4000, 6000), (8000, 9000)]
    );
}

#[test]
fn is_lost_by_octets() {
    assert!(!scoreboard(&[(1000, 3000)]).is_lost(0, 1000));
    assert!(scoreboard(&[(1000, 3001)]).is_lost(0, 1000));
}

#[test]
fn is_lost_by_sequences() {
    let sack = scoreboard(&[(1000, 1001), (2000, 2001), (3000, 3001)]);
    assert!(sack.is_lost(0, 1000));
    assert!(!sack.is_lost(1500, 1000));
}

#[test]
fn set_pipe() {
    let sack = scoreboard(&[(1000, 4000), (5000, 6000)]);
    // Sent again, up to 5000: 0..999 and 4000..4999.
    let again = 2000;
    assert_eq!(sack.in_flight(0, 8000, 1000, 0) + again, 1000 + 2000 + 2000);
}

// 3. The sender

struct Sender {
    tcp: TcpGenerator,
    sack: SackSender,
    timer: Option<u64>,
}

#[derive(Debug, Eq, PartialEq)]
struct View {
    una: u64,
    nxt: u64,
    sacked: Vec<(u64, u64)>,
    mode: Mode,
    dup_acks: u64,
    window: u64,
}

fn view(una: u64, nxt: u64, sacked: &[(u64, u64)], mode: Mode, dup_acks: u64, window: u64) -> View {
    View {
        una,
        nxt,
        sacked: sacked.to_vec(),
        mode,
        dup_acks,
        window,
    }
}

/// Segments as (start, size, again).
type Sent = Vec<(u64, u64, bool)>;

fn sent(out: &[Segment]) -> Sent {
    out.iter().map(|s| (s.start, s.size, s.again)).collect()
}

fn flow_of(total: u64, una: u64, nxt: u64, control: TcpCongestionControl) -> Sender {
    let mss = 1000;
    let mut tcp = TcpGenerator::new(total, mss, 40, control);
    tcp.highest_ack = una;
    tcp.next_sequence = nxt;
    tcp.srtt_ns = 1000;
    tcp.rto_ns = SECOND;
    Sender {
        tcp,
        sack: SackSender::new(),
        timer: Some(777),
    }
}

fn flow(una: u64, nxt: u64, control: TcpCongestionControl) -> Sender {
    flow_of(100_000, una, nxt, control)
}

fn initial_reno() -> TcpReno {
    match TcpCongestionControl::reno(1000) {
        TcpCongestionControl::Reno(state) => state,
        _ => unreachable!(),
    }
}

fn reno(cwnd: u64) -> TcpCongestionControl {
    TcpCongestionControl::Reno(TcpReno {
        cwnd_bytes: cwnd,
        phase: TcpPhase::SlowStart,
        ..initial_reno()
    })
}

fn ack(edge: u64, blocks: &[(u64, u64)]) -> SackAck {
    SackAck {
        edge,
        echoed_sent_time_ns: 0,
        ece: false,
        blocks: block_list(blocks),
    }
}

fn marked(edge: u64) -> SackAck {
    SackAck {
        ece: true,
        ..ack(edge, &[])
    }
}

impl Sender {
    fn on_ack_at(&mut self, ack: SackAck, now: u64) -> Sent {
        let mut out = Vec::new();
        let action = on_ack(&mut self.tcp, &mut self.sack, &ack, now, &mut out);
        let fresh = Some(now + self.tcp.rto_ns);
        self.timer = match action {
            TimerAction::Stop => None,
            TimerAction::Restart => fresh,
            TimerAction::Keep => self.timer.or(fresh),
        };
        sent(&out)
    }

    fn on_ack(&mut self, ack: SackAck) -> Sent {
        self.on_ack_at(ack, 1000)
    }

    fn run(&mut self, acks: &[SackAck]) -> Vec<Sent> {
        acks.iter().map(|&ack| self.on_ack(ack)).collect()
    }

    /// The host matches an expiry with the timer that runs. Any other does nothing.
    fn on_timeout(&mut self, now: u64) -> Sent {
        if self.timer != Some(now) {
            return Vec::new();
        }
        let segment = on_timeout(&mut self.tcp, &mut self.sack);
        self.timer = Some(now + self.tcp.rto_ns);
        sent(&[segment])
    }

    fn view(&self) -> View {
        View {
            una: self.tcp.highest_ack,
            nxt: self.tcp.next_sequence,
            sacked: pairs(&self.sack.ranges),
            mode: mode(&self.tcp),
            dup_acks: self.tcp.control.duplicate_acks(),
            window: self.window(),
        }
    }

    fn window(&self) -> u64 {
        self.tcp.control.cwnd_bytes(1000)
    }

    /// The threshold in the unit of the controller.
    fn threshold(&self) -> u64 {
        match self.tcp.control {
            TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
                state.ssthresh_bytes
            }
            TcpCongestionControl::Cubic(state) => state.ssthresh_scaled,
        }
    }

    fn pipe(&self) -> u64 {
        let tcp = &self.tcp;
        self.sack
            .in_flight(tcp.highest_ack, tcp.next_sequence, tcp.mss_bytes, 0)
            + self.sack.again
    }
}

fn two_losses() -> Vec<SackAck> {
    vec![
        ack(0, &[(1000, 2000)]),
        ack(0, &[(1000, 3000)]),
        ack(0, &[(1000, 4000)]),
        ack(0, &[(5000, 6000), (1000, 4000)]),
        ack(0, &[(5000, 7000), (1000, 4000)]),
        ack(0, &[(5000, 8000), (1000, 4000)]),
        ack(0, &[(5000, 9000), (1000, 4000)]),
        ack(0, &[(5000, 10000), (1000, 4000)]),
        ack(0, &[(5000, 11000), (1000, 4000)]),
        ack(0, &[(5000, 12000), (1000, 4000)]),
        ack(4000, &[(5000, 12000)]),
        ack(12000, &[]),
    ]
}

#[test]
fn two_losses_segments() {
    let mut sender = flow(0, 10000, reno(10000));
    assert_eq!(
        sender.run(&two_losses()),
        [
            vec![(10000, 1000, false)],
            vec![(11000, 1000, false)],
            vec![(0, 1000, true)],
            vec![],
            vec![],
            vec![],
            vec![(4000, 1000, true)],
            vec![(12000, 1000, false)],
            vec![(13000, 1000, false)],
            vec![(14000, 1000, false)],
            vec![(15000, 1000, false)],
            vec![(16000, 1000, false)],
        ]
    );
}

#[test]
fn two_losses_views() {
    let after = |count: usize| {
        let mut sender = flow(0, 10000, reno(10000));
        sender.run(&two_losses()[..count]);
        sender.view()
    };
    assert_eq!(
        after(2),
        view(0, 12000, &[(1000, 3000)], Mode::Ordinary, 2, 10000)
    );
    assert_eq!(
        after(3),
        view(0, 12000, &[(1000, 4000)], Mode::Recovery, 3, 5000)
    );
    assert_eq!(
        after(11),
        view(4000, 16000, &[(5000, 12000)], Mode::Recovery, 0, 5000)
    );
    assert_eq!(after(12), view(12000, 17000, &[], Mode::Ordinary, 0, 5000));
}

#[test]
fn step_2() {
    let mut sender = flow(0, 10000, reno(10000));
    assert_eq!(sender.on_ack(ack(0, &[(1000, 4000)])), [(0, 1000, true)]);
    assert_eq!(
        sender.view(),
        view(0, 10000, &[(1000, 4000)], Mode::Recovery, 1, 5000)
    );
}

#[test]
fn step_1() {
    // The flight is below the window, so the cut starts from the flight.
    let mut sender = flow_of(5000, 0, 5000, reno(8000));
    let acks = [
        ack(0, &[(1000, 1100)]),
        ack(0, &[(1000, 1200)]),
        ack(0, &[(1000, 1300)]),
    ];
    assert_eq!(sender.run(&acks), [vec![], vec![], vec![(0, 1000, true)]]);
    assert_eq!(
        sender.view(),
        view(0, 5000, &[(1000, 1300)], Mode::Recovery, 3, 2500)
    );
    assert_eq!(sender.pipe(), 5700);
}

#[test]
fn copies() {
    let mut sender = flow(0, 10000, reno(10000));
    let acks = [
        ack(1000, &[(2000, 3000)]),
        ack(1000, &[(2000, 3000)]),
        ack(0, &[(4000, 5000), (2000, 3000)]),
    ];
    assert_eq!(
        sender.run(&acks),
        [
            vec![
                (10000, 1000, false),
                (11000, 1000, false),
                (12000, 1000, false)
            ],
            vec![],
            vec![(13000, 1000, false)]
        ]
    );
    let sacked = [(2000, 3000), (4000, 5000)];
    assert_eq!(
        sender.view(),
        view(1000, 14000, &sacked, Mode::Ordinary, 2, 11000)
    );
}

#[test]
fn limited_of_the_first_copy() {
    let mut sender = flow(0, 10000, reno(10000));
    sender.on_ack(ack(1000, &[(2000, 3000)]));
    assert_eq!(sender.sack.limited, 1000);
}

#[test]
fn next_seg_3() {
    let mut sender = flow_of(6000, 0, 6000, reno(6000));
    let acks = [
        ack(0, &[(1000, 4000)]),
        ack(0, &[(5000, 6000), (1000, 4000)]),
    ];
    assert_eq!(
        sender.run(&acks),
        [vec![(0, 1000, true)], vec![(4000, 1000, true)]]
    );
    assert_eq!(sender.pipe(), 3000);
}

#[test]
fn next_seg_4() {
    let mut sender = flow_of(6000, 0, 6000, reno(6000));
    let acks = [ack(0, &[(1000, 5000)]), ack(5000, &[])];
    assert_eq!(
        sender.run(&acks),
        [vec![(0, 1000, true)], vec![(5000, 1000, true)]]
    );
    assert_eq!((sender.sack.high_rxt, sender.sack.rescue), (1000, 6000));
}

fn recovering_of(total: u64, nxt: u64, recover: u64, cwnd: u64, sacked: &[(u64, u64)]) -> Sender {
    let control = TcpCongestionControl::Reno(TcpReno {
        cwnd_bytes: cwnd,
        ssthresh_bytes: cwnd,
        phase: TcpPhase::FastRecovery,
        duplicate_acks: 3,
        recovery_high_sequence: recover,
        ..initial_reno()
    });
    let mut sender = flow_of(total, 0, nxt, control);
    sender.sack = SackSender {
        ranges: ring(sacked),
        // 0..999 are not SACKed in any of the cases.
        again: 1000,
        high_rxt: 1000,
        rescue: 1000,
        ..SackSender::new()
    };
    sender
}

fn recovering(nxt: u64, recover: u64, cwnd: u64, sacked: &[(u64, u64)]) -> Sender {
    recovering_of(100_000, nxt, recover, cwnd, sacked)
}

#[test]
fn next_seg_4_at_equality() {
    let mut sender = recovering_of(7500, 7500, 7500, 5000, &[(1000, 5000)]);
    assert_eq!(sender.on_ack(ack(1000, &[])), []);
    let mut sender = recovering_of(7500, 7500, 7500, 5000, &[(2000, 5000)]);
    assert_eq!(
        sender.on_ack(ack(1001, &[(2000, 5000)])),
        [(1001, 999, true), (6500, 1000, true)]
    );
}

#[test]
fn step_c_needs_a_whole_segment() {
    let more = |cwnd| {
        let mut sender = recovering(10000, 10000, cwnd, &[(1000, 5000)]);
        let mut out = Vec::new();
        let (tcp, sack) = (&mut sender.tcp, &mut sender.sack);
        sack.transmit(tcp, Next::Recovery, 10000, &mut out);
        sent(&out)
    };
    assert_eq!(more(6999), []);
    assert_eq!(more(7000), [(10000, 1000, false)]);
}

#[test]
fn ack_that_ends_a_recovery() {
    let mut sender = recovering(7000, 5000, 5000, &[(1000, 4000)]);
    assert_eq!(
        sender.on_ack(ack(5000, &[(6000, 7000)])),
        [
            (7000, 1000, false),
            (8000, 1000, false),
            (9000, 1000, false)
        ]
    );
    assert_eq!(
        sender.view(),
        view(5000, 10000, &[(6000, 7000)], Mode::Ordinary, 0, 5000)
    );
    assert_eq!(
        sender.on_ack(ack(5000, &[(6000, 8000)])),
        [(10000, 1000, false), (11000, 1000, false)]
    );
    assert_eq!(
        sender.view(),
        view(5000, 12000, &[(6000, 8000)], Mode::Ordinary, 1, 5000)
    );
}

// 4. The timeout

/// The recovery of `two_losses` after seven ACKs.
fn before_expiry() -> Sender {
    let mut sender = flow(0, 10000, reno(10000));
    sender.run(&two_losses()[..7]);
    sender
}

fn expired() -> Sender {
    let mut sender = before_expiry();
    assert_eq!(sender.on_timeout(1000 + SECOND), [(0, 1000, true)]);
    sender
}

#[test]
fn timeout_in_a_recovery() {
    let sender = expired();
    assert_eq!(
        sender.view(),
        view(0, 12000, &[], Mode::AfterTimeout, 0, 1000)
    );
    assert_eq!(sender.tcp.control.recovery_high_sequence(), 12000);
    assert_eq!(sender.tcp.rto_ns, 2 * SECOND);
    assert_eq!(sender.timer, Some(1000 + 3 * SECOND));
    assert_eq!(sender.threshold(), 2500);
}

#[test]
fn expiry_of_an_old_timer() {
    let mut sender = before_expiry();
    let before = (sender.tcp, sender.sack.clone(), sender.timer);
    assert_eq!(sender.on_timeout(777), []);
    assert_eq!((sender.tcp, sender.sack, sender.timer), before);
}

#[test]
fn slow_start_after_a_timeout() {
    let mut sender = expired();
    assert_eq!(
        sender.on_ack(ack(4000, &[(5000, 12000)])),
        [(4000, 1000, true), (12000, 1000, false)]
    );
    assert_eq!(
        sender.on_ack(ack(4000, &[(5000, 13000)])),
        [(13000, 1000, false)]
    );
    assert_eq!(
        sender.view(),
        view(4000, 14000, &[(5000, 13000)], Mode::AfterTimeout, 2, 2000)
    );
    assert_eq!(
        sender.on_ack(ack(13000, &[])),
        [(14000, 1000, false), (15000, 500, false)]
    );
    assert_eq!(
        sender.view(),
        view(13000, 15500, &[], Mode::Ordinary, 0, 2500)
    );
}

#[test]
fn stuck() {
    let mut sender = flow(0, 10000, reno(10000));
    for end in [4000, 10000, 14000, 18000, 22000, 26000] {
        sender.on_ack(ack(0, &[(1000, end)]));
    }
    assert_eq!(
        sender.view(),
        view(0, 30000, &[(1000, 26000)], Mode::Recovery, 1, 5000)
    );
    assert_eq!(sender.threshold(), 5000);
    assert_eq!(sender.on_timeout(1000 + SECOND), [(0, 1000, true)]);
    assert_eq!(
        sender.view(),
        view(0, 30000, &[], Mode::AfterTimeout, 0, 1000)
    );
    assert_eq!(sender.threshold(), 2500);
}

#[test]
fn same_segment_expires_again() {
    let mut sender = expired();
    assert_eq!(sender.on_timeout(1000 + 3 * SECOND), [(0, 1000, true)]);
    assert_eq!((sender.threshold(), sender.tcp.rto_ns), (2500, 4 * SECOND));
}

#[test]
fn retransmission_lost_after_a_timeout() {
    let mut sender = expired();
    sender.on_ack(ack(4000, &[(5000, 12000)]));
    sender.on_ack(ack(4000, &[(5000, 13000)]));
    assert_eq!(sender.tcp.next_sequence - sender.tcp.highest_ack, 10000);
    assert_eq!(sender.threshold(), 2500);
    assert_eq!(sender.on_timeout(1000 + SECOND), [(4000, 1000, true)]);
    assert_eq!(sender.threshold(), 2000);
}

fn avoiding(cwnd: u64, ssthresh: u64, recover: u64) -> TcpCongestionControl {
    TcpCongestionControl::Reno(TcpReno {
        cwnd_bytes: cwnd,
        ssthresh_bytes: ssthresh,
        phase: TcpPhase::CongestionAvoidance,
        recovery_high_sequence: recover,
        ..initial_reno()
    })
}

#[test]
fn threshold_after_a_timeout_does_not_rise() {
    let mut sender = flow(0, 20000, avoiding(8000, 3000, 20000));
    sender.on_timeout(777);
    assert_eq!(sender.threshold(), 3000);
}

#[test]
fn timeout_outside_a_recovery() {
    let mut sender = flow(0, 10000, avoiding(10000, 3000, 0));
    sender.on_timeout(777);
    assert_eq!(sender.threshold(), 5000);
}

fn refilling() -> Sender {
    let control = TcpCongestionControl::Reno(TcpReno {
        cwnd_bytes: 2000,
        phase: TcpPhase::SlowStart,
        recovery_high_sequence: 12000,
        ..initial_reno()
    });
    flow(10000, 16000, control)
}

#[test]
fn recovery_at_the_recovery_point() {
    let mut sender = refilling();
    assert_eq!(
        sender.on_ack(ack(12000, &[(13000, 16000)])),
        [(12000, 1000, true), (16000, 1000, false)]
    );
    assert_eq!((mode(&sender.tcp), sender.window()), (Mode::Recovery, 2000));
    let mut sender = refilling();
    assert_eq!(
        sender.on_ack(ack(11000, &[(13000, 16000)])),
        [
            (11000, 1000, true),
            (16000, 1000, false),
            (17000, 1000, false)
        ]
    );
    assert_eq!(
        (mode(&sender.tcp), sender.window()),
        (Mode::AfterTimeout, 3000)
    );
}

// 5. The three controllers

#[test]
fn reno_threshold_of_two_segments() {
    let mut sender = flow(0, 3000, reno(3000));
    sender.on_ack(ack(0, &[(1000, 3000)]));
    assert_eq!(sender.window(), 3000);
    let mut sender = flow(0, 3000, reno(3000));
    sender.sack.enter(&mut sender.tcp, &mut Vec::new());
    assert_eq!(sender.window(), 2000);
}

fn initial_cubic() -> TcpCubic {
    match TcpCongestionControl::cubic(1000) {
        TcpCongestionControl::Cubic(state) => state,
        _ => unreachable!(),
    }
}

fn cubic() -> TcpCongestionControl {
    TcpCongestionControl::Cubic(TcpCubic {
        cwnd_scaled: 10 * SEG,
        w_max_scaled: 12 * SEG,
        phase: TcpPhase::CongestionAvoidance,
        epoch_start_ns: 0,
        srtt_ns: 1000,
        ..initial_cubic()
    })
}

#[test]
fn cubic_enters() {
    let mut sender = flow(0, 10000, cubic());
    assert_eq!(sender.on_ack(ack(0, &[(1000, 4000)])), [(0, 1000, true)]);
    assert_eq!(
        sender.tcp.control,
        TcpCongestionControl::Cubic(TcpCubic {
            cwnd_scaled: 7 * SEG,
            ssthresh_scaled: 7 * SEG,
            phase: TcpPhase::FastRecovery,
            duplicate_acks: 1,
            recovery_high_sequence: 10000,
            w_max_scaled: 8_500_000_000,
            w_last_max_scaled: 10 * SEG,
            srtt_ns: 1000,
            ..initial_cubic()
        })
    );
}

/// After a recovery more than a window can be outstanding. The next cut starts from the window.
#[test]
fn cubic_two_windows() {
    let mut tcp = TcpGenerator::new(29000, 1000, 40, TcpCongestionControl::cubic(1000));
    fill(&mut tcp, &mut Vec::new());
    let mut sender = Sender {
        tcp,
        sack: SackSender::new(),
        timer: Some(777),
    };
    for edge in 1..=8 {
        sender.on_ack(ack(1000 * edge, &[]));
    }
    for end in 10..=17 {
        sender.on_ack(ack(8000, &[(9000, 1000 * end)]));
    }
    sender.on_ack(ack(8000, &[(18000, 19000), (9000, 17000)]));
    sender.on_ack(ack(17000, &[(18000, 19000)]));
    for end in 21..=25 {
        sender.on_ack(ack(17000, &[(20000, 1000 * end), (18000, 19000)]));
    }
    sender.on_ack(ack(19000, &[(20000, 25000)]));
    assert_eq!(
        sender.view(),
        view(19000, 29000, &[(20000, 25000)], Mode::Ordinary, 0, 6300)
    );
    let out = sender.on_ack(ack(19000, &[(20000, 26000)]));
    assert_eq!(out, [(19000, 1000, true)]);
    assert_eq!(
        sender.view(),
        view(19000, 29000, &[(20000, 26000)], Mode::Recovery, 1, 4410)
    );
    assert_eq!(
        sender.tcp.control,
        TcpCongestionControl::Cubic(TcpCubic {
            cwnd_scaled: 4_410_000_000,
            ssthresh_scaled: 4_410_000_000,
            phase: TcpPhase::FastRecovery,
            duplicate_acks: 1,
            recovery_high_sequence: 29000,
            w_max_scaled: 5_355_000_000,
            w_last_max_scaled: 6_300_000_000,
            srtt_ns: 1000,
            ..initial_cubic()
        })
    );
}

#[test]
fn cubic_leaves() {
    let mut sender = flow(0, 10000, cubic());
    let new: Sent = (10..17).map(|k| (1000 * k, 1000, false)).collect();
    assert_eq!(
        sender.run(&[ack(0, &[(1000, 4000)]), ack(10000, &[])]),
        [vec![(0, 1000, true)], new]
    );
}

fn dctcp_state(cwnd: u64, phase: TcpPhase) -> TcpReno {
    TcpReno {
        cwnd_bytes: cwnd,
        phase,
        ..initial_reno()
    }
}

#[test]
fn dctcp_in_a_recovery() {
    let window = DctcpWindow {
        alpha: 32768,
        window_end: 3000,
        bytes_acked: 500,
        bytes_marked: 0,
    };
    let control =
        TcpCongestionControl::Dctcp(dctcp_state(10000, TcpPhase::CongestionAvoidance), window);
    let mut sender = flow(0, 10000, control);
    let reno = TcpReno {
        cwnd_bytes: 5000,
        ssthresh_bytes: 5000,
        phase: TcpPhase::FastRecovery,
        recovery_high_sequence: 10000,
        ..initial_reno()
    };
    sender.on_ack(ack(0, &[(1000, 4000)]));
    let entered = TcpReno {
        duplicate_acks: 1,
        ..reno
    };
    assert_eq!(
        sender.tcp.control,
        TcpCongestionControl::Dctcp(entered, window)
    );
    sender.on_ack(marked(4000));
    let window = DctcpWindow {
        alpha: 34360,
        window_end: 10000,
        bytes_acked: 0,
        bytes_marked: 0,
    };
    assert_eq!(
        sender.tcp.control,
        TcpCongestionControl::Dctcp(reno, window)
    );
}

#[test]
fn cubic_timeout_in_a_recovery() {
    let mut sender = flow(0, 10000, cubic());
    sender.on_ack(ack(0, &[(1000, 4000)]));
    sender.on_timeout(1000 + SECOND);
    assert_eq!(sender.threshold(), 4_900_000_000);
}

fn marking() -> TcpCongestionControl {
    let window = DctcpWindow {
        alpha: DCTCP_SCALE,
        window_end: 0,
        bytes_acked: 0,
        bytes_marked: 0,
    };
    TcpCongestionControl::Dctcp(dctcp_state(10000, TcpPhase::CongestionAvoidance), window)
}

#[test]
fn marks_then_loss() {
    let mut sender = flow(0, 10000, marking());
    let acks = [
        marked(1000),
        ack(2000, &[]),
        ack(3000, &[]),
        ack(4000, &[]),
        ack(5000, &[]),
        ack(5000, &[(6000, 7000)]),
        ack(5000, &[(6000, 8000)]),
        ack(5000, &[(6000, 9000)]),
    ];
    assert_eq!(
        sender.run(&acks),
        [
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
            vec![(10000, 1000, false)],
            vec![(11000, 1000, false)],
            vec![(5000, 1000, true), (12000, 1000, false)]
        ]
    );
    assert_eq!(
        sender.view(),
        view(5000, 13000, &[(6000, 9000)], Mode::Recovery, 3, 5000)
    );
    let recover = sender.tcp.control.recovery_high_sequence();
    assert_eq!((sender.threshold(), recover), (5000, 12000));
    assert_eq!((sender.sack.high_rxt, sender.sack.rescue), (6000, 6000));
}

#[test]
fn marks_then_loss_at_the_boundary() {
    let window = |marked| {
        let mut sender = flow(5000, 15000, marking());
        sender.sack.marked = marked;
        sender.on_ack(ack(5000, &[(6000, 9000)]));
        sender.window()
    };
    assert_eq!((window(5000), window(5001)), (5000, 10000));
}

// 6. The start and the timer

fn start(total: u64) -> (TcpGenerator, Sent) {
    let mut tcp = TcpGenerator::new(total, 1000, 40, TcpCongestionControl::reno(1000));
    let mut out = Vec::new();
    fill(&mut tcp, &mut out);
    (tcp, sent(&out))
}

#[test]
fn start_sends_the_initial_window() {
    let (tcp, out) = start(100_000);
    assert_eq!(out, [(0, 1000, false), (1000, 1000, false)]);
    assert_eq!(tcp.bytes_in_flight, 2000);
    let (tcp, out) = start(1500);
    assert_eq!(out, [(0, 1000, false), (1000, 500, false)]);
    assert_eq!(tcp.bytes_in_flight, 1500);
}

#[test]
fn fill_counts_only_unacknowledged_bytes() {
    let mut tcp = flow(1000, 2000, reno(3000)).tcp;
    fill(&mut tcp, &mut Vec::new());
    assert_eq!(tcp.next_sequence, 4000);
    assert_eq!(tcp.bytes_in_flight, 3000);
}

#[test]
fn timer() {
    // The host starts the timer after the first segments, for the initial timeout.
    assert_eq!(start(100_000).0.rto_ns, SECOND);
    let after = |total, una, reply: SackAck| {
        let mut sender = flow_of(total, una, 10000, reno(10000));
        sender.on_ack(reply);
        sender.timer
    };
    assert_eq!(after(100_000, 0, ack(0, &[(1000, 2000)])), Some(777));
    assert_eq!(
        after(100_000, 0, ack(0, &[(1000, 4000)])),
        Some(1000 + SECOND)
    );
    assert_eq!(after(100_000, 0, ack(1000, &[])), Some(1000 + SECOND));
    assert_eq!(after(10_000, 9000, ack(10000, &[])), None);
}

/// A flow without loss holds no memory.
#[test]
fn no_memory_without_loss() {
    let mut sender = flow(0, 10000, reno(10000));
    let mut receiver = SackReceiver::new();
    let mut frontier = 0;
    for edge in 1..=10 {
        receiver.receive(&mut frontier, 1000 * (edge - 1), 1000 * edge);
        assert_eq!(receiver.blocks().count, 0);
        sender.on_ack(ack(frontier, &[]));
    }
    assert_eq!(sender.sack.ranges.capacity(), 0);
    assert_eq!(receiver.sorted.capacity() + receiver.recent.capacity(), 0);
}

#[test]
fn four_segments() {
    let mut sender = flow_of(4000, 0, 0, TcpCongestionControl::cubic(1000));
    fill(&mut sender.tcp, &mut Vec::new());
    sender.run(&[
        ack(1000, &[]),
        ack(1000, &[(2000, 3000)]),
        ack(1000, &[(2000, 4000)]),
    ]);
    assert_eq!(
        sender.view(),
        view(1000, 4000, &[(2000, 4000)], Mode::Ordinary, 2, 2000)
    );
    sender.on_timeout(1000 + SECOND);
    assert_eq!(sender.threshold(), 2 * SEG);
    sender.on_timeout(1000 + 3 * SECOND);
    let TcpCongestionControl::Cubic(cubic) = sender.tcp.control else {
        unreachable!()
    };
    assert_eq!(cubic.w_last_max_scaled, 2 * SEG);
}

#[test]
fn marks_then_expiry() {
    let mut sender = flow(
        0,
        20000,
        TcpCongestionControl::Dctcp(
            dctcp_state(20000, TcpPhase::CongestionAvoidance),
            DctcpWindow {
                alpha: DCTCP_SCALE,
                window_end: 0,
                bytes_acked: 0,
                bytes_marked: 0,
            },
        ),
    );
    sender.run(&[marked(1000), ack(11000, &[])]);
    for end in [22000, 32000, 42000, 52000, 62000, 70000] {
        sender.on_ack(ack(11000, &[(12000, end)]));
    }
    assert_eq!(
        sender.view(),
        view(11000, 80000, &[(12000, 70000)], Mode::Recovery, 1, 11000)
    );
    assert_eq!(sender.threshold(), 10000);
    sender.on_timeout(1000 + SECOND);
    assert_eq!(sender.threshold(), 5500);
}
