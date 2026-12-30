//! Random runs against a sender and a receiver that count single octets, written from the
//! text of RFC 6675 and RFC 2018 as `Spec.lean` states it. Growth and the RTT estimate are
//! those of `tcp.rs` in both.

use super::*;

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn percent(&mut self, share: u64) -> bool {
        self.below(100) < share
    }
}

/// Which octets a receiver has, and its blocks, the last one reported first.
struct OctetReceiver {
    has: Vec<bool>,
    held: Vec<(u64, u64)>,
}

impl OctetReceiver {
    fn frontier(&self) -> u64 {
        self.has
            .iter()
            .position(|has| !has)
            .unwrap_or(self.has.len()) as u64
    }

    fn receive(&mut self, start: u64, stop: u64) {
        if stop <= start || stop <= self.frontier() {
            return;
        }
        for octet in start..stop {
            self.has[octet as usize] = true;
        }
        let has = |octet: u64| self.has.get(octet as usize).copied().unwrap_or(false);
        let mut block = (start, stop);
        while block.0 > 0 && has(block.0 - 1) {
            block.0 -= 1;
        }
        while has(block.1) {
            block.1 += 1;
        }
        self.held
            .retain(|held| held.1 < block.0 || block.1 < held.0);
        if block.0 > self.frontier() {
            self.held.insert(0, block);
        }
    }
}

/// RFC 6675 octet by octet.
struct OctetSender {
    tcp: TcpGenerator,
    timer: Option<u64>,
    sacked: Vec<bool>,
    high_rxt: u64,
    rescue: u64,
    limited: u64,
    by_timer: u64,
    marked: u64,
}

impl OctetSender {
    fn new(tcp: TcpGenerator) -> Self {
        Self {
            tcp,
            timer: None,
            sacked: vec![false; tcp.total_bytes as usize],
            high_rxt: 0,
            rescue: 0,
            limited: 0,
            by_timer: 0,
            marked: 0,
        }
    }

    fn una(&self) -> u64 {
        self.tcp.highest_ack
    }

    fn nxt(&self) -> u64 {
        self.tcp.next_sequence
    }

    fn is_sacked(&self, octet: u64) -> bool {
        self.una() <= octet && octet < self.nxt() && self.sacked[octet as usize]
    }

    fn window(&self) -> u64 {
        self.tcp.control.cwnd_bytes(self.tcp.mss_bytes)
    }

    fn recover(&self) -> u64 {
        self.tcp.control.recovery_high_sequence()
    }

    fn is_lost(&self, octet: u64) -> bool {
        let above = (octet + 1..self.nxt()).filter(|&s| self.is_sacked(s));
        let sequences = above
            .clone()
            .filter(|&s| s == octet + 1 || !self.is_sacked(s - 1));
        sequences.count() >= 3 || above.count() as u64 > 2 * self.tcp.mss_bytes
    }

    fn pipe(&self, high_rxt: u64, presumed: u64) -> u64 {
        let mut pipe = 0;
        for octet in self.una()..self.nxt() {
            if !self.is_sacked(octet) {
                pipe += u64::from(presumed <= octet && !self.is_lost(octet));
                pipe += u64::from(octet < high_rxt);
            }
        }
        pipe
    }

    /// Up to one segment from `start`, before `limit` and before an octet that is SACKed.
    fn up_to(&self, start: u64, limit: u64) -> u64 {
        let mut end = start;
        while end < limit && end - start < self.tcp.mss_bytes && !self.is_sacked(end) {
            end += 1;
        }
        end
    }

    fn resend(&mut self, start: u64, limit: u64) -> (u64, u64, bool) {
        self.high_rxt = self.up_to(start, limit);
        (start, self.high_rxt - start, true)
    }

    fn send_new(&mut self) -> Option<(u64, u64, bool)> {
        let start = self.nxt();
        let size = self.tcp.mss_bytes.min(self.tcp.total_bytes - start);
        self.tcp.next_sequence += size;
        (size > 0).then_some((start, size, false))
    }

    fn unsacked(&self, from: u64) -> Option<u64> {
        (from.max(self.una())..self.nxt()).find(|&octet| !self.is_sacked(octet))
    }

    fn next_seg(&mut self) -> Option<(u64, u64, bool)> {
        let outstanding = self.una()..self.nxt();
        let highest = outstanding.clone().rev().find(|&s| self.is_sacked(s));
        let candidate = self
            .unsacked(self.high_rxt)
            .filter(|&octet| highest.is_some_and(|highest| octet < highest));
        if let Some(octet) = candidate.filter(|&octet| self.is_lost(octet)) {
            return Some(self.resend(octet, self.nxt()));
        }
        if let Some(new) = self.send_new() {
            return Some(new);
        }
        if let Some(octet) = candidate {
            return Some(self.resend(octet, self.nxt()));
        }
        if self.una() <= self.rescue {
            return None;
        }
        let last = outstanding.rev().find(|&s| !self.is_sacked(s))?;
        let mut start = last;
        while start > self.una()
            && last + 1 - start < self.tcp.mss_bytes
            && !self.is_sacked(start - 1)
        {
            start -= 1;
        }
        self.rescue = self.recover();
        Some((start, last + 1 - start, true))
    }

    fn next_hole(&mut self) -> Option<(u64, u64, bool)> {
        let recover = self.recover();
        match self.unsacked(self.high_rxt) {
            Some(octet) if octet < recover => Some(self.resend(octet, recover.min(self.nxt()))),
            _ => self.send_new(),
        }
    }

    fn transmit(&mut self, next: Next, out: &mut Sent) {
        let mut pipe = match next {
            Next::Recovery => self.pipe(self.high_rxt, 0),
            Next::AfterTimeout => self.pipe(self.high_rxt, self.recover()),
            Next::Limited => self.pipe(self.una(), 0),
        };
        while pipe + self.tcp.mss_bytes <= self.window() {
            let segment = match next {
                Next::Recovery => self.next_seg(),
                Next::AfterTimeout => self.next_hole(),
                Next::Limited => self.send_new(),
            };
            let Some(segment) = segment else { break };
            if next == Next::Limited {
                self.limited += segment.1;
            }
            pipe += segment.1;
            out.push(segment);
        }
    }

    fn fill(&mut self, out: &mut Sent) {
        let cubic = matches!(self.tcp.control, TcpCongestionControl::Cubic(_));
        loop {
            let left = self.tcp.total_bytes - self.nxt();
            let room = self.window().saturating_sub(self.nxt() - self.una());
            let whole = left.min(self.tcp.mss_bytes);
            let size = if cubic && room < whole {
                0
            } else {
                whole.min(room)
            };
            if size == 0 {
                return;
            }
            out.push((self.nxt(), size, false));
            self.tcp.next_sequence += size;
        }
    }

    fn set_timer(&mut self, now: u64, restart: bool, out: &Sent) {
        let fresh = Some(now + self.tcp.rto_ns);
        self.timer = if self.nxt() <= self.una() {
            None
        } else if restart || out.iter().any(|segment| segment.0 == self.una()) {
            fresh
        } else {
            self.timer.or(fresh)
        };
    }

    fn enter(&mut self, out: &mut Sent) {
        let flight = self.nxt() - self.una() - self.limited;
        let flight = flight.min(self.window());
        let high = self.nxt();
        let mss = self.tcp.mss_bytes;
        let cut = self.una() < self.marked;
        match &mut self.tcp.control {
            TcpCongestionControl::Cubic(state) => {
                let flight = u128::from(flight) * u128::from(SEG) / u128::from(mss);
                let flight = flight.min(2_000_000 * u128::from(SEG)) as u64;
                let cwnd = state.cwnd_scaled;
                state.w_max_scaled = if cwnd < state.w_max_scaled {
                    cwnd * 17 / 20
                } else {
                    cwnd
                };
                state.w_last_max_scaled = cwnd;
                state.ssthresh_scaled = (flight * 7 / 10).max(2 * SEG);
                state.cwnd_scaled = state.ssthresh_scaled;
                state.epoch_start_ns = u64::MAX;
                state.k_ns = 0;
                state.w_est_scaled = 0;
                state.phase = TcpPhase::FastRecovery;
                state.recovery_high_sequence = high;
            }
            TcpCongestionControl::Reno(state) => cut_reno(state, flight, high),
            TcpCongestionControl::Dctcp(state, _) => {
                let (cwnd, ssthresh) = (state.cwnd_bytes, state.ssthresh_bytes);
                cut_reno(state, flight, high);
                if cut {
                    state.cwnd_bytes = cwnd;
                    state.ssthresh_bytes = ssthresh;
                }
            }
        }
        match self.unsacked(self.una()) {
            Some(first) => out.push(self.resend(first, self.nxt())),
            None => {
                let size = mss.min(self.nxt() - self.una());
                self.high_rxt = self.una() + size;
                out.push((self.una(), size, true));
            }
        }
        self.rescue = self.high_rxt;
        self.transmit(Next::Recovery, out);
    }

    /// The controller and the RTT estimate at an ACK of new octets.
    fn advance(&mut self, ack: &SackAck, before: Mode, edge: u64, now: u64) {
        let recover = self.recover();
        let tcp = &mut self.tcp;
        let old = tcp.highest_ack;
        let sample = now.saturating_sub(ack.echoed_sent_time_ns).max(1);
        tcp.rto_ns = update_rto_ns(&mut tcp.srtt_ns, &mut tcp.rtt_var_ns, sample);
        let flight = tcp.next_sequence - old;
        let control = tcp.control;
        tcp.control
            .on_ack(edge - old, now, sample, flight, edge, ack.ece);
        if before == Mode::Recovery && edge < recover {
            match (&mut tcp.control, control) {
                (TcpCongestionControl::Cubic(new), TcpCongestionControl::Cubic(old)) => {
                    new.cwnd_scaled = old.cwnd_scaled;
                }
                (TcpCongestionControl::Reno(new), TcpCongestionControl::Reno(old))
                | (TcpCongestionControl::Dctcp(new, _), TcpCongestionControl::Dctcp(old, _)) => {
                    new.cwnd_bytes = old.cwnd_bytes
                }
                _ => unreachable!(),
            }
        }
        // DCTCP cuts when a count of octets ends in which some were marked.
        if let TcpCongestionControl::Dctcp(state, window) = control {
            let marks = window.bytes_marked + if ack.ece { edge - old } else { 0 };
            if before != Mode::Recovery
                && edge > window.window_end
                && marks > 0
                && state.recovery_high_sequence == 0
            {
                self.marked = tcp.next_sequence;
            }
        }
        tcp.highest_ack = edge;
        self.limited = 0;
    }

    fn on_ack(&mut self, ack: &SackAck, now: u64) -> Sent {
        let mut out = Vec::new();
        let before = mode(&self.tcp);
        let recover = self.recover();
        let edge = ack.edge.min(self.nxt());
        let advanced = self.una() < edge;
        let had: Vec<bool> = (0..self.nxt()).map(|s| self.is_sacked(s)).collect();
        if advanced {
            self.advance(ack, before, edge, now);
        }
        for block in block_pairs(&ack.blocks) {
            for octet in block.0..block.1.min(self.nxt()) {
                self.sacked[octet as usize] = true;
            }
        }
        let fresh = (0..self.nxt()).any(|s| self.is_sacked(s) && !had[s as usize]);
        if before == Mode::Recovery {
            if self.una() < recover {
                self.transmit(Next::Recovery, &mut out);
            } else {
                self.fill(&mut out);
            }
        } else {
            if fresh {
                match &mut self.tcp.control {
                    TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
                        state.duplicate_acks += 1;
                    }
                    TcpCongestionControl::Cubic(state) => state.duplicate_acks += 1,
                }
            }
            let dup_acks = self.tcp.control.duplicate_acks();
            if mode(&self.tcp) == Mode::AfterTimeout {
                self.transmit(Next::AfterTimeout, &mut out);
            } else if fresh && (dup_acks >= 3 || self.is_lost(self.una())) {
                self.enter(&mut out);
            } else {
                if advanced {
                    self.fill(&mut out);
                }
                if fresh {
                    self.transmit(Next::Limited, &mut out);
                }
            }
        }
        self.set_timer(now, advanced, &out);
        out
    }

    fn on_timeout(&mut self, now: u64) -> Sent {
        let ordinary = mode(&self.tcp) == Mode::Ordinary;
        let flight = self.nxt() - self.una();
        if mode(&self.tcp) == Mode::Recovery {
            match &mut self.tcp.control {
                TcpCongestionControl::Reno(s) | TcpCongestionControl::Dctcp(s, _) => {
                    s.phase = TcpPhase::CongestionAvoidance;
                }
                TcpCongestionControl::Cubic(s) => s.phase = TcpPhase::CongestionAvoidance,
            }
        }
        let threshold = |control: &TcpCongestionControl| match control {
            TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
                state.ssthresh_bytes
            }
            TcpCongestionControl::Cubic(state) => state.ssthresh_scaled,
        };
        let present = threshold(&self.tcp.control);
        self.tcp.control.on_timeout(flight, now, self.nxt());
        self.tcp.control.set_recovery_high_sequence(self.nxt());
        let mut new = threshold(&self.tcp.control);
        if !ordinary {
            new = new.min(present);
        }
        if self.una() < self.by_timer {
            new = present;
        }
        match &mut self.tcp.control {
            TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
                state.ssthresh_bytes = new;
            }
            TcpCongestionControl::Cubic(state) => state.ssthresh_scaled = new,
        }
        self.sacked.fill(false);
        self.limited = 0;
        let out = vec![self.resend(self.una(), self.nxt())];
        self.by_timer = self.high_rxt;
        self.tcp.rto_ns = (2 * self.tcp.rto_ns).min(60 * SECOND);
        self.set_timer(now, true, &out);
        out
    }
}

fn cut_reno(state: &mut TcpReno, flight: u64, high: u64) {
    state.ssthresh_bytes = (flight / 2).max(2 * state.mss_bytes);
    state.cwnd_bytes = state.ssthresh_bytes;
    state.phase = TcpPhase::FastRecovery;
    state.ca_credit = 0;
    state.recovery_high_sequence = high;
}

/// What happened in a run, so that a test can ask whether it saw enough.
#[derive(Default)]
struct Seen {
    acks: u64,
    recoveries: u64,
    timeouts: u64,
    most_ranges: usize,
}

/// The network of one run: percentages of loss, of long delays and of marks.
struct Network {
    data_loss: u64,
    ack_loss: u64,
    late: u64,
    marks: u64,
}

fn check(sender: &Sender, reference: &OctetSender, case: &str) {
    let (una, nxt) = (reference.una(), reference.nxt());
    let tcp = TcpGenerator {
        bytes_in_flight: nxt - una,
        duplicate_acks: reference.tcp.control.duplicate_acks(),
        recovery_high_sequence: reference.recover(),
        ..reference.tcp
    };
    assert_eq!(sender.tcp, tcp, "{case}");
    assert_eq!(sender.timer, reference.timer, "{case}");
    let sack = &sender.sack;
    let mut sacked = Vec::new();
    for octet in (una..nxt).filter(|&octet| reference.is_sacked(octet)) {
        match sacked.last_mut() {
            Some((_, end)) if *end == octet => *end += 1,
            _ => sacked.push((octet, octet + 1)),
        }
    }
    assert_eq!(pairs(&sack.ranges), sacked, "{case}");
    assert_eq!(sack.high_rxt, reference.high_rxt, "{case}");
    assert_eq!(sack.rescue, reference.rescue, "{case}");
    assert_eq!(
        (sack.limited, sack.by_timer, sack.marked),
        (reference.limited, reference.by_timer, reference.marked),
        "{case}"
    );
    if mode(&sender.tcp) != Mode::Ordinary {
        let again = (una..nxt.min(sack.high_rxt)).filter(|&octet| !reference.is_sacked(octet));
        assert_eq!(sack.again, again.count() as u64, "{case}");
    } else {
        assert_eq!(sack.again, 0, "{case}");
    }
}

/// One flow from its first to its last octet. Every reply comes from the receiver.
struct Loop<'a> {
    control: TcpCongestionControl,
    mss: u64,
    total: u64,
    network: Network,
    random: &'a mut Random,
    case: String,
}

impl Loop<'_> {
    fn delay(&mut self) -> u64 {
        let late = self.random.percent(self.network.late);
        self.random.below(if late { 401 } else { 1 })
    }

    fn run(&mut self) -> Seen {
        let mut seen = Seen::default();
        let case = self.case.clone();
        let total = self.total;
        let mut tcp = TcpGenerator::new(total, self.mss, 40, self.control);
        let mut reference = OctetSender::new(tcp);
        let mut first = Vec::new();
        fill(&mut tcp, &mut first);
        let mut sender = Sender {
            tcp,
            sack: SackSender::new(),
            timer: Some(SECOND),
        };
        let mut out = Vec::new();
        reference.fill(&mut out);
        reference.set_timer(0, false, &out);
        assert_eq!(sent(&first), out, "{case}");
        check(&sender, &reference, &case);

        let mut receiver = SackReceiver::new();
        let mut frontier = 0;
        let mut octets = OctetReceiver {
            has: vec![false; total as usize],
            held: Vec::new(),
        };
        // (arrival, order, start, stop, sent) of data, (arrival, order, ACK) of replies.
        let mut data: Vec<(u64, u64, u64, u64, u64)> = Vec::new();
        let mut replies: Vec<(u64, u64, SackAck)> = Vec::new();
        let mut order = 0;
        let mut now = 0;
        while reference.una() < total {
            for (place, &(start, size, _)) in out.iter().enumerate() {
                order += 1;
                if !self.random.percent(self.network.data_loss) {
                    let arrival = now + 100 + 3 * place as u64 + self.delay();
                    data.push((arrival, order, start, start + size, now));
                }
            }
            let next_data = data.iter().map(|d| (d.0, d.1)).min();
            let next_reply = replies.iter().map(|r| (r.0, r.1)).min();
            let next = [next_data, next_reply].into_iter().flatten().min();
            let timer = reference.timer.expect("octets are outstanding");
            out = Vec::new();
            match next {
                Some(next) if next.0 <= timer => {
                    now = next.0;
                    if let Some(place) = data.iter().position(|d| (d.0, d.1) == next) {
                        let (_, _, start, stop, echo) = data.swap_remove(place);
                        receiver.receive(&mut frontier, start, stop);
                        octets.receive(start, stop);
                        assert_eq!(frontier, octets.frontier(), "{case}");
                        assert_eq!(pairs(receiver.held()), octets.held, "{case}");
                        let blocks = receiver.blocks();
                        let fit = octets.held.len().min(4);
                        assert_eq!(block_pairs(&blocks), octets.held[..fit], "{case}");
                        order += 1;
                        if !self.random.percent(self.network.ack_loss) {
                            let reply = SackAck {
                                edge: frontier,
                                echoed_sent_time_ns: echo,
                                ece: self.random.percent(self.network.marks),
                                blocks,
                            };
                            replies.push((now + 100 + self.delay(), order, reply));
                        }
                    } else {
                        let place = replies.iter().position(|r| (r.0, r.1) == next).unwrap();
                        let (_, _, reply) = replies.swap_remove(place);
                        let before = mode(&reference.tcp);
                        out = reference.on_ack(&reply, now);
                        assert_eq!(sender.on_ack_at(reply, now), out, "{case}");
                        let after = mode(&reference.tcp);
                        seen.recoveries +=
                            u64::from(before != Mode::Recovery && after == Mode::Recovery);
                        seen.acks += 1;
                    }
                }
                _ => {
                    now = timer;
                    seen.timeouts += 1;
                    out = reference.on_timeout(now);
                    assert_eq!(sender.on_timeout(now), out, "{case}");
                }
            }
            check(&sender, &reference, &case);
            seen.most_ranges = seen.most_ranges.max(sender.sack.ranges.len());
        }
        seen
    }
}

const CONTROLLERS: [fn(u64) -> TcpCongestionControl; 3] = [
    TcpCongestionControl::reno,
    TcpCongestionControl::cubic,
    TcpCongestionControl::dctcp,
];

/// A larger first window, so that many segments are on their way at once.
fn with_window(mut control: TcpCongestionControl, segments: u64) -> TcpCongestionControl {
    match &mut control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            state.cwnd_bytes = segments * state.mss_bytes;
        }
        TcpCongestionControl::Cubic(state) => state.cwnd_scaled = segments * SEG,
    }
    control
}

#[test]
fn octet_by_octet() {
    let mut random = Random(43);
    let mut all = Seen::default();
    for run in 0..1200 {
        let mss = [4, 1, 5, 7][run % 4];
        let total = (5 + random.below(60)) * mss - random.below(mss);
        let network = Network {
            data_loss: [0, 5, 15, 40][random.below(4) as usize],
            ack_loss: [0, 5, 30][random.below(3) as usize],
            late: [0, 10, 50][random.below(3) as usize],
            marks: [0, 10, 60][random.below(3) as usize],
        };
        let control = CONTROLLERS[random.below(3) as usize](mss);
        let control = with_window(control, 1 + random.below(50));
        let seen = Loop {
            control,
            mss,
            total,
            network,
            random: &mut random,
            case: format!("run {run}, MSS {mss}, {total} octets, {}", control.label()),
        }
        .run();
        // A CUBIC flow sends whole segments only, and each range follows a hole.
        if matches!(control, TcpCongestionControl::Cubic(_)) {
            assert!(seen.most_ranges as u64 <= total.div_ceil(mss) / 2);
        }
        all.acks += seen.acks;
        all.recoveries += seen.recoveries;
        all.timeouts += seen.timeouts;
        all.most_ranges = all.most_ranges.max(seen.most_ranges);
    }
    println!(
        "{} ACKs, {} recoveries, {} timeouts, at most {} ranges",
        all.acks, all.recoveries, all.timeouts, all.most_ranges
    );
    assert!(all.acks > 20_000 && all.recoveries > 1_000 && all.timeouts > 1_000);
    assert!(all.most_ranges >= 12);
}

/// ACKs that no receiver sends: any edge and any blocks, in any order.
#[test]
fn any_acks() {
    let mut random = Random(6675);
    let mut recoveries = 0;
    for run in 0..4000 {
        let mss = 1 + random.below(9);
        let total = 100 + random.below(200);
        let control = CONTROLLERS[random.below(3) as usize](mss);
        let control = with_window(control, 1 + random.below(40));
        let case = format!("run {run}, MSS {mss}, {total} octets, {}", control.label());
        let mut tcp = TcpGenerator::new(total, mss, 40, control);
        let mut reference = OctetSender::new(tcp);
        let mut first = Vec::new();
        fill(&mut tcp, &mut first);
        reference.fill(&mut Vec::new());
        reference.set_timer(0, false, &Vec::new());
        let mut sender = Sender {
            tcp,
            sack: SackSender::new(),
            timer: Some(SECOND),
        };
        check(&sender, &reference, &case);
        let mut now = 0;
        for _ in 0..40 {
            now += 10;
            let (una, nxt) = (reference.una(), reference.nxt());
            if una == nxt {
                break;
            }
            if random.percent(5) {
                now = reference.timer.unwrap();
                assert_eq!(sender.on_timeout(now), reference.on_timeout(now), "{case}");
                check(&sender, &reference, &case);
                continue;
            }
            let mut blocks = SackBlocks::default();
            for _ in 0..random.below(5) {
                let start = una.saturating_sub(3) + random.below(nxt - una + 6);
                let end = start + random.below(3 * mss);
                blocks.ranges[blocks.count] = range(start, end);
                blocks.count += 1;
            }
            let edge = if random.percent(70) {
                una
            } else {
                una.saturating_sub(2) + random.below(2 * mss + 3)
            };
            let reply = SackAck {
                edge,
                echoed_sent_time_ns: now - 9,
                ece: random.percent(30),
                blocks,
            };
            let before = mode(&reference.tcp);
            assert_eq!(
                sender.on_ack_at(reply, now),
                reference.on_ack(&reply, now),
                "{case}"
            );
            check(&sender, &reference, &case);
            let after = mode(&reference.tcp);
            recoveries += u64::from(before != Mode::Recovery && after == Mode::Recovery);
        }
    }
    assert!(recoveries > 2_000, "{recoveries}");
}
