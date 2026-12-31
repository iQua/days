//! The TCP sender around BBR, written from `proofs/Proof/Sack/Spec.lean` with plain lists: the
//! octets, the scoreboard, the recovery and the timer. BBR's own state is not here.

pub type N = u128;
pub type Range = (N, N);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Ordinary,
    Recovery,
    AfterTimeout,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Segment {
    pub start: N,
    pub size: N,
    pub again: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Tcp {
    pub smss: N,
    pub total: N,
    pub una: N,
    pub nxt: N,
    pub sacked: Vec<Range>,
    pub high_rxt: N,
    pub rescue: N,
    pub in_recovery: bool,
    pub recover: N,
    pub srtt: N,
    pub rttvar: N,
    pub rto: N,
    pub timer: Option<N>,
}

const SECOND: N = 1_000_000_000;

/// The octets at and beyond `una`.
pub fn beyond(una: N, ranges: &[Range]) -> Vec<Range> {
    ranges
        .iter()
        .filter(|r| una < r.1)
        .map(|r| (r.0.max(una), r.1))
        .collect()
}

pub fn octets(ranges: &[Range]) -> N {
    ranges.iter().map(|r| r.1 - r.0).sum()
}

/// `[start, stop)` joined with each range that it touches.
fn joined(start: N, stop: N, ranges: &[Range]) -> Range {
    ranges
        .iter()
        .filter(|r| r.0 <= stop && start <= r.1)
        .fold((start, stop), |j, r| (j.0.min(r.0), j.1.max(r.1)))
}

/// Update (): the scoreboard after an ACK.
pub fn update(una: N, nxt: N, ranges: &[Range], blocks: &[Range]) -> Vec<Range> {
    let mut board = beyond(una, ranges);
    for block in blocks {
        let (start, stop) = (block.0.max(una), block.1.min(nxt));
        if start < stop {
            let mut next: Vec<Range> = board.iter().copied().filter(|r| r.1 < start).collect();
            next.push(joined(start, stop, &board));
            next.extend(board.iter().copied().filter(|r| stop < r.0));
            board = next;
        }
    }
    board
}

pub fn holes(nxt: N, from: N, ranges: &[Range]) -> Vec<Range> {
    let mut holes = Vec::new();
    let mut at = from;
    for range in ranges {
        if at < range.0 {
            holes.push((at, range.0));
        }
        at = range.1;
    }
    if at < nxt {
        holes.push((at, nxt));
    }
    holes
}

/// IsLost ().
pub fn is_lost(smss: N, ranges: &[Range], octet: N) -> bool {
    let above: Vec<_> = ranges.iter().filter(|r| octet + 1 < r.1).collect();
    above.len() >= 3 || above.iter().map(|r| r.1 - r.0.max(octet + 1)).sum::<N>() > 2 * smss
}

impl Tcp {
    pub fn new(smss: N, total: N) -> Self {
        Self {
            smss,
            total,
            una: 0,
            nxt: 0,
            sacked: Vec::new(),
            high_rxt: 0,
            rescue: 0,
            in_recovery: false,
            recover: 0,
            srtt: 0,
            rttvar: 0,
            rto: SECOND,
            timer: None,
        }
    }

    pub fn mode(&self) -> Mode {
        if self.in_recovery {
            Mode::Recovery
        } else if self.una < self.recover {
            Mode::AfterTimeout
        } else {
            Mode::Ordinary
        }
    }

    fn unsacked(&self, start: N) -> Option<Range> {
        holes(self.nxt, self.una, &self.sacked)
            .into_iter()
            .find(|h| start < h.1)
            .map(|h| (h.0.max(start), h.1))
    }

    fn up_to(&self, hole: Range) -> Range {
        (hole.0, (hole.0 + self.smss).min(hole.1))
    }

    fn resend(&self, range: Range) -> (Self, Segment) {
        let mut next = self.clone();
        next.high_rxt = range.1;
        let segment = Segment {
            start: range.0,
            size: range.1 - range.0,
            again: true,
        };
        (next, segment)
    }

    fn send_new(&self) -> Option<(Self, Segment)> {
        (self.nxt < self.total).then(|| {
            let mut next = self.clone();
            next.nxt = (self.nxt + self.smss).min(self.total);
            let segment = Segment {
                start: self.nxt,
                size: next.nxt - self.nxt,
                again: false,
            };
            (next, segment)
        })
    }

    /// NextSeg ().
    fn next_seg(&self) -> Option<(Self, Segment)> {
        let highest = self.sacked.last().map_or(0, |r| r.1);
        let candidate = self.unsacked(self.high_rxt).filter(|h| h.0 < highest);
        if let Some(hole) = candidate.filter(|h| is_lost(self.smss, &self.sacked, h.0)) {
            return Some(self.resend(self.up_to(hole)));
        }
        if let Some(new) = self.send_new() {
            return Some(new);
        }
        if let Some(hole) = candidate {
            return Some(self.resend(self.up_to(hole)));
        }
        if self.rescue >= self.una {
            return None;
        }
        let hole = holes(self.nxt, self.una, &self.sacked).last().copied()?;
        let start = hole.0.max(hole.1.saturating_sub(self.smss));
        let mut next = self.clone();
        next.rescue = self.recover;
        let segment = Segment {
            start,
            size: hole.1 - start,
            again: true,
        };
        Some((next, segment))
    }

    fn next_hole(&self) -> Option<(Self, Segment)> {
        match self.unsacked(self.high_rxt) {
            Some(hole) if hole.0 < self.recover => {
                Some(self.resend(self.up_to((hole.0, hole.1.min(self.recover)))))
            }
            _ => self.send_new(),
        }
    }

    /// The segment that the mode of the sender chooses, before it is made a whole packet.
    pub fn next(&self) -> Option<(Self, Segment)> {
        match self.mode() {
            Mode::Recovery => self.next_seg(),
            Mode::AfterTimeout => self.next_hole(),
            Mode::Ordinary => self.send_new(),
        }
    }

    /// The RTT sample and the timeout that follows from it.
    pub fn estimate(&mut self, sample: N) {
        if self.srtt == 0 {
            (self.srtt, self.rttvar) = (sample, sample / 2);
        } else {
            let distance = self.srtt.abs_diff(sample);
            self.rttvar = (3 * self.rttvar + distance) / 4;
            self.srtt = (7 * self.srtt + sample) / 8;
        }
        let rto = self.srtt + (4 * self.rttvar).max(SECOND / 1000);
        self.rto = rto.clamp(SECOND, 60 * SECOND);
    }

    pub fn back_off(&mut self) {
        self.rto = (2 * self.rto).min(60 * SECOND);
    }

    pub fn enter_recovery(&mut self) {
        let hole = self.unsacked(self.una).unwrap_or((self.una, self.nxt));
        self.rescue = self.up_to(hole).1;
        self.high_rxt = self.una;
        self.in_recovery = true;
        self.recover = self.nxt;
    }

    pub fn set_timer(&mut self, now: N, restart: bool, sent: &[Segment]) {
        self.timer = if self.nxt <= self.una {
            None
        } else if restart || self.timer.is_none() || sent.iter().any(|g| g.start == self.una) {
            Some(now + self.rto)
        } else {
            self.timer
        };
    }
}

/// The receiver of RFC 2018: its frontier, and the blocks beyond it, the most recent first.
#[derive(Clone, Debug, Default)]
pub struct Receiver {
    pub frontier: N,
    pub held: Vec<Range>,
}

impl Receiver {
    pub fn receive(&mut self, start: N, stop: N) {
        if stop <= start || stop <= self.frontier {
            return;
        }
        let whole = joined(start, stop, &self.held);
        self.held.retain(|r| r.0 > stop || start > r.1);
        if start <= self.frontier {
            self.frontier = whole.1;
        } else {
            self.held.insert(0, whole);
        }
    }

    pub fn blocks(&self) -> Vec<Range> {
        self.held.iter().take(4).copied().collect()
    }
}
