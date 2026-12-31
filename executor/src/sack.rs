//! TCP loss recovery with selective acknowledgements: RFC 2018 and RFC 6675.
//!
//! `proofs/Proof/Sack/Spec.lean` states the rules and their differences from the RFCs.
//! This module holds the receiver's blocks, the sender's scoreboard and the sender's
//! steps on an ACK and on a timeout. Growth, cuts and the RTT estimate stay in `tcp.rs`.
//!
//! All offsets are octets, and each variable is the exclusive end of what the RFC names:
//! `high_rxt` is HighRxt + 1, `rescue` is RescueRxt + 1.
//!
//! **Cost.** Three ranges above an octet make it lost, so IsLost and the first part of
//! SetPipe look at the top three ranges only. The second part, the octets that were sent
//! again, is a counter. Finding a range is a binary search. Inserting or removing one moves
//! the shorter side of the ring: data that arrives in order works at the top, and
//! retransmissions that fill the holes in order work at the bottom. A flow without loss
//! holds no memory and does one test.
//!
//! **Memory.** A hole lies before each range. So a flow of whole segments (CUBIC) has at most
//! one range for two of its segments. Reno and DCTCP can send short segments: then the limit
//! is one range for two outstanding octets. Nothing is dropped: the ring grows. A device with
//! a fixed number of cells must stop with an error when they are full.

// The proof extraction has no model of `?` on an `Option`.
#![allow(clippy::question_mark)]

pub mod bbr;
mod ring;
#[cfg(test)]
mod tests;

pub use ring::RangeRing;

use crate::tcp::{TcpCongestionControl, TcpPhase, update_rto_ns};
use crate::{TcpGenerator, tcp};

/// RFC 6675 §2.
pub const DUP_THRESH: u64 = 3;

/// RFC 2018 §3: the 40 bytes of options hold four blocks.
pub const MAX_BLOCKS: usize = 4;

/// The octets from `start` to `end - 1`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Range {
    pub start: u64,
    pub end: u64,
}

/// The blocks of one ACK, the most recent first.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SackBlocks {
    pub count: usize,
    pub ranges: [Range; MAX_BLOCKS],
}

/// Bytes of the option on the wire: `8n + 2`, filled up to 32-bit words. No block, no option.
pub const fn option_bytes(blocks: u64) -> u64 {
    if blocks == 0 { 0 } else { 8 * blocks + 4 }
}

/// The blocks that the receiver holds beyond its frontier (RCV.NXT).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SackReceiver {
    /// Ascending, to find what a segment touches.
    pub(crate) sorted: RangeRing,
    /// The same ranges, the one that was reported first most recently at the front.
    pub(crate) recent: RangeRing,
}

impl SackReceiver {
    pub const fn new() -> Self {
        Self {
            sorted: RangeRing::new(),
            recent: RangeRing::new(),
        }
    }

    /// The segment `[start, stop)` arrives.
    pub fn receive(&mut self, frontier: &mut u64, start: u64, stop: u64) {
        if stop <= start || stop <= *frontier {
            return;
        }
        if self.sorted.is_empty() && start <= *frontier {
            *frontier = stop;
            return;
        }
        self.join(frontier, start, stop);
    }

    /// Join the segment with the blocks that it touches.
    fn join(&mut self, frontier: &mut u64, start: u64, stop: u64) {
        let first = self.sorted.first_ending_at(start);
        let touched = self.sorted.absorb(first, start, stop, 0);
        let next = touched.next;
        let mut index = first;
        while index < next {
            let range = self.sorted.get(index);
            let place = position(&self.recent, range.start);
            self.recent.remove(place, 1);
            index += 1;
        }
        if start <= *frontier {
            *frontier = touched.joined.end;
            self.sorted.remove(first, next - first);
        } else {
            self.sorted.replace(first, next, touched.joined);
            self.recent.insert(0, touched.joined);
        }
    }

    /// As many blocks as fit into the option.
    pub fn blocks(&self) -> SackBlocks {
        let mut blocks = SackBlocks::default();
        while blocks.count < MAX_BLOCKS && blocks.count < self.recent.len() {
            blocks.ranges[blocks.count] = self.recent.get(blocks.count);
            blocks.count += 1;
        }
        blocks
    }

    /// The held blocks, the most recent first.
    pub fn held(&self) -> &RangeRing {
        &self.recent
    }
}

/// Where the range that begins at `start` is in `ring`. New data joins a recent block, and a
/// retransmission usually one of the oldest, so the search goes on from both ends.
fn position(ring: &RangeRing, start: u64) -> usize {
    let mut front = 0;
    let mut back = ring.len();
    while front < back {
        if ring.get(front).start == start {
            return front;
        }
        back -= 1;
        if ring.get(back).start == start {
            return back;
        }
        front += 1;
    }
    front
}

/// An ACK as the sender reads it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SackAck {
    pub edge: u64,
    pub echoed_sent_time_ns: u64,
    pub ece: bool,
    pub blocks: SackBlocks,
}

/// A segment to send. `again` says that all its octets were sent before.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Segment {
    pub start: u64,
    pub size: u64,
    pub again: bool,
}

/// What the retransmission timer does (RFC 6298 §5).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimerAction {
    /// Nothing is outstanding.
    Stop,
    /// It starts, or starts again, for the present timeout.
    Restart,
    /// A timer that runs is left alone. If none runs, it starts.
    Keep,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Ordinary,
    /// The loss recovery of RFC 6675 §5.
    Recovery,
    /// From a timeout until its recovery point is acknowledged (§5.1).
    AfterTimeout,
}

/// Which segment comes next.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Next {
    /// NextSeg () of RFC 6675 §4.
    Recovery,
    /// The holes below the recovery point, then new data.
    AfterTimeout,
    /// Only new data, and it is counted.
    Limited,
}

/// What a sender keeps beside `TcpGenerator` if it uses selective acknowledgements.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SackSender {
    /// The scoreboard: the SACKed octets between SND.UNA and SND.NXT.
    pub ranges: RangeRing,
    /// Octets from SND.UNA to `high_rxt` that are not SACKed. All were sent again.
    pub again: u64,
    pub high_rxt: u64,
    pub rescue: u64,
    /// Octets that Limited Transmit sent since the last ACK of new octets.
    pub limited: u64,
    /// The end of the last segment that the timer sent again.
    pub by_timer: u64,
    /// SND.NXT at the last cut of DCTCP at marks.
    pub marked: u64,
}

impl SackSender {
    pub const fn new() -> Self {
        Self {
            ranges: RangeRing::new(),
            again: 0,
            high_rxt: 0,
            rescue: 0,
            limited: 0,
            by_timer: 0,
            marked: 0,
        }
    }

    /// Update (): SND.UNA moves from `old` to `una`, and the octets of the blocks are marked.
    /// Whether one of them was neither acknowledged nor SACKed before.
    fn update(&mut self, old: u64, una: u64, nxt: u64, blocks: &SackBlocks) -> bool {
        if old < una {
            let gone = self.ranges.drop_below(old, una, self.high_rxt);
            self.again = self.again.saturating_sub(gone);
        }
        let mut fresh = false;
        let mut index = 0;
        while index < blocks.count && index < MAX_BLOCKS {
            let block = blocks.ranges[index];
            let new = self.mark_part(block, una, nxt);
            fresh = fresh || new;
            index += 1;
        }
        fresh
    }

    /// Mark the octets of `block` between `una` and `nxt`.
    fn mark_part(&mut self, block: Range, una: u64, nxt: u64) -> bool {
        let start = block.start.max(una);
        let stop = block.end.min(nxt);
        if stop <= start {
            return false;
        }
        self.mark(start, stop)
    }

    /// Mark the octets `[start, stop)`. Whether one of them was not marked before.
    fn mark(&mut self, start: u64, stop: u64) -> bool {
        let first = self.ranges.first_ending_at(start);
        if self.ranges.covers(first, start, stop) {
            return false;
        }
        let touched = self.ranges.absorb(first, start, stop, self.high_rxt);
        self.again = self.again.saturating_sub(touched.fresh);
        self.ranges.replace(first, touched.next, touched.joined);
        true
    }

    /// IsLost (): three SACKed sequences above `octet`, or more than two segments.
    fn is_lost(&self, octet: u64, mss: u64) -> bool {
        let mut index = self.ranges.len();
        let mut sequences = 0;
        let mut octets = 0;
        while index > 0 {
            let range = self.ranges.get(index - 1);
            if range.end <= octet + 1 {
                return false;
            }
            sequences += 1;
            octets += range.end - range.start.max(octet + 1);
            if enough(sequences, octets, mss) {
                return true;
            }
            index -= 1;
        }
        false
    }

    /// The first part of SetPipe (): octets that are not SACKed, not lost, and at or beyond
    /// `presumed`. All holes below the first one that is lost are lost too.
    fn in_flight(&self, una: u64, nxt: u64, mss: u64, presumed: u64) -> u64 {
        let mut index = self.ranges.len();
        let mut upper = nxt;
        let mut sequences = 0;
        let mut octets = 0;
        let mut pipe = 0;
        while index > 0 {
            let range = self.ranges.get(index - 1);
            pipe += upper.saturating_sub(range.end.max(presumed));
            sequences += 1;
            octets += range.end - range.start;
            if enough(sequences, octets, mss) {
                return pipe;
            }
            upper = range.start;
            index -= 1;
        }
        pipe + upper.saturating_sub(una.max(presumed))
    }

    /// The first octet at or beyond `from` that is not SACKed, and the end of its hole.
    fn hole_from(&self, from: u64, nxt: u64) -> Option<Range> {
        if nxt <= from {
            return None;
        }
        let mut start = from;
        let mut index = self.ranges.first_ending_at(from + 1);
        if index < self.ranges.len() {
            let range = self.ranges.get(index);
            if range.start <= from {
                start = range.end;
                index += 1;
            }
        }
        let end = if index < self.ranges.len() {
            self.ranges.get(index).start
        } else {
            nxt
        };
        if start < end {
            Some(Range { start, end })
        } else {
            None
        }
    }

    /// The highest hole.
    fn last_hole(&self, una: u64, nxt: u64) -> Option<Range> {
        let count = self.ranges.len();
        let mut hole = Range {
            start: una,
            end: nxt,
        };
        if count > 0 {
            let last = self.ranges.get(count - 1);
            if last.end < nxt {
                hole.start = last.end;
            } else {
                hole.end = last.start;
                if count > 1 {
                    hole.start = self.ranges.get(count - 2).end;
                }
            }
        }
        if hole.start < hole.end {
            Some(hole)
        } else {
            None
        }
    }

    /// Send up to one segment from the start of `hole` once more.
    fn resend(&mut self, hole: Range, mss: u64) -> Segment {
        let size = mss.min(hole.end - hole.start);
        self.high_rxt = hole.start + size;
        self.again += size;
        Segment {
            start: hole.start,
            size,
            again: true,
        }
    }

    /// The octet of which rules 1 and 3 of NextSeg () speak, and the end of its hole: the first
    /// one beyond HighRxt that is not SACKed, if it is below the highest that is.
    fn candidate(&self, una: u64, nxt: u64) -> Option<Range> {
        let count = self.ranges.len();
        if count == 0 {
            return None;
        }
        let highest = self.ranges.get(count - 1).end;
        match self.hole_from(self.high_rxt.max(una), nxt) {
            Some(hole) if hole.start < highest => Some(hole),
            _ => None,
        }
    }

    /// Rule 4: once in a recovery, the last segment of the highest hole. HighRxt stays.
    fn rescue_tail(&mut self, una: u64, nxt: u64, mss: u64, recover: u64) -> Option<Segment> {
        if una <= self.rescue {
            return None;
        }
        let Some(hole) = self.last_hole(una, nxt) else {
            return None;
        };
        self.rescue = recover;
        let size = mss.min(hole.end - hole.start);
        Some(Segment {
            start: hole.end - size,
            size,
            again: true,
        })
    }

    /// NextSeg () with the effects of steps (C.2) and (C.3).
    fn next_in_recovery(&mut self, sender: &mut TcpGenerator, recover: u64) -> Option<Segment> {
        let mss = sender.mss_bytes;
        let una = sender.highest_ack;
        let nxt = sender.next_sequence;
        let candidate = self.candidate(una, nxt);
        if let Some(hole) = candidate {
            if self.is_lost(hole.start, mss) {
                return Some(self.resend(hole, mss));
            }
        }
        match send_new(sender) {
            Some(segment) => Some(segment),
            None => match candidate {
                Some(hole) => Some(self.resend(hole, mss)),
                None => self.rescue_tail(una, nxt, mss, recover),
            },
        }
    }

    /// After a timeout: the holes below the recovery point, each octet once, then new data.
    fn next_after_timeout(&mut self, sender: &mut TcpGenerator, recover: u64) -> Option<Segment> {
        let from = self.high_rxt.max(sender.highest_ack);
        if let Some(hole) = self.hole_from(from, sender.next_sequence) {
            if hole.start < recover {
                let hole = Range {
                    start: hole.start,
                    end: hole.end.min(recover),
                };
                return Some(self.resend(hole, sender.mss_bytes));
            }
        }
        send_new(sender)
    }

    fn next_limited(&mut self, sender: &mut TcpGenerator) -> Option<Segment> {
        let Some(segment) = send_new(sender) else {
            return None;
        };
        self.limited += segment.size;
        Some(segment)
    }

    /// Steps (C.1) to (C.5) and (3.3): send while pipe leaves room for a whole segment.
    fn transmit(
        &mut self,
        sender: &mut TcpGenerator,
        next: Next,
        recover: u64,
        out: &mut Vec<Segment>,
    ) {
        let mss = sender.mss_bytes;
        let window = sender.control.cwnd_bytes(mss);
        let (presumed, resent) = match next {
            Next::Recovery => (0, self.again),
            Next::AfterTimeout => (recover, self.again),
            Next::Limited => (0, 0),
        };
        let mut pipe = self
            .in_flight(sender.highest_ack, sender.next_sequence, mss, presumed)
            .saturating_add(resent);
        while mss <= window && pipe <= window - mss {
            let segment = match next {
                Next::Recovery => self.next_in_recovery(sender, recover),
                Next::AfterTimeout => self.next_after_timeout(sender, recover),
                Next::Limited => self.next_limited(sender),
            };
            let Some(segment) = segment else {
                break;
            };
            pipe += segment.size;
            out.push(segment);
        }
    }

    /// Steps (1) and (2).
    fn finds_loss(&self, sender: &TcpGenerator) -> bool {
        sender.control.duplicate_acks() >= DUP_THRESH
            || self.is_lost(sender.highest_ack, sender.mss_bytes)
    }

    /// Step (4): cut the window, send the first missing segment whatever pipe is, and go on
    /// with step (C). FlightSize leaves out what Limited Transmit sent. More than a window can be
    /// outstanding after a recovery, and the cut starts from no more than that (RFC 5681 §4.3).
    fn enter(&mut self, sender: &mut TcpGenerator, out: &mut Vec<Segment>) {
        let una = sender.highest_ack;
        let nxt = sender.next_sequence;
        let flight = (nxt - una).saturating_sub(self.limited);
        let flight = flight.min(sender.control.cwnd_bytes(sender.mss_bytes));
        enter_recovery(&mut sender.control, flight, nxt, una < self.marked);
        let hole = self.hole_from(una, nxt);
        self.again = 0;
        let first = match hole {
            Some(hole) => self.resend(hole, sender.mss_bytes),
            None => {
                // Blocks that a receiver cannot send: they cover everything.
                let segment = self.resend(
                    Range {
                        start: una,
                        end: nxt,
                    },
                    sender.mss_bytes,
                );
                self.again = 0;
                segment
            }
        };
        self.rescue = self.high_rxt;
        out.push(first);
        self.transmit(sender, Next::Recovery, nxt, out);
    }
}

/// More than two segments, or three sequences.
fn enough(sequences: u64, octets: u64, mss: u64) -> bool {
    sequences >= DUP_THRESH || (octets > mss && octets - mss > mss)
}

/// The next segment of data that was not sent yet.
fn send_new(sender: &mut TcpGenerator) -> Option<Segment> {
    if sender.next_sequence >= sender.total_bytes {
        return None;
    }
    let start = sender.next_sequence;
    let size = sender.mss_bytes.min(sender.total_bytes - start);
    sender.next_sequence = start + size;
    Some(Segment {
        start,
        size,
        again: false,
    })
}

/// Outside a recovery: new data while FlightSize is below cwnd (RFC 5681 §2). CUBIC waits for
/// the room of a whole segment.
pub fn fill(sender: &mut TcpGenerator, out: &mut Vec<Segment>) {
    let mss = sender.mss_bytes;
    let cubic = matches!(sender.control, TcpCongestionControl::Cubic(_));
    let flight = sender.next_sequence - sender.highest_ack;
    let mut room = sender.control.cwnd_bytes(mss).saturating_sub(flight);
    while room > 0 && sender.next_sequence < sender.total_bytes {
        let start = sender.next_sequence;
        let whole = mss.min(sender.total_bytes - start);
        if cubic && room < whole {
            break;
        }
        let size = whole.min(room);
        sender.next_sequence = start + size;
        room -= size;
        out.push(Segment {
            start,
            size,
            again: false,
        });
    }
    sender.bytes_in_flight = sender.next_sequence - sender.highest_ack;
}

pub fn mode(sender: &TcpGenerator) -> Mode {
    if matches!(sender.control.phase(), TcpPhase::FastRecovery) {
        Mode::Recovery
    } else if sender.highest_ack < sender.control.recovery_high_sequence() {
        Mode::AfterTimeout
    } else {
        Mode::Ordinary
    }
}

/// An ACK arrives (RFC 6675 §5). The segments go to the end of `out`.
pub fn on_ack(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    ack: &SackAck,
    now_ns: u64,
    out: &mut Vec<Segment>,
) -> TimerAction {
    let first = out.len();
    let old = sender.highest_ack;
    let edge = ack.edge.min(sender.next_sequence);
    let advanced = old < edge;
    let before = mode(sender);
    let recover = sender.control.recovery_high_sequence();
    if advanced {
        advance(sender, board, before, recover, ack, edge, now_ns);
    }
    let una = sender.highest_ack;
    // The only work of a flow without loss.
    let quiet = ack.blocks.count == 0 && board.ranges.is_empty() && board.again == 0;
    let fresh = !quiet && board.update(old, una, sender.next_sequence, &ack.blocks);
    if matches!(before, Mode::Recovery) {
        if una < recover {
            board.transmit(sender, Next::Recovery, recover, out);
        } else {
            board.again = 0;
            fill(sender, out);
        }
    } else {
        outside_a_recovery(sender, board, advanced, fresh, out);
    }
    settle(sender);
    if sender.next_sequence <= una {
        TimerAction::Stop
    } else if advanced || sends(out, first, una) {
        TimerAction::Restart
    } else {
        TimerAction::Keep
    }
}

/// An ACK that did not find the sender in a recovery is a duplicate if it reports `fresh`
/// octets: steps (1) to (3). After a timeout no recovery can start, and the holes are filled.
fn outside_a_recovery(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    advanced: bool,
    fresh: bool,
    out: &mut Vec<Segment>,
) {
    if fresh {
        count_duplicate(&mut sender.control);
    }
    let recover = sender.control.recovery_high_sequence();
    if matches!(mode(sender), Mode::AfterTimeout) {
        board.transmit(sender, Next::AfterTimeout, recover, out);
        return;
    }
    if fresh && board.finds_loss(sender) {
        board.enter(sender, out);
        return;
    }
    if advanced {
        fill(sender, out);
    }
    if fresh {
        board.transmit(sender, Next::Limited, recover, out);
    }
}

/// The timer expires (RFC 6675 §5.1, RFC 2018 §5, RFC 6298 (5.4) to (5.6)). The caller has
/// matched the event with the timer that runs, and starts the next one.
pub fn on_timeout(sender: &mut TcpGenerator, board: &mut SackSender) -> Segment {
    let una = sender.highest_ack;
    let nxt = sender.next_sequence;
    let ordinary = matches!(mode(sender), Mode::Ordinary);
    // The shared rule recovers SND.UNA from the whole flight before bounding the cut.
    let flight = nxt - una;
    let threshold = if una < board.by_timer {
        Threshold::Hold
    } else if ordinary {
        Threshold::Set
    } else {
        Threshold::Lower
    };
    expire(&mut sender.control, flight, nxt, threshold);
    board.ranges.clear();
    board.limited = 0;
    board.again = 0;
    let hole = Range {
        start: una,
        end: nxt,
    };
    let segment = board.resend(hole, sender.mss_bytes);
    board.by_timer = board.high_rxt;
    sender.rto_ns = sender
        .rto_ns
        .saturating_add(sender.rto_ns)
        .min(tcp::MAX_RTO_NS);
    settle(sender);
    segment
}

/// Whether one of the segments from `first` on starts at `una`.
fn sends(out: &[Segment], first: usize, una: u64) -> bool {
    let mut index = first;
    while index < out.len() {
        if out[index].start == una {
            return true;
        }
        index += 1;
    }
    false
}

/// `TcpGenerator` repeats some values of the controller.
fn settle(sender: &mut TcpGenerator) {
    sender.bytes_in_flight = sender.next_sequence - sender.highest_ack;
    sender.duplicate_acks = sender.control.duplicate_acks();
    sender.recovery_high_sequence = sender.control.recovery_high_sequence();
}

/// What an ACK of new octets does before anything is sent.
fn advance(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    before: Mode,
    recover: u64,
    ack: &SackAck,
    edge: u64,
    now_ns: u64,
) {
    let bytes = edge - sender.highest_ack;
    let flight = sender.next_sequence - sender.highest_ack;
    let sample = now_ns.saturating_sub(ack.echoed_sent_time_ns).max(1);
    sender.rto_ns = update_rto_ns(&mut sender.srtt_ns, &mut sender.rtt_var_ns, sample);
    if cuts_at_marks(&sender.control, bytes, edge, ack.ece) {
        board.marked = sender.next_sequence;
    }
    let window = own_window(&sender.control);
    sender
        .control
        .on_ack(bytes, now_ns, sample, flight, edge, ack.ece);
    if matches!(before, Mode::Recovery) && edge < recover {
        set_window(&mut sender.control, window);
    }
    sender.highest_ack = edge;
    board.limited = 0;
}

// What the controller does for this recovery. `tcp.rs` inflates the window at the start of a
// recovery and deflates it at a partial ACK. With pipe, the window stays at the threshold.

/// The window in the unit of the controller.
fn own_window(control: &TcpCongestionControl) -> u64 {
    match control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            state.cwnd_bytes
        }
        TcpCongestionControl::Cubic(state) => state.cwnd_scaled,
    }
}

fn set_window(control: &mut TcpCongestionControl, window: u64) {
    match control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            state.cwnd_bytes = window;
        }
        TcpCongestionControl::Cubic(state) => state.cwnd_scaled = window,
    }
}

/// The threshold in the unit of the controller.
fn own_threshold(control: &TcpCongestionControl) -> u64 {
    match control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            state.ssthresh_bytes
        }
        TcpCongestionControl::Cubic(state) => state.ssthresh_scaled,
    }
}

fn set_threshold(control: &mut TcpCongestionControl, threshold: u64) {
    match control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            state.ssthresh_bytes = threshold;
        }
        TcpCongestionControl::Cubic(state) => state.ssthresh_scaled = threshold,
    }
}

fn count_duplicate(control: &mut TcpCongestionControl) {
    match control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            state.duplicate_acks = state.duplicate_acks.saturating_add(1);
        }
        TcpCongestionControl::Cubic(state) => {
            state.duplicate_acks = state.duplicate_acks.saturating_add(1);
        }
    }
}

/// Steps (4.1) and (4.2). If DCTCP already `cut` this window of data at marks, the window and
/// the threshold stay (RFC 8257 §3.5).
fn enter_recovery(control: &mut TcpCongestionControl, flight: u64, high: u64, cut: bool) {
    if let TcpCongestionControl::Dctcp(state, _) = control {
        if cut {
            state.phase = TcpPhase::FastRecovery;
            state.ca_credit = 0;
            state.recovery_high_sequence = high;
            return;
        }
    }
    control.on_fast_retransmit(flight, 0);
    let window = own_threshold(control);
    let window = match control {
        TcpCongestionControl::Cubic(_) => window.min(tcp::CUBIC_MAX_WINDOW_SCALED),
        _ => window,
    };
    set_window(control, window);
    control.set_recovery_high_sequence(high);
}

/// Whether the controller answers this ACK with a cut at marks.
fn cuts_at_marks(control: &TcpCongestionControl, bytes: u64, edge: u64, ece: bool) -> bool {
    match control {
        TcpCongestionControl::Dctcp(state, window) => {
            window.window_end < edge
                && (window.bytes_marked > 0 || (ece && bytes > 0))
                && state.recovery_high_sequence == 0
                && !matches!(state.phase, TcpPhase::FastRecovery)
        }
        _ => false,
    }
}

/// How a timeout changes the slow start threshold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Threshold {
    /// To the value of the controller.
    Set,
    /// To the value of the controller, but never up.
    Lower,
    /// Not at all: the timer already sent this segment again.
    Hold,
}

// SACK never inflates cwnd. End recovery without deflating to ssthresh, which can be
// smaller after DCTCP grew following a cut at marks. Keep slow start at repeated expiry.
fn leave_recovery(control: &mut TcpCongestionControl) {
    let phase = match control {
        TcpCongestionControl::Reno(s) | TcpCongestionControl::Dctcp(s, _) => &mut s.phase,
        TcpCongestionControl::Cubic(s) => &mut s.phase,
    };
    if matches!(*phase, TcpPhase::FastRecovery) {
        *phase = TcpPhase::CongestionAvoidance;
    }
}

fn expire(control: &mut TcpCongestionControl, flight: u64, high: u64, threshold: Threshold) {
    let present = own_threshold(control);
    leave_recovery(control);
    control.on_timeout(flight, 0, high);
    control.set_recovery_high_sequence(high);
    let new = own_threshold(control);
    let chosen = match threshold {
        Threshold::Set => new,
        Threshold::Lower => present.min(new),
        Threshold::Hold => present,
    };
    set_threshold(control, chosen);
}
