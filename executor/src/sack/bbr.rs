//! The TCP sender of BBR version 3 (R44) on the scoreboard of RFC 6675.
//!
//! `proofs/Proof/Bbr/Spec.lean` states its steps: `begin`, `onAck`, `onTimeout`, `onTick`. The
//! scoreboard and NextSeg () are those of the parent module. What differs: nothing leaves at once
//! when a recovery starts or the timer expires, one packet leaves for each event, the window counts
//! BBR's own octets in flight, and a packet waits for its time.
//!
//! The window, the phase of the recovery and its end are those of the Reno record in
//! `TcpGenerator`. Only BBR sets the window.

use super::*;
use crate::PayloadId;
use crate::bbr::{Bbr, Flow, Packet, Packets, Sample, initial_cwnd, whole_packet};

/// What a sender with BBR keeps beside `TcpGenerator` and [`SackSender`].
#[derive(Clone)]
pub struct BbrSender {
    /// The seed of the scenario and the key of the flow, for the random waits between two probes.
    pub seed: u64,
    pub key: u64,
    /// The RTT that is known before the first packet.
    pub initial_rtt_ns: Option<u64>,
    /// The token of the event at the time of the next departure.
    pub token: PayloadId,
    /// The time of the last such event, or 0. It never moves back, so at most one event is still
    /// to come, and an earlier one finds nothing to do.
    pub armed_ns: u64,
    pub state: Bbr,
    /// The packets `first..end` begin between SND.UNA and SND.NXT. Only their records count.
    pub first: u64,
    pub end: u64,
    pub packets: Packets,
}

impl BbrSender {
    /// A flow that has not started, with packets of `smss` octets.
    pub fn new(
        seed: u64,
        key: u64,
        smss: u64,
        initial_rtt_ns: Option<u64>,
        token: PayloadId,
    ) -> Self {
        Self {
            seed,
            key,
            initial_rtt_ns,
            token,
            armed_ns: 0,
            state: Bbr::new(smss, initial_rtt_ns, 0),
            first: 0,
            end: 0,
            packets: Packets::new(),
        }
    }

    /// The records of the packets `first..end`.
    pub fn records(&self) -> Vec<Packet> {
        let mut records = Vec::new();
        let mut index = self.first;
        while index < self.end {
            records.push(self.packets.get(index));
            index += 1;
        }
        records
    }
}

impl PartialEq for BbrSender {
    fn eq(&self, other: &Self) -> bool {
        self.seed == other.seed
            && self.key == other.key
            && self.initial_rtt_ns == other.initial_rtt_ns
            && self.token == other.token
            && self.armed_ns == other.armed_ns
            && self.state == other.state
            && self.first == other.first
            && self.end == other.end
            && self.records() == other.records()
    }
}

impl Eq for BbrSender {}

/// The places for records that nobody reads any more are not part of the state.
impl std::fmt::Debug for BbrSender {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BbrSender")
            .field("seed", &self.seed)
            .field("key", &self.key)
            .field("initial_rtt_ns", &self.initial_rtt_ns)
            .field("token", &self.token)
            .field("armed_ns", &self.armed_ns)
            .field("state", &self.state)
            .field("first", &self.first)
            .field("end", &self.end)
            .field("packets", &self.records())
            .finish()
    }
}

/// The Reno record of a flow that has not started.
pub fn initial_control(smss: u64) -> TcpCongestionControl {
    let mut control = TcpCongestionControl::reno(smss);
    set_window(&mut control, initial_cwnd(smss));
    set_phase(&mut control, TcpPhase::CongestionAvoidance);
    control
}

fn set_phase(control: &mut TcpCongestionControl, phase: TcpPhase) {
    if let TcpCongestionControl::Reno(state) = control {
        state.phase = phase;
    }
}

/// What BBR sees of the sender.
fn flow_of(sender: &TcpGenerator, row: &BbrSender) -> Flow {
    Flow {
        seed: row.seed,
        key: row.key,
        smss: sender.mss_bytes,
        total: sender.total_bytes,
        cwnd: own_window(&sender.control),
        recovering: !matches!(mode(sender), Mode::Ordinary),
    }
}

/// Whether NextSeg () names a segment. [`take_next`] then returns it.
fn has_next(sender: &TcpGenerator, board: &SackSender) -> bool {
    if sender.next_sequence < sender.total_bytes {
        return true;
    }
    let una = sender.highest_ack;
    let nxt = sender.next_sequence;
    match mode(sender) {
        Mode::Ordinary => false,
        Mode::Recovery => {
            board.candidate(una, nxt).is_some()
                || (board.rescue < una && board.last_hole(una, nxt).is_some())
        }
        Mode::AfterTimeout => match board.hole_from(board.high_rxt.max(una), nxt) {
            Some(hole) => hole.start < sender.control.recovery_high_sequence(),
            None => false,
        },
    }
}

fn take_next(sender: &mut TcpGenerator, board: &mut SackSender) -> Option<Segment> {
    let recover = sender.control.recovery_high_sequence();
    match mode(sender) {
        Mode::Ordinary => send_new(sender),
        Mode::Recovery => board.next_in_recovery(sender, recover),
        Mode::AfterTimeout => board.next_after_timeout(sender, recover),
    }
}

/// When the next packet leaves if no ACK comes before, or `None` if one has to come.
pub(crate) fn departure(sender: &TcpGenerator, board: &SackSender, row: &BbrSender) -> Option<u64> {
    if row.state.has_room(&flow_of(sender, row)) && has_next(sender, board) {
        Some(row.state.departure())
    } else {
        None
    }
}

/// The time of a new event for the next departure, if one is needed.
pub fn arm(sender: &TcpGenerator, board: &SackSender, row: &mut BbrSender) -> Option<u64> {
    match departure(sender, board, row) {
        Some(due) if due != row.armed_ns => {
            row.armed_ns = due;
            Some(due)
        }
        _ => None,
    }
}

/// Packet `index` leaves.
fn note_sent(row: &mut BbrSender, flow: &mut Flow, index: u64, again: bool, now_ns: u64) {
    row.state
        .send(flow, &mut row.packets, row.first, index, again, now_ns);
    row.end = row.end.max(index + 1);
}

/// Send one packet if there is one, the window has room and its time has come.
fn act(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    row: &mut BbrSender,
    mut flow: Flow,
    now_ns: u64,
    out: &mut Vec<Segment>,
) {
    if row.state.has_room(&flow) && row.state.departure() <= now_ns {
        if let Some(segment) = take_next(sender, board) {
            let (index, size) = whole_packet(segment.start, segment.size, flow.smss);
            note_sent(row, &mut flow, index, segment.again, now_ns);
            out.push(Segment {
                start: index * flow.smss,
                size,
                again: segment.again,
            });
        }
    }
    leave(sender, row, flow);
}

/// The end of each step.
fn leave(sender: &mut TcpGenerator, row: &mut BbrSender, flow: Flow) {
    row.state.note_full_window(&flow);
    set_window(&mut sender.control, flow.cwnd);
    settle(sender);
}

/// The flow starts. Its first packet may have left with the event that starts it.
pub fn begin(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    row: &mut BbrSender,
    now_ns: u64,
    out: &mut Vec<Segment>,
) {
    row.state = Bbr::new(sender.mss_bytes, row.initial_rtt_ns, now_ns);
    let mut flow = flow_of(sender, row);
    if sender.next_sequence == 0 {
        act(sender, board, row, flow, now_ns, out);
    } else {
        note_sent(row, &mut flow, 0, false, now_ns);
        leave(sender, row, flow);
    }
}

/// The blocks between `una` and `nxt` in ascending order.
fn ascending(blocks: &SackBlocks, una: u64, nxt: u64) -> SackBlocks {
    let mut sorted = SackBlocks::default();
    let mut index = 0;
    while index < blocks.count && index < MAX_BLOCKS {
        let start = blocks.ranges[index].start.max(una);
        let end = blocks.ranges[index].end.min(nxt);
        if start < end {
            insert(&mut sorted, Range { start, end });
        }
        index += 1;
    }
    sorted
}

fn insert(sorted: &mut SackBlocks, range: Range) {
    let mut place = sorted.count;
    while place > 0 && range.start < sorted.ranges[place - 1].start {
        sorted.ranges[place] = sorted.ranges[place - 1];
        place -= 1;
    }
    sorted.ranges[place] = range;
    sorted.count += 1;
}

/// The packets whose octets lie between `start` and `stop` arrive.
fn deliver(
    row: &mut BbrSender,
    flow: &Flow,
    sample: &mut Sample,
    start: u64,
    stop: u64,
    now_ns: u64,
) {
    let first = start.div_ceil(flow.smss);
    let end = stop.div_ceil(flow.smss);
    row.state
        .deliver(flow, &mut row.packets, sample, first, end, now_ns);
}

/// The packets that an ACK reports for the first time arrive in ascending order. `board` is the
/// scoreboard before this ACK: its holes in the blocks are new.
fn deliver_reported(
    row: &mut BbrSender,
    flow: &Flow,
    board: &SackSender,
    blocks: &SackBlocks,
    sample: &mut Sample,
    now_ns: u64,
) {
    let mut from = 0;
    let mut index = 0;
    while index < blocks.count && index < MAX_BLOCKS {
        let block = blocks.ranges[index];
        from = from.max(block.start);
        while from < block.end {
            let (start, stop) = match board.hole_from(from, block.end) {
                Some(hole) => (hole.start.min(block.end), hole.end.min(block.end)),
                None => (block.end, block.end),
            };
            deliver(row, flow, sample, start, stop, now_ns);
            from = stop;
        }
        index += 1;
    }
}

/// The end of the packets that IsLost () covers. It is true below an octet and false above.
fn lost_end(sender: &TcpGenerator, board: &SackSender, row: &BbrSender) -> u64 {
    let mss = sender.mss_bytes;
    let mut end = row.first.max(row.state.examined);
    while end < row.end && board.is_lost(end * mss, mss) {
        end += 1;
    }
    end
}

/// A recovery starts. The packet at SND.UNA is the next one, and the window stays.
fn enter(sender: &mut TcpGenerator, board: &mut SackSender) {
    let una = sender.highest_ack;
    let nxt = sender.next_sequence;
    let hole = match board.hole_from(una, nxt) {
        Some(hole) => hole,
        None => Range {
            start: una,
            end: nxt,
        },
    };
    set_phase(&mut sender.control, TcpPhase::FastRecovery);
    sender.control.set_recovery_high_sequence(nxt);
    board.high_rxt = una;
    board.again = 0;
    board.rescue = hole.start + sender.mss_bytes.min(hole.end - hole.start);
}

/// An ACK arrives. A mark changes nothing: the draft leaves the response to ECN open.
pub fn on_ack(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    row: &mut BbrSender,
    ack: &SackAck,
    now_ns: u64,
    out: &mut Vec<Segment>,
) -> TimerAction {
    let mut flow = flow_of(sender, row);
    row.state
        .check_if_application_limited(&flow, sender.total_bytes <= sender.next_sequence);
    let found = row.state.inflight;
    let before = mode(sender);
    let recover = sender.control.recovery_high_sequence();
    let old = sender.highest_ack;
    let nxt = sender.next_sequence;
    let una = old.max(ack.edge.min(nxt));
    let advanced = old < una;

    let mut sample = Sample::default();
    deliver(row, &flow, &mut sample, old, una, now_ns);
    let blocks = ascending(&ack.blocks, una, nxt);
    deliver_reported(row, &flow, board, &blocks, &mut sample, now_ns);
    let rtt = now_ns.saturating_sub(ack.echoed_sent_time_ns).max(1);
    row.state.sample_rtt(&mut sample, rtt);
    let fresh = board.update(old, una, nxt, &ack.blocks);
    if advanced {
        sender.rto_ns = update_rto_ns(&mut sender.srtt_ns, &mut sender.rtt_var_ns, rtt);
        sender.highest_ack = una;
        row.first = una.div_ceil(flow.smss);
    }

    if !matches!(before, Mode::Ordinary) && recover <= una {
        set_phase(&mut sender.control, TcpPhase::CongestionAvoidance);
        board.again = 0;
        flow.recovering = false;
        row.state.restore_cwnd(&mut flow);
    }
    let end = lost_end(sender, board, row);
    row.state
        .lose_below(&flow, &mut row.packets, row.first, end, now_ns);
    if fresh
        && !matches!(before, Mode::Recovery)
        && matches!(mode(sender), Mode::Ordinary)
        && board.is_lost(una, flow.smss)
    {
        row.state.save_cwnd(&flow);
        enter(sender, board);
        flow.recovering = true;
    }
    row.state
        .update_on_ack(&mut flow, &mut sample, found, now_ns);
    act(sender, board, row, flow, now_ns, out);
    timer_after(sender, advanced, out)
}

/// The timer after a step that has sent the packets `out`.
fn timer_after(sender: &TcpGenerator, restart: bool, out: &[Segment]) -> TimerAction {
    if sender.next_sequence <= sender.highest_ack {
        TimerAction::Stop
    } else if restart || sends(out, 0, sender.highest_ack) {
        TimerAction::Restart
    } else {
        TimerAction::Keep
    }
}

/// The timer expires. All packets in flight are lost, and the one at SND.UNA is the next to leave
/// when its time comes. The caller has matched the event with the timer, and starts the next one.
pub fn on_timeout(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    row: &mut BbrSender,
    now_ns: u64,
    out: &mut Vec<Segment>,
) {
    let mut flow = flow_of(sender, row);
    row.state
        .check_if_application_limited(&flow, sender.total_bytes <= sender.next_sequence);
    row.state
        .on_timeout(&mut flow, &mut row.packets, row.first, row.end, now_ns);
    flow.recovering = true;
    set_phase(&mut sender.control, TcpPhase::SlowStart);
    sender
        .control
        .set_recovery_high_sequence(sender.next_sequence);
    board.ranges.clear();
    board.again = 0;
    board.high_rxt = sender.highest_ack;
    sender.rto_ns = sender
        .rto_ns
        .saturating_add(sender.rto_ns)
        .min(tcp::MAX_RTO_NS);
    act(sender, board, row, flow, now_ns, out);
}

/// The time of a departure has come. At any other time nothing happens.
pub fn on_tick(
    sender: &mut TcpGenerator,
    board: &mut SackSender,
    row: &mut BbrSender,
    now_ns: u64,
    out: &mut Vec<Segment>,
) -> TimerAction {
    if departure(sender, board, row) != Some(now_ns) {
        return TimerAction::Keep;
    }
    let flow = flow_of(sender, row);
    act(sender, board, row, flow, now_ns, out);
    timer_after(sender, false, out)
}
