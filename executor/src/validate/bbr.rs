//! Admission of what a TCP sender with BBR (R44) keeps beside its scoreboard.
use super::*;
use crate::bbr::{Bbr, accept};
use crate::sack::bbr::{BbrSender, departure, initial_control};
use crate::sack::{Mode, SackReceiver, SackSender, mode};
use crate::{FlowGeneratorState, PacketDescriptor, TcpCongestionControl, TcpGenerator};

/// Nothing is in flight, no timer runs, and the sender waits for the time of its next packet.
pub(super) fn waits(tcp: &TcpGenerator, board: &SackSender, row: &BbrSender) -> bool {
    tcp.bytes_in_flight == 0
        && tcp.active_timer.is_none()
        && tcp.next_sequence != 0
        && departure(tcp, board, row).is_some()
}

fn token(flow: crate::FlowId, packet: &PacketDescriptor) -> bool {
    packet.flow == flow
        && matches!(packet.kind, PacketKind::TcpPacingTimer)
        && packet.size_bytes == 0
        && !packet.ecn_marked
}

/// A reply of a TCP receiver, which cannot come before its sender has sent.
pub(super) fn answers(kind: PacketKind) -> bool {
    matches!(kind, PacketKind::TcpAck(_) | PacketKind::TcpSackAck(_))
}

/// A sender that has sent nothing is in the state from which each run starts: that of
/// `BbrSender::new`, `initial_control` and `TcpGenerator::new`, with an empty scoreboard. The caller
/// compares `row.state`.
fn fresh(sender: &TcpGenerator, board: &SackSender, row: &BbrSender) -> bool {
    row.armed_ns == 0
        && row.first == 0
        && row.end == 0
        && row.packets.capacity() == 0
        && *sender
            == TcpGenerator::new(
                sender.total_bytes,
                sender.mss_bytes,
                sender.ack_size_bytes,
                initial_control(sender.mss_bytes),
            )
        && board.ranges.is_empty()
        && board.again == 0
        && board.high_rxt == 0
        && board.rescue == 0
        && board.limited == 0
        && board.by_timer == 0
        && board.marked == 0
}

pub(super) fn unsent(edge: u64, held: &SackReceiver, ack: bool) -> Result<(), &'static str> {
    if edge != 0 || !held.sorted.is_empty() {
        return Err("BBR receiver has data before the first send");
    }
    if ack {
        return Err("BBR sender has an ACK before the first send");
    }
    Ok(())
}

/// An advancing ACK can rearm the timer without sending another packet.
fn rearmable(tcp: &TcpGenerator, token: PayloadId) -> bool {
    tcp.active_timer.is_none() || tcp.last_attempt != token
}

/// The window is in the record of Reno, and BBR has no Limited Transmit.
fn joined(sender: &TcpGenerator, board: &SackSender) -> bool {
    matches!(sender.control, TcpCongestionControl::Reno(_)) && board.limited == 0
}

/// The sender has sent whole packets, and maybe the shorter last one. `bbr::whole_packet` counts on it.
#[allow(clippy::manual_is_multiple_of)] // The proofs have no model of `is_multiple_of`.
fn whole(tcp: &TcpGenerator) -> bool {
    tcp.next_sequence == tcp.total_bytes || tcp.next_sequence % tcp.mss_bytes == 0
}

/// The records are those of the packets between SND.UNA and SND.NXT, and C.inflight counts them.
fn records(tcp: &TcpGenerator, row: &BbrSender) -> bool {
    let slots = row.packets.capacity() as u64;
    if row.first != tcp.highest_ack.div_ceil(tcp.mss_bytes)
        || row.end != tcp.next_sequence.div_ceil(tcp.mss_bytes)
        || row.end - row.first > slots
        || (slots != 0 && !slots.is_power_of_two())
    {
        return false;
    }
    let mut inflight = 0_u64;
    for (index, record) in (row.first..row.end).zip(row.records()) {
        if record.in_flight() {
            let start = index * tcp.mss_bytes;
            inflight += tcp.mss_bytes.min(tcp.total_bytes - start);
        }
    }
    row.state.inflight == inflight
}

/// The pending departure events of a sender. The translation to Lean reads this function, so it has
/// no iterator.
fn departs(
    tcp: &TcpGenerator,
    board: &SackSender,
    row: &BbrSender,
    status: GeneratorStatus,
    ticks: &[u64],
) -> Result<(), &'static str> {
    if ticks.len() > 1 || (ticks.len() == 1 && ticks[0] != row.armed_ns) {
        return Err("BBR sender has an event at another time than its next departure");
    }
    if tcp.next_sequence == 0 {
        if !ticks.is_empty() {
            return Err("BBR sender has a departure before its start");
        }
        return Ok(());
    }
    // After the end, the last departure can be pending.
    if !matches!(status, GeneratorStatus::Blocked) {
        return Ok(());
    }
    match departure(tcp, board, row) {
        Some(due_ns) if ticks.is_empty() || ticks[0] != due_ns => {
            Err("BBR sender has no event at its next departure")
        }
        _ => Ok(()),
    }
}

/// Checks one sender. `ticks` are the times of its pending departure events. The result is their
/// number, at most one.
pub(super) fn sender(
    generator: &FlowGeneratorState,
    tcp: &TcpGenerator,
    board: Option<&SackSender>,
    row: &BbrSender,
    packet: Option<&PacketDescriptor>,
    ticks: &[u64],
) -> Result<usize, &'static str> {
    let Some(board) = board else {
        return Err("BBR needs selective acknowledgements");
    };
    if accept(tcp.mss_bytes, tcp.total_bytes, row.initial_rtt_ns).is_err() || !joined(tcp, board) {
        return Err("BBR sender is outside its domain");
    }
    // The state is compared here and not in `fresh`, because the translation to Lean cannot print
    // this comparison. `begin` sets the state anew.
    if tcp.next_sequence == 0
        && !(fresh(tcp, board, row) && row.state == Bbr::new(tcp.mss_bytes, row.initial_rtt_ns, 0))
    {
        return Err("BBR sender has sent nothing and is not in its first state");
    }
    if !packet.is_some_and(|packet| token(generator.flow, packet)) {
        return Err("BBR sender has no token of its departures");
    }
    if !rearmable(tcp, row.token) {
        return Err("BBR last attempt is its departure token");
    }
    if !whole(tcp) {
        return Err("BBR sender has sent a part of a packet");
    }
    if !records(tcp, row) || (matches!(mode(tcp), Mode::Ordinary) && board.again != 0) {
        return Err("BBR sender has records of other packets than those in flight");
    }
    departs(tcp, board, row, generator.next_emission.status, ticks)?;
    Ok(ticks.len())
}
