//! The rows of flows with BBR on both device backends. `kernels/bbr_send.inc` has the same words.
//!
//! In an image with BBR one more row follows the rings of each flow with selective acknowledgements
//! in `device_sack`. For a flow without BBR it is a single zero.
#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]

use crate::bbr::{Bbr, Packet, Packets, Phase};
use crate::sack::bbr::BbrSender;
use crate::{FlowId, SimulationImage};

const NONE: u64 = u64::MAX;
const STATE: usize = 9;
const STATE_WORDS: usize = 56;
const RECORDS: usize = STATE + STATE_WORDS;
const PACKET: usize = 6;

/// A flow gets places for this many packets, or for all that it has. A run that needs more reports
/// a full segment ledger, and the planner makes it longer.
const FIRST_LIMIT: usize = 1024;

/// Two departures can wait at a time: one that has come, and the next one, which the step at this
/// time sets. The timeout is the third entry of a flow in the heap.
const DEPARTURES: usize = 2;

pub(crate) fn departures(image: &SimulationImage, flow: usize) -> usize {
    image
        .bbr_sender(FlowId(flow as u64))
        .map_or(0, |_| DEPARTURES)
}

/// The records that a flow with BBR has now, and those it gets at first.
pub(crate) fn records(image: &SimulationImage, id: FlowId) -> Option<(usize, usize)> {
    let now = (image.bbr_sender(id)?.end - image.bbr_sender(id)?.first) as usize;
    Some((now, packets(image, id)?.min(FIRST_LIMIT).max(now)))
}

fn packets(image: &SimulationImage, id: FlowId) -> Option<usize> {
    let source = image.flows[id.0 as usize].source.0 as usize;
    let host = &image.host_states[image.nodes[source].state_slot as usize];
    let generator = host.generators.iter().find(|g| g.flow == id)?;
    match generator.kind {
        crate::FlowGeneratorKind::Tcp(tcp) => {
            Some(tcp.total_bytes.div_ceil(tcp.mss_bytes.max(1)) as usize)
        }
        _ => None,
    }
}

/// The words of the row behind its first one, for at most `limit` records.
pub(crate) fn words(limit: usize) -> Option<usize> {
    limit
        .checked_next_power_of_two()?
        .checked_mul(PACKET)?
        .checked_add(RECORDS - 1)
}

macro_rules! numbers {
    ($use:ident) => {
        $use!(
            delivered,
            delivered_time,
            first_send_time,
            lost,
            inflight,
            app_limited,
            cwnd_limited,
            lifetime_min_rtt,
            next_send,
            pacing_rate,
            send_quantum,
            waiting,
            examined,
            round_count,
            next_round_delivered,
            drain_start_round,
            max_bw,
            bw_previous,
            bw_current,
            bw_shortterm,
            bw,
            min_rtt,
            min_rtt_stamp,
            inflight_longterm,
            inflight_shortterm,
            bw_latest,
            inflight_latest,
            loss_round_delivered,
            loss_events_in_round,
            extra_acked_start,
            extra_acked_delivered,
            extra_acked,
            full_bw,
            bw_probe_up_acked,
            probe_up_acked_per_inc,
            rounds_since_probe_up,
            bw_probe_wait,
            cycle_stamp,
            picks,
            prior_cwnd,
            probe_rtt_done_stamp,
            probe_rtt_cwnd
        )
    };
}

macro_rules! flags {
    ($use:ident) => {
        $use!(
            round_start,
            idle_restart,
            loss_round_start,
            is_loss_in_round,
            full_bw_reached,
            full_bw_now,
            is_bw_probe_stopping,
            check_probe_loss,
            prev_probe_too_high,
            prev_probe_precautionary,
            min_rtt_expired,
            probe_rtt_timed,
            probe_rtt_round_done
        )
    };
}

fn push_state(state: &Bbr, words: &mut Vec<u64>) {
    words.extend(state.extra_acked_filter);
    macro_rules! flag_word {
        ($($name:ident),*) => { [$(state.$name),*] };
    }
    let set = flags!(flag_word);
    words.push((0..set.len()).fold(0, |word, i| word | u64::from(set[i]) << i));
    macro_rules! push {
        ($($name:ident),*) => { words.extend([$(state.$name),*]) };
    }
    numbers!(push);
    words.extend([
        u64::from(state.full_bw_count),
        u64::from(state.bw_probe_up_rounds),
        state.phase as u64,
    ]);
}

fn read_state(state: &mut Bbr, words: &[u64]) -> Option<()> {
    let (filter, rest) = words.split_first_chunk()?;
    state.extra_acked_filter = *filter;
    let (&flags, mut rest) = rest.split_first()?;
    let mut bit = 0;
    macro_rules! flag {
        ($($name:ident),*) => { $(
            state.$name = flags >> bit & 1 != 0;
            bit += 1;
        )* };
    }
    flags!(flag);
    if flags >> bit != 0 {
        return None;
    }
    macro_rules! number {
        ($($name:ident),*) => { $(
            let (&value, next) = rest.split_first()?;
            state.$name = value;
            rest = next;
        )* };
    }
    numbers!(number);
    let &[count, rounds, phase] = rest else {
        return None;
    };
    state.full_bw_count = u8::try_from(count).ok()?;
    state.bw_probe_up_rounds = u8::try_from(rounds).ok()?;
    state.phase = match phase {
        0 => Phase::Startup,
        1 => Phase::Drain,
        2 => Phase::Down,
        3 => Phase::Cruise,
        4 => Phase::Refill,
        5 => Phase::Up,
        6 => Phase::ProbeRtt,
        _ => return None,
    };
    Some(())
}

/// Append the row of one flow. `limit` is the number of records the planner allows.
pub(crate) fn append(sender: Option<&BbrSender>, limit: usize, words: &mut Vec<u64>) {
    let Some(sender) = sender else {
        words.push(0);
        return;
    };
    let slots = limit.next_power_of_two();
    words.extend([
        slots as u64,
        limit as u64,
        sender.seed,
        sender.key,
        sender.initial_rtt_ns.unwrap_or(NONE),
        sender.token.0,
        sender.armed_ns,
        sender.first,
        sender.end,
    ]);
    push_state(&sender.state, words);
    let records = words.len();
    words.resize(records + slots * PACKET, 0);
    for index in sender.first..sender.end {
        let place = records + (index as usize & (slots - 1)) * PACKET;
        words[place..place + PACKET].copy_from_slice(&sender.packets.get(index).words());
    }
}

/// Read back what a run changes in the row.
pub(crate) fn decode(sender: &mut BbrSender, row: &[u64]) -> Option<()> {
    let head = row.get(..RECORDS)?;
    let slots = head[0];
    let (first, end) = (head[7], head[8]);
    if !slots.is_power_of_two() || end.checked_sub(first)? > slots {
        return None;
    }
    let records = row.get(RECORDS..)?;
    sender.armed_ns = head[6];
    sender.first = first;
    sender.end = end;
    read_state(&mut sender.state, &head[STATE..])?;
    sender.packets = Packets::new();
    sender.packets.reserve(end - first);
    for index in first..end {
        let place = (index & (slots - 1)) as usize * PACKET;
        let words = records.get(place..)?.first_chunk()?;
        sender.packets.set(index, Packet::of_words(*words));
    }
    Some(())
}
