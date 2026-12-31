//! BBR version 3 for TCP (R44): draft-ietf-ccwg-bbr-07, as specified in `proofs/Proof/Bbr/Spec.lean`.
//!
//! "§" is a section of the draft, and each function has the name that it has there. The octets, the
//! scoreboard, the recovery and the timer belong to the TCP sender. This module takes what it needs
//! of them as numbers ([`Flow`]) and changes only the window.
//!
//! Volumes are octets, times are nanoseconds, rates are bytes per second and gains are hundredths.
//!
//! **Word sizes.** For rates of up to 2^40 bytes per second (8.8 Tbit/s), RTTs of up to 2^43 ns
//! (2.4 hours), volumes of up to 2^56 octets and times of up to 2^53 ns (104 days):
//!
//! | Value | Product below | Result below |
//! |---|---|---|
//! | bandwidth-delay product, `bw * min_rtt / 10^9` | 2^83 | 2^54 |
//! | a gain of it, `gain * bdp / 100` | 2^62 | 2^56 |
//! | expected volume, `bw * (now - start) / 10^9` | 2^93 | 2^64 |
//! | delivery rate, `delivered * 10^9 / interval` | 2^86 | 2^64 |
//! | pacing rate, `gain * 99 * bw / 10^4` | 2^55 | 2^42 |
//! | pacing delay, `size * 10^9 * 1024 / rate` | 2^64 for packets below 16 MiB | 2^64 |
//!
//! [`mul_div`] does the first four in 64 bits if the product fits, which it does below 100 GB/s and
//! 50 ms, and in 128 bits otherwise.

mod packets;
#[cfg(test)]
mod tests;

pub use packets::{Packet, Packets};

use crate::spray::hash2;

/// "Infinity": no bound and no RTT reaches it.
pub const INFINITE: u64 = u64::MAX;

const SECOND: u64 = 1_000_000_000;
/// The 1 ms of `InitPacingRate` and `SetSendQuantum`.
const MILLI: u64 = 1_000_000;
/// One minus BBR.PacingMarginPercent.
const PACING_PERCENT: u64 = 99;
const STARTUP_FULL_LOSS_COUNT: u64 = 6;
const EXTRA_ACKED_FILTER_LEN: u64 = 10;
const MIN_RTT_FILTER_LEN: u64 = 10 * SECOND;
const PROBE_RTT_DURATION: u64 = 200 * MILLI;
/// The upper limit of C.send_quantum.
const MAX_QUANTUM: u64 = 65_536;
const MAX_PROBE_ROUNDS: u64 = 63;
/// The pacing clock counts 1/1024 ns.
const TICK: u64 = 1_024;

/// The largest packet, flow and initial RTT that [`accept`] lets through.
const MAX_SMSS: u64 = 1 << 24;
const MAX_TOTAL: u64 = 1 << 52;
const MAX_RTT: u64 = 1 << 43;

/// `"BBR_RNDS"`: the hash that draws 0 or 1 round trips.
pub const TAG_ROUNDS: u64 = 0x4242_525f_524e_4453;
/// `"BBR_WAIT"`: the hash that draws the wait in nanoseconds.
pub const TAG_WAIT: u64 = 0x4242_525f_5741_4954;

/// What BBR needs to know of the TCP sender. It sets `cwnd` and nothing else.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Flow {
    /// The seed of the scenario and the key of the flow ([`crate::spray::flow_key`]).
    pub seed: u64,
    pub key: u64,
    pub smss: u64,
    /// Octets of the whole flow.
    pub total: u64,
    /// C.cwnd.
    pub cwnd: u64,
    /// `InLossRecovery()`: in a fast recovery, or after a timeout below its recovery point.
    pub recovering: bool,
}

/// BBR.state (§5.1.1).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Phase {
    Startup,
    Drain,
    Down,
    Cruise,
    Refill,
    Up,
    ProbeRtt,
}

impl Phase {
    /// BBR.pacing_gain (§5.6.1).
    const fn pacing_gain(self) -> u64 {
        match self {
            Self::Startup => 277,
            Self::Drain => 50,
            Self::Down => 90,
            Self::Cruise | Self::Refill | Self::ProbeRtt => 100,
            Self::Up => 125,
        }
    }

    /// BBR.cwnd_gain (§5.6.1).
    const fn cwnd_gain(self) -> u64 {
        match self {
            Self::Up => 225,
            Self::ProbeRtt => 50,
            _ => 200,
        }
    }

    /// `IsInAProbeBWState`.
    const fn in_probe_bw(self) -> bool {
        matches!(self, Self::Down | Self::Cruise | Self::Refill | Self::Up)
    }

    /// `IsProbingBW`.
    const fn probing(self) -> bool {
        matches!(self, Self::Startup | Self::Refill | Self::Up)
    }
}

/// The rate sample of one ACK (§§2.3 and 4.1.2.1.3).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Sample {
    /// The ACK delivers a packet. The other fields of the packet have a meaning only then.
    pub has_data: bool,
    pub app_limited: bool,
    pub newly_acked: u64,
    pub rtt: u64,
    pub prior_delivered: u64,
    pub prior_lost: u64,
    pub tx_in_flight: u64,
    pub send_elapsed: u64,
    pub ack_elapsed: u64,
    pub last_acked_id: u64,
    pub delivered: u64,
    pub lost: u64,
    pub rate: u64,
}

/// What a flow keeps for BBR: C and BBR of the draft (§2).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Bbr {
    // The connection.
    pub delivered: u64,
    pub delivered_time: u64,
    pub first_send_time: u64,
    pub lost: u64,
    pub inflight: u64,
    /// `delivered` at which the application-limited phase has passed, or 0.
    pub app_limited: u64,
    /// The same mark for C.is_cwnd_limited.
    pub cwnd_limited: u64,
    /// C.min_rtt, over the whole flow.
    pub lifetime_min_rtt: u64,
    /// C.next_send_time in 1/1024 ns.
    pub next_send: u64,
    pub pacing_rate: u64,
    pub send_quantum: u64,
    /// Packets that are lost and wait to be sent again.
    pub waiting: u64,
    /// Every packet below this one that was sent once is delivered or lost.
    pub examined: u64,

    // The model.
    pub round_count: u64,
    pub next_round_delivered: u64,
    pub drain_start_round: u64,
    pub max_bw: u64,
    /// BBR.max_bw_filter: the largest sample of the previous ProbeBW cycle and of this one.
    pub bw_previous: u64,
    pub bw_current: u64,
    pub bw_shortterm: u64,
    pub bw: u64,
    pub min_rtt: u64,
    pub min_rtt_stamp: u64,
    pub inflight_longterm: u64,
    pub inflight_shortterm: u64,
    pub bw_latest: u64,
    pub inflight_latest: u64,
    pub loss_round_delivered: u64,
    pub loss_events_in_round: u64,
    pub extra_acked_start: u64,
    pub extra_acked_delivered: u64,
    pub extra_acked: u64,
    /// BBR.extra_acked_filter: the largest sample of round `n` at `n % 10`, or 0 if it has left
    /// the window.
    pub extra_acked_filter: [u64; EXTRA_ACKED_FILTER_LEN as usize],
    pub full_bw: u64,
    pub bw_probe_up_acked: u64,
    pub probe_up_acked_per_inc: u64,
    pub rounds_since_probe_up: u64,
    pub bw_probe_wait: u64,
    pub cycle_stamp: u64,
    /// How often `PickProbeWait` has drawn.
    pub picks: u64,
    pub prior_cwnd: u64,
    /// BBR.probe_rtt_done_stamp. It has a meaning only while `probe_rtt_timed`.
    pub probe_rtt_done_stamp: u64,
    pub probe_rtt_cwnd: u64,
    pub full_bw_count: u8,
    pub bw_probe_up_rounds: u8,
    pub phase: Phase,
    pub round_start: bool,
    pub idle_restart: bool,
    pub loss_round_start: bool,
    pub is_loss_in_round: bool,
    pub full_bw_reached: bool,
    pub full_bw_now: bool,
    pub is_bw_probe_stopping: bool,
    pub check_probe_loss: bool,
    pub prev_probe_too_high: bool,
    pub prev_probe_precautionary: bool,
    pub min_rtt_expired: bool,
    pub probe_rtt_timed: bool,
    pub probe_rtt_round_done: bool,
}

/// `left * right / divisor` rounded down, at most 2^64 - 1. It is 0 for the divisor 0.
#[inline(always)]
const fn mul_div(left: u64, right: u64, divisor: u64) -> u64 {
    if divisor == 0 {
        return 0;
    }
    match left.checked_mul(right) {
        Some(product) => product / divisor,
        None => wide_mul_div(left, right, divisor, 0),
    }
}

/// The same, rounded up.
#[inline(always)]
const fn mul_div_up(left: u64, right: u64, divisor: u64) -> u64 {
    if divisor == 0 {
        return 0;
    }
    if let Some(product) = left.checked_mul(right) {
        if let Some(sum) = product.checked_add(divisor - 1) {
            return sum / divisor;
        }
    }
    wide_mul_div(left, right, divisor, divisor - 1)
}

#[cold]
#[inline(never)]
const fn wide_mul_div(left: u64, right: u64, divisor: u64, more: u64) -> u64 {
    if divisor == 0 {
        return 0;
    }
    let quotient = (left as u128 * right as u128 + more as u128) / divisor as u128;
    if quotient > u64::MAX as u128 {
        u64::MAX
    } else {
        quotient as u64
    }
}

/// Why a flow cannot have BBR: one of its numbers is outside the words of this module.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BbrRefusal {
    PacketSize,
    FlowSize,
    InitialRtt,
}

/// Admission of one flow. The upper limits are those of the table above.
pub const fn accept(smss: u64, total: u64, initial_rtt: Option<u64>) -> Result<(), BbrRefusal> {
    if smss < 1 || smss > MAX_SMSS {
        return Err(BbrRefusal::PacketSize);
    }
    if total > MAX_TOTAL {
        return Err(BbrRefusal::FlowSize);
    }
    if let Some(rtt) = initial_rtt {
        if rtt < 1 || rtt > MAX_RTT {
            return Err(BbrRefusal::InitialRtt);
        }
    }
    Ok(())
}

/// C.InitialCwnd: RFC 6928 §2, equation (1).
pub fn initial_cwnd(smss: u64) -> u64 {
    (10 * smss).min((2 * smss).max(14_600))
}

/// `IsInflightTooHigh` (§5.5.10.2): more than 2% are lost.
fn is_inflight_too_high(lost: u64, tx_in_flight: u64) -> bool {
    lost > tx_in_flight / 50
}

/// `InflightAtLoss` (§5.5.10.2): the volume at which the loss passed 2%. It is 0 if more was lost
/// before this packet than was in flight.
fn inflight_at_loss(tx_in_flight: u64, lost: u64, size: u64) -> u64 {
    let before = tx_in_flight.saturating_sub(size);
    let lost_before = lost.saturating_sub(size);
    mul_div(before.saturating_sub(lost_before), 100, 98)
}

/// The packet of a segment that `NextSeg` of RFC 6675 chose, and its size. Only the rescue segment
/// is not a whole packet, and of it the last one is sent.
pub fn whole_packet(start: u64, size: u64, smss: u64) -> (u64, u64) {
    let stop = start + size;
    let index = (stop - 1) / smss;
    (index, stop - index * smss)
}

fn largest(values: &[u64; EXTRA_ACKED_FILTER_LEN as usize]) -> u64 {
    let mut largest = 0;
    let mut index = 0;
    while index < values.len() {
        largest = values[index].max(largest);
        index += 1;
    }
    largest
}

/// Octets of packet `index`. The last one of a flow can be shorter than SMSS.
fn packet_size(flow: &Flow, index: u64) -> u64 {
    flow.smss.min(flow.total.saturating_sub(index * flow.smss))
}

impl Bbr {
    /// `OnInit` (§5.2.1), for a flow that starts at `now` with a window of [`initial_cwnd`]. If no
    /// RTT is known, the first pacing rate is that of an RTT of 1 ms.
    pub fn new(smss: u64, initial_rtt: Option<u64>, now: u64) -> Self {
        let (known, first) = match initial_rtt {
            Some(rtt) => (rtt, rtt),
            None => (INFINITE, MILLI),
        };
        let mut new = Self {
            delivered: 0,
            delivered_time: 0,
            first_send_time: 0,
            lost: 0,
            inflight: 0,
            app_limited: 0,
            cwnd_limited: 0,
            lifetime_min_rtt: known,
            next_send: 0,
            pacing_rate: 0,
            send_quantum: 0,
            waiting: 0,
            examined: 0,
            round_count: 0,
            next_round_delivered: 0,
            drain_start_round: 0,
            max_bw: 0,
            bw_previous: 0,
            bw_current: 0,
            bw_shortterm: INFINITE,
            bw: 0,
            min_rtt: known,
            min_rtt_stamp: now,
            inflight_longterm: INFINITE,
            inflight_shortterm: INFINITE,
            bw_latest: 0,
            inflight_latest: 0,
            loss_round_delivered: 0,
            loss_events_in_round: 0,
            extra_acked_start: now,
            extra_acked_delivered: 0,
            extra_acked: 0,
            extra_acked_filter: [0; EXTRA_ACKED_FILTER_LEN as usize],
            full_bw: 0,
            bw_probe_up_acked: 0,
            probe_up_acked_per_inc: INFINITE,
            rounds_since_probe_up: 0,
            bw_probe_wait: 0,
            cycle_stamp: 0,
            picks: 0,
            prior_cwnd: 0,
            probe_rtt_done_stamp: 0,
            probe_rtt_cwnd: INFINITE,
            full_bw_count: 0,
            bw_probe_up_rounds: 0,
            phase: Phase::Startup,
            round_start: false,
            idle_restart: false,
            loss_round_start: false,
            is_loss_in_round: false,
            full_bw_reached: false,
            full_bw_now: false,
            is_bw_probe_stopping: false,
            check_probe_loss: false,
            prev_probe_too_high: false,
            prev_probe_precautionary: false,
            min_rtt_expired: false,
            probe_rtt_timed: false,
            probe_rtt_round_done: false,
        };
        new.init_pacing_rate(smss, first);
        new.set_send_quantum(smss);
        new
    }

    /* Volumes of the model (§5.6.4.2) */

    /// BBR.bdp for the bandwidth `bw`, rounded up. It is 0 before the first RTT sample.
    fn bdp_of(&self, bw: u64) -> u64 {
        if self.min_rtt == INFINITE {
            0
        } else {
            mul_div_up(bw, self.min_rtt, SECOND)
        }
    }

    /// `BDPMultiple` for the bandwidth `bw`.
    fn bdp_multiple(&self, smss: u64, bw: u64, gain: u64) -> u64 {
        if self.min_rtt == INFINITE {
            initial_cwnd(smss)
        } else {
            mul_div(self.bdp_of(bw), gain, 100)
        }
    }

    /// `QuantizationBudget`, with the offload budget of three quanta.
    fn quantization_budget(&self, smss: u64, cap: u64) -> u64 {
        let budget = cap.max(3 * self.send_quantum).max(4 * smss);
        if matches!(self.phase, Phase::Up) {
            budget.saturating_add(2 * smss)
        } else {
            budget
        }
    }

    /// `Inflight` with the gain 1.
    fn inflight_for(&self, smss: u64, bw: u64) -> u64 {
        self.quantization_budget(smss, self.bdp_multiple(smss, bw, 100))
    }

    /// `TargetInflight` (§5.3.3.8.3).
    fn target_inflight(&self, flow: &Flow) -> u64 {
        self.bdp_of(self.bw).min(flow.cwnd)
    }

    /// `InflightWithHeadroom` (§5.3.3.9).
    fn inflight_with_headroom(&self, smss: u64) -> u64 {
        let limit = self.inflight_longterm;
        if limit == INFINITE {
            return INFINITE;
        }
        let headroom = mul_div(limit, 15, 100).max(smss);
        limit.saturating_sub(headroom).max(4 * smss)
    }

    /// C.is_cwnd_limited: the window was full at some time in the last round trip.
    fn is_cwnd_limited(&self) -> bool {
        self.delivered <= self.cwnd_limited
    }

    /* Application-limited phases (§4.1.2.4) */

    fn mark_connection_app_limited(&mut self) {
        self.app_limited = (self.delivered + self.inflight).max(1);
    }

    /// `CheckIfApplicationLimited`, at the beginning of each ACK and timeout. `all_sent` says that
    /// SND.NXT has reached the end of the flow.
    pub fn check_if_application_limited(&mut self, flow: &Flow, all_sent: bool) {
        if all_sent && self.inflight < flow.cwnd && self.waiting == 0 {
            self.mark_connection_app_limited();
        }
    }

    /* The window (§5.6.4.4) */

    /// `SaveCwnd`. A fast recovery calls it when it starts (`OnEnterFastRecovery`), before
    /// `flow.recovering` is set.
    pub fn save_cwnd(&mut self, flow: &Flow) {
        self.prior_cwnd = if !flow.recovering && !matches!(self.phase, Phase::ProbeRtt) {
            flow.cwnd
        } else {
            self.prior_cwnd.max(flow.cwnd)
        };
    }

    /// `RestoreCwnd`, when a recovery ends.
    pub fn restore_cwnd(&self, flow: &mut Flow) {
        flow.cwnd = flow.cwnd.max(self.prior_cwnd);
    }

    /* Rounds, resets and transitions */

    fn start_round(&mut self) {
        self.next_round_delivered = self.delivered;
    }

    /// `ResetFullBW`, with a new baseline.
    fn reset_full_bw(&mut self, baseline: u64) {
        self.full_bw = baseline;
        self.full_bw_count = 0;
        self.full_bw_now = false;
    }

    fn reset_short_term_model(&mut self) {
        self.bw_shortterm = INFINITE;
        self.inflight_shortterm = INFINITE;
    }

    /// `PickProbeWait` (§5.3.3.8.3). The draws of a flow depend on nothing but the seed, the flow
    /// and how many there were.
    fn pick_probe_wait(&mut self, flow: &Flow) {
        self.rounds_since_probe_up = hash2(flow.seed, TAG_ROUNDS, flow.key, self.picks) % 2;
        self.bw_probe_wait = 2 * SECOND + hash2(flow.seed, TAG_WAIT, flow.key, self.picks) % SECOND;
        self.picks += 1;
    }

    fn start_probe_bw_down(&mut self, flow: &Flow, now: u64) {
        // `ResetCongestionSignals`.
        self.is_loss_in_round = false;
        self.loss_events_in_round = 0;
        self.bw_latest = 0;
        self.inflight_latest = 0;
        self.probe_up_acked_per_inc = INFINITE;
        self.pick_probe_wait(flow);
        self.cycle_stamp = now;
        self.is_bw_probe_stopping = true;
        self.start_round();
        self.phase = Phase::Down;
    }

    fn start_probe_bw_refill(&mut self) {
        self.reset_short_term_model();
        self.bw_probe_up_rounds = 0;
        self.bw_probe_up_acked = 0;
        self.prev_probe_precautionary = false;
        self.is_bw_probe_stopping = false;
        self.start_round();
        self.phase = Phase::Refill;
    }

    fn raise_inflight_longterm_slope(&mut self, flow: &Flow) {
        self.probe_up_acked_per_inc = (flow.cwnd >> self.bw_probe_up_rounds).max(flow.smss);
        self.bw_probe_up_rounds = (self.bw_probe_up_rounds + 1).min(30);
    }

    fn start_probe_bw_up(&mut self, flow: &Flow, rate: u64) {
        self.start_round();
        self.reset_full_bw(rate);
        self.phase = Phase::Up;
        self.raise_inflight_longterm_slope(flow);
    }

    /* The rate sample (§4.1.2.3) */

    /// `UpdateRateSample` for a packet that this ACK is the first to cover. `stop` is the octet
    /// after it.
    fn update_rate_sample(
        &mut self,
        sample: &mut Sample,
        packet: &Packet,
        stop: u64,
        size: u64,
        now: u64,
    ) {
        sample.newly_acked += size;
        self.delivered += size;
        self.delivered_time = now;
        if packet.in_flight() {
            self.inflight = self.inflight.saturating_sub(size);
        }
        // `IsNewestPacket`.
        if !sample.has_data
            || packet.send_time > self.first_send_time
            || (packet.send_time == self.first_send_time && stop > sample.last_acked_id)
        {
            self.first_send_time = packet.send_time;
            sample.has_data = true;
            sample.prior_delivered = packet.delivered;
            sample.prior_lost = packet.lost;
            sample.tx_in_flight = packet.tx_in_flight();
            sample.app_limited = packet.app_limited();
            sample.send_elapsed = packet.send_time.saturating_sub(packet.first_send_time);
            sample.ack_elapsed = now.saturating_sub(packet.delivered_time);
            sample.last_acked_id = stop;
        }
    }

    /// The packets `first..end` have arrived, as far as no ACK has covered them before.
    pub fn deliver(
        &mut self,
        flow: &Flow,
        packets: &mut Packets,
        sample: &mut Sample,
        first: u64,
        end: u64,
        now: u64,
    ) {
        let mut index = first;
        while index < end {
            let packet = packets.get(index);
            if !packet.is_delivered() {
                packets.set_delivered(index);
                if packet.is_lost() {
                    self.waiting = self.waiting.saturating_sub(1);
                }
                let size = packet_size(flow, index);
                let stop = index * flow.smss + size;
                self.update_rate_sample(sample, &packet, stop, size, now);
            }
            index += 1;
        }
    }

    /// The RTT of this ACK, if it delivers something: the time since the segment left that caused
    /// it, at least 1 ns.
    pub fn sample_rtt(&mut self, sample: &mut Sample, rtt: u64) {
        if sample.has_data {
            sample.rtt = rtt;
            self.lifetime_min_rtt = self.lifetime_min_rtt.min(rtt);
        }
    }

    fn generate_rate_sample(&mut self, sample: &mut Sample) {
        if self.app_limited != 0 && self.delivered > self.app_limited {
            self.app_limited = 0;
        }
        if !sample.has_data {
            return;
        }
        let interval = sample.send_elapsed.max(sample.ack_elapsed);
        sample.delivered = self.delivered.saturating_sub(sample.prior_delivered);
        sample.lost = self.lost.saturating_sub(sample.prior_lost);
        // Shorter than the least RTT: an ACK of an earlier transmission.
        if interval >= self.lifetime_min_rtt && interval > 0 {
            sample.rate = mul_div(sample.delivered, SECOND, interval);
        }
    }

    /* Loss (§5.5.10.2) */

    fn handle_inflight_too_high(
        &mut self,
        flow: &Flow,
        tx_in_flight: u64,
        app_limited: bool,
        now: u64,
    ) {
        self.prev_probe_too_high = true;
        self.check_probe_loss = false;
        if !app_limited {
            self.inflight_longterm = tx_in_flight.max(mul_div(self.target_inflight(flow), 7, 10));
        }
        if matches!(self.phase, Phase::Up) {
            self.start_probe_bw_down(flow, now);
        }
    }

    fn note_loss(&mut self, flow: &Flow) {
        if !self.is_loss_in_round {
            self.loss_round_delivered = self.delivered;
            self.save_cwnd(flow);
        }
        self.is_loss_in_round = true;
        self.loss_events_in_round += 1;
    }

    /// C.lost and C.inflight, then `HandleLostPacket`.
    fn handle_lost_packet(&mut self, flow: &Flow, packet: &Packet, size: u64, now: u64) {
        self.lost += size;
        self.inflight = self.inflight.saturating_sub(size);
        self.note_loss(flow);
        if !self.check_probe_loss {
            return;
        }
        let lost = self.lost.saturating_sub(packet.lost);
        let tx_in_flight = packet.tx_in_flight();
        if is_inflight_too_high(lost, tx_in_flight) {
            let inflight = inflight_at_loss(tx_in_flight, lost, size);
            self.handle_inflight_too_high(flow, inflight, packet.app_limited(), now);
        }
    }

    fn lose(&mut self, flow: &Flow, packets: &mut Packets, index: u64, now: u64) {
        let packet = packets.get(index);
        packets.set_lost(index);
        self.waiting += 1;
        self.handle_lost_packet(flow, &packet, packet_size(flow, index), now);
    }

    /// The scoreboard takes every packet below `end` as lost that has not arrived (`IsLost` of
    /// RFC 6675, which goes from true to false once as the octet grows). A packet that was sent
    /// again is left to the timer. The packets below `first` are acknowledged.
    pub fn lose_below(
        &mut self,
        flow: &Flow,
        packets: &mut Packets,
        first: u64,
        end: u64,
        now: u64,
    ) {
        let mut index = self.examined.max(first);
        while index < end {
            let packet = packets.get(index);
            if packet.in_flight() && !packet.again() {
                self.lose(flow, packets, index, now);
            }
            index += 1;
        }
        self.examined = self.examined.max(end);
    }

    /// `OnEnterRTO` (§5.6.4.4): all packets in flight among `first..end`, which are SND.UNA to
    /// SND.NXT, are lost, and the window lets one segment out.
    pub fn on_timeout(
        &mut self,
        flow: &mut Flow,
        packets: &mut Packets,
        first: u64,
        end: u64,
        now: u64,
    ) {
        let mut index = first;
        while index < end {
            if packets.get(index).in_flight() {
                self.lose(flow, packets, index, now);
            }
            index += 1;
        }
        self.save_cwnd(flow);
        flow.cwnd = self.inflight + flow.smss;
    }

    /* The steps of `UpdateModelAndState` (§5.2.3) */

    fn update_latest_delivery_signals(&mut self, sample: &Sample) {
        self.loss_round_start = false;
        self.bw_latest = self.bw_latest.max(sample.rate);
        self.inflight_latest = self.inflight_latest.max(sample.delivered);
        if sample.has_data && sample.prior_delivered >= self.loss_round_delivered {
            self.loss_round_delivered = self.delivered;
            self.loss_round_start = true;
        }
    }

    fn update_round(&mut self, sample: &Sample) {
        self.round_start = sample.has_data && sample.prior_delivered >= self.next_round_delivered;
        if self.round_start {
            self.start_round();
            self.round_count += 1;
            self.rounds_since_probe_up += 1;
        }
    }

    fn update_max_bw(&mut self, sample: &Sample) {
        self.update_round(sample);
        if sample.rate > 0 && (sample.rate >= self.max_bw || !sample.app_limited) {
            self.bw_current = self.bw_current.max(sample.rate);
            self.max_bw = self.bw_previous.max(self.bw_current);
        }
    }

    /// `AdaptLowerBoundsFromCongestion` (§5.5.10.3).
    fn adapt_lower_bounds(&mut self, flow: &Flow) {
        if self.phase.probing() || !self.is_loss_in_round {
            return;
        }
        if self.bw_shortterm == INFINITE {
            self.bw_shortterm = self.max_bw;
        }
        if self.inflight_shortterm == INFINITE {
            self.inflight_shortterm = flow.cwnd;
        }
        self.bw_shortterm = self.bw_latest.max(mul_div(self.bw_shortterm, 7, 10));
        self.inflight_shortterm = self
            .inflight_latest
            .max(mul_div(self.inflight_shortterm, 7, 10));
    }

    fn update_congestion_signals(&mut self, flow: &Flow, sample: &Sample) {
        self.update_max_bw(sample);
        if self.loss_round_start {
            self.adapt_lower_bounds(flow);
            self.is_loss_in_round = false;
        }
    }

    /// `UpdateACKAggregation` (§5.5.9), with the BBR.bw of the ACK before.
    fn update_ack_aggregation(&mut self, flow: &Flow, sample: &Sample, now: u64) {
        let elapsed = now.saturating_sub(self.extra_acked_start);
        let mut expected = mul_div(self.bw, elapsed, SECOND);
        if self.extra_acked_delivered <= expected {
            self.extra_acked_start = now;
            self.extra_acked_delivered = 0;
            expected = 0;
        }
        self.extra_acked_delivered += sample.newly_acked;
        let extra = self
            .extra_acked_delivered
            .saturating_sub(expected)
            .min(flow.cwnd);
        self.filter_extra_acked(extra);
    }

    /// The maximum over ten round trips, or over one before the pipe was full, this one included.
    fn filter_extra_acked(&mut self, extra: u64) {
        let slot = (self.round_count % EXTRA_ACKED_FILTER_LEN) as usize;
        if !self.round_start {
            if extra > self.extra_acked_filter[slot] {
                self.extra_acked_filter[slot] = extra;
                self.extra_acked = self.extra_acked.max(extra);
            }
        } else if self.full_bw_reached {
            self.extra_acked_filter[slot] = extra;
            self.extra_acked = largest(&self.extra_acked_filter);
        } else {
            self.extra_acked_filter = [0; EXTRA_ACKED_FILTER_LEN as usize];
            self.extra_acked_filter[slot] = extra;
            self.extra_acked = extra;
        }
    }

    /// `CheckFullBWReached` (§5.3.1.2): three rounds without a growth of 25%.
    fn check_full_bw_reached(&mut self, sample: &Sample) {
        if self.full_bw_now || !self.round_start || sample.app_limited {
            return;
        }
        if sample.rate >= self.full_bw.saturating_add(self.full_bw.div_ceil(4)) {
            self.reset_full_bw(sample.rate);
            return;
        }
        self.full_bw_count += 1;
        if self.full_bw_count >= 3 {
            self.full_bw_now = true;
            self.full_bw_reached = true;
        }
    }

    fn check_startup_high_loss(&mut self, flow: &Flow, sample: &Sample) {
        if self.full_bw_reached
            || !self.loss_round_start
            || !flow.recovering
            || self.loss_events_in_round < STARTUP_FULL_LOSS_COUNT
            || !is_inflight_too_high(sample.lost, sample.tx_in_flight)
        {
            return;
        }
        self.full_bw_reached = true;
        self.inflight_longterm = self.bdp_of(self.bw).max(self.inflight_latest);
    }

    fn check_startup_done(&mut self, flow: &Flow, sample: &Sample) {
        self.check_startup_high_loss(flow, sample);
        if matches!(self.phase, Phase::Startup) && self.full_bw_reached {
            // `EnterDrain`.
            self.phase = Phase::Drain;
            self.drain_start_round = self.round_count;
        }
    }

    fn check_drain_done(&mut self, flow: &Flow, now: u64) {
        if matches!(self.phase, Phase::Drain)
            && (self.inflight <= self.inflight_for(flow.smss, self.bw)
                || self.round_count > self.drain_start_round + 3)
        {
            self.start_probe_bw_down(flow, now);
        }
    }

    fn probe_inflight_longterm_upward(&mut self, flow: &Flow, sample: &Sample) {
        if !self.is_cwnd_limited() || flow.cwnd < self.inflight_longterm {
            return;
        }
        self.bw_probe_up_acked += sample.newly_acked;
        if self.bw_probe_up_acked >= self.probe_up_acked_per_inc {
            let delta = self.bw_probe_up_acked / self.probe_up_acked_per_inc;
            self.bw_probe_up_acked -= delta * self.probe_up_acked_per_inc;
            self.inflight_longterm += delta * flow.smss;
        }
        if self.round_start {
            self.raise_inflight_longterm_slope(flow);
        }
    }

    /// `AdaptLongTermModel` (§5.3.3.9). Whether it has decided the next state.
    fn adapt_long_term_model(&mut self, flow: &Flow, sample: &Sample) -> bool {
        if self.is_bw_probe_stopping && self.round_start {
            self.check_probe_loss = false;
            self.is_bw_probe_stopping = false;
            if self.phase.in_probe_bw() {
                if !sample.app_limited {
                    // `AdvanceMaxBwFilter`. BBR.max_bw changes only with the next sample.
                    self.bw_previous = self.bw_current;
                    self.bw_current = 0;
                }
                if self.prev_probe_precautionary && !self.prev_probe_too_high {
                    self.start_probe_bw_refill();
                    return true;
                }
            }
        }
        if self.inflight_longterm != INFINITE
            && !is_inflight_too_high(sample.lost, sample.tx_in_flight)
        {
            self.inflight_longterm = self.inflight_longterm.max(sample.tx_in_flight);
            if matches!(self.phase, Phase::Up) {
                self.probe_inflight_longterm_upward(flow, sample);
            }
        }
        false
    }

    /// `IsTimeToProbeBW` (§5.3.3.8.3): the wait is over, or 63 round trips or as many as the target
    /// has segments.
    fn is_time_to_probe_bw(&self, flow: &Flow, now: u64) -> bool {
        now > self.cycle_stamp + self.bw_probe_wait
            || self.rounds_since_probe_up >= MAX_PROBE_ROUNDS
            || self.rounds_since_probe_up * flow.smss >= self.target_inflight(flow)
    }

    fn is_time_to_cruise(&self, smss: u64) -> bool {
        self.inflight <= self.inflight_with_headroom(smss)
            && self.inflight <= self.inflight_for(smss, self.max_bw)
    }

    /// `IsTimeToGoDown`. `found` is C.inflight before this ACK.
    fn is_time_to_go_down(&mut self, flow: &Flow, sample: &Sample, found: u64) -> bool {
        if self.prev_probe_too_high && found + flow.smss > self.inflight_longterm {
            // One more segment would exceed the limit of the last probe.
            self.prev_probe_precautionary = true;
            return true;
        }
        if self.is_cwnd_limited() && flow.cwnd >= self.inflight_longterm {
            self.reset_full_bw(sample.rate);
            return false;
        }
        self.full_bw_now
    }

    fn update_probe_bw_cycle_phase(&mut self, flow: &Flow, sample: &Sample, found: u64, now: u64) {
        if !sample.has_data || !self.full_bw_reached || self.adapt_long_term_model(flow, sample) {
            return;
        }
        match self.phase {
            Phase::Down => {
                if self.is_time_to_probe_bw(flow, now) {
                    self.start_probe_bw_refill();
                } else if self.is_time_to_cruise(flow.smss) {
                    self.phase = Phase::Cruise;
                }
            }
            Phase::Cruise => {
                if self.is_time_to_probe_bw(flow, now) {
                    self.start_probe_bw_refill();
                }
            }
            Phase::Refill => {
                if self.round_start {
                    self.check_probe_loss = true;
                    self.start_probe_bw_up(flow, sample.rate);
                }
            }
            Phase::Up => {
                if self.is_time_to_go_down(flow, sample, found) {
                    self.prev_probe_too_high = false;
                    self.start_probe_bw_down(flow, now);
                }
            }
            Phase::Startup | Phase::Drain | Phase::ProbeRtt => {}
        }
    }

    fn update_min_rtt(&mut self, flow: &Flow, sample: &Sample, now: u64) {
        self.min_rtt_expired = now > self.min_rtt_stamp + MIN_RTT_FILTER_LEN;
        if self.min_rtt_expired {
            // Half a BDP with the RTT of before.
            self.probe_rtt_cwnd = self.bdp_multiple(flow.smss, self.bw, 50);
        }
        if sample.has_data && (sample.rtt < self.min_rtt || self.min_rtt_expired) {
            self.min_rtt = sample.rtt;
            self.min_rtt_stamp = now;
        }
    }

    /// `ProbeRTTCwnd` (§5.6.4.5).
    fn probe_rtt_cwnd_now(&self, smss: u64) -> u64 {
        self.bdp_multiple(smss, self.bw, 50)
            .min(self.probe_rtt_cwnd)
            .max(4 * smss)
    }

    /// `CheckProbeRTTDone` with `ExitProbeRTT` (§§5.3.4.3 and 5.3.4.4).
    fn check_probe_rtt_done(&mut self, flow: &mut Flow, now: u64) {
        if !self.probe_rtt_timed || now <= self.probe_rtt_done_stamp {
            return;
        }
        self.min_rtt_stamp = now;
        self.restore_cwnd(flow);
        self.reset_short_term_model();
        if self.full_bw_reached {
            self.start_probe_bw_down(flow, now);
            self.phase = Phase::Cruise;
        } else {
            self.phase = Phase::Startup;
        }
    }

    fn handle_probe_rtt(&mut self, flow: &mut Flow, now: u64) {
        self.mark_connection_app_limited();
        if self.probe_rtt_timed {
            if self.round_start {
                self.probe_rtt_round_done = true;
            }
            if self.probe_rtt_round_done {
                self.check_probe_rtt_done(flow, now);
            }
        } else if self.inflight <= self.probe_rtt_cwnd_now(flow.smss) {
            self.probe_rtt_timed = true;
            self.probe_rtt_done_stamp = now + PROBE_RTT_DURATION;
            self.probe_rtt_round_done = false;
            self.start_round();
        }
    }

    fn check_probe_rtt(&mut self, flow: &mut Flow, sample: &Sample, now: u64) {
        if !matches!(self.phase, Phase::ProbeRtt) && self.min_rtt_expired && !self.idle_restart {
            self.save_cwnd(flow);
            self.phase = Phase::ProbeRtt;
            self.probe_rtt_timed = false;
            self.is_bw_probe_stopping = true;
            self.start_round();
        }
        if matches!(self.phase, Phase::ProbeRtt) {
            self.handle_probe_rtt(flow, now);
        }
        if sample.delivered > 0 {
            self.idle_restart = false;
        }
    }

    fn advance_latest_delivery_signals(&mut self, sample: &Sample) {
        if self.loss_round_start {
            self.bw_latest = sample.rate;
            self.inflight_latest = sample.delivered;
            self.loss_events_in_round = 0;
        }
    }

    fn update_model_and_state(&mut self, flow: &mut Flow, sample: &Sample, found: u64, now: u64) {
        self.update_latest_delivery_signals(sample);
        self.update_congestion_signals(flow, sample);
        self.update_ack_aggregation(flow, sample, now);
        self.check_full_bw_reached(sample);
        self.check_startup_done(flow, sample);
        self.check_drain_done(flow, now);
        self.update_probe_bw_cycle_phase(flow, sample, found, now);
        self.update_min_rtt(flow, sample, now);
        self.check_probe_rtt(flow, sample, now);
        self.advance_latest_delivery_signals(sample);
        // `BoundBWForModel`.
        self.bw = self.max_bw.min(self.bw_shortterm);
    }

    /* The control parameters (§5.6) */

    fn init_pacing_rate(&mut self, smss: u64, rtt: u64) {
        self.pacing_rate = mul_div(277 * initial_cwnd(smss), SECOND, 100 * rtt);
    }

    fn set_pacing_rate_with_gain(&mut self, gain: u64) {
        let rate = mul_div(self.bw, gain * PACING_PERCENT, 10_000).max(1);
        if self.full_bw_reached || rate > self.pacing_rate {
            self.pacing_rate = rate;
        }
    }

    /// 1 ms of data, at most 64 KiB and at least two segments.
    fn set_send_quantum(&mut self, smss: u64) {
        self.send_quantum = (self.pacing_rate / (SECOND / MILLI))
            .min(MAX_QUANTUM)
            .max(2 * smss);
    }

    fn bound_cwnd_for_model(&self, flow: &mut Flow) {
        let cap = match self.phase {
            Phase::Down | Phase::Refill | Phase::Up => self.inflight_longterm,
            Phase::Cruise | Phase::ProbeRtt => self.inflight_with_headroom(flow.smss),
            Phase::Startup | Phase::Drain => INFINITE,
        };
        let cap = cap.min(self.inflight_shortterm).max(4 * flow.smss);
        flow.cwnd = flow.cwnd.min(cap);
    }

    /// `SetCwnd` (§5.6.4.6), with `UpdateMaxInflight` and the bounds.
    fn set_cwnd(&self, flow: &mut Flow, sample: &Sample) {
        let gained = self.bdp_multiple(flow.smss, self.bw, self.phase.cwnd_gain());
        let max_inflight =
            self.quantization_budget(flow.smss, gained.saturating_add(self.extra_acked));
        let grown = flow.cwnd + sample.newly_acked;
        if self.full_bw_reached {
            flow.cwnd = grown.min(max_inflight);
        } else if flow.cwnd < max_inflight || self.delivered < initial_cwnd(flow.smss) {
            flow.cwnd = grown;
        }
        flow.cwnd = flow.cwnd.max(4 * flow.smss);
        if matches!(self.phase, Phase::ProbeRtt) {
            flow.cwnd = flow.cwnd.min(self.probe_rtt_cwnd_now(flow.smss));
        }
        self.bound_cwnd_for_model(flow);
    }

    /// `UpdateOnACK` (§5.2.3), after the deliveries, the losses and the recovery of this ACK.
    /// `found` is C.inflight before it.
    pub fn update_on_ack(&mut self, flow: &mut Flow, sample: &mut Sample, found: u64, now: u64) {
        self.generate_rate_sample(sample);
        let first = self.min_rtt == INFINITE;
        self.update_model_and_state(flow, sample, found, now);
        if first && sample.has_data {
            self.init_pacing_rate(flow.smss, sample.rtt);
        }
        self.set_pacing_rate_with_gain(self.phase.pacing_gain());
        self.set_send_quantum(flow.smss);
        self.set_cwnd(flow, sample);
    }

    /* Sending */

    /// The window has room for a whole segment.
    pub fn has_room(&self, flow: &Flow) -> bool {
        self.inflight + flow.smss <= flow.cwnd
    }

    /// The first nanosecond at which pacing lets the next packet leave.
    pub fn departure(&self) -> u64 {
        self.next_send.div_ceil(TICK)
    }

    /// After each event: if there is no room for another segment, the window is fully used.
    pub fn note_full_window(&mut self, flow: &Flow) {
        if !self.has_room(flow) {
            self.cwnd_limited = self.delivered + self.inflight;
        }
    }

    /// `HandleRestartFromIdle` (§5.4.1).
    fn handle_restart_from_idle(&mut self, flow: &mut Flow, now: u64) {
        if self.inflight != 0 || self.app_limited == 0 {
            return;
        }
        self.idle_restart = true;
        self.extra_acked_start = now;
        if self.phase.in_probe_bw() {
            self.set_pacing_rate_with_gain(100);
        } else if matches!(self.phase, Phase::ProbeRtt) {
            self.check_probe_rtt_done(flow, now);
        }
    }

    /// The clock of the pacer (§5.6.2) after a packet that leaves at `now`. A packet that waited for
    /// its time goes on from that time, with the fraction of a nanosecond.
    fn next_send_after(&self, size: u64, now: u64) -> u64 {
        let from = if self.departure() < now {
            now * TICK
        } else {
            self.next_send
        };
        from + mul_div_up(size, SECOND * TICK, self.pacing_rate).max(TICK)
    }

    /// Packet `index` leaves at `now`: `OnTransmit` (§5.2.2), the pacer and `OnPacketSent`
    /// (§4.1.2.2). `again` says that it was sent before. `first` is the packet at SND.UNA.
    pub fn send(
        &mut self,
        flow: &mut Flow,
        packets: &mut Packets,
        first: u64,
        index: u64,
        again: bool,
        now: u64,
    ) {
        let size = packet_size(flow, index);
        self.handle_restart_from_idle(flow, now);
        self.next_send = self.next_send_after(size, now);
        if self.inflight == 0 {
            self.first_send_time = now;
            self.delivered_time = now;
        }
        packets.reserve(index + 1 - first);
        let packet = packets.get(index);
        // RFC 6675 can send a packet again that is not lost. It is in flight once.
        if !again || !packet.in_flight() {
            self.inflight += size;
        }
        if again && packet.is_lost() && !packet.is_delivered() {
            self.waiting = self.waiting.saturating_sub(1);
        }
        packets.set(
            index,
            Packet {
                send_time: now,
                first_send_time: self.first_send_time,
                delivered_time: self.delivered_time,
                delivered: self.delivered,
                lost: self.lost,
                word: Packet::word(self.inflight, self.app_limited != 0, again),
            },
        );
    }
}
