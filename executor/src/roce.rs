//! Go-back-N reliability and LeanGuard transition records for RoCE queue pairs.
//!
//! A queue pair (`FlowGeneratorKind::Roce`) paces at a fixed rate or uses Mellanox-form DCQCN.
//! The DCQCN controller takes congestion feedback from the ECN echo of ACKs and NACKs and emits
//! [`crate::DcqcnTransitionRecord`]s. Scalar and CPU use the same rules below for pacer status,
//! restart timing and receiver decisions.
//!
//! A PSN is the byte offset of a packet's first byte. Packet `psn` is
//! `min(mtu_bytes, total_bytes - psn)` bytes, every PSN the sender can name is a packet boundary,
//! and so a retransmission is a pure function of its PSN: no segment ledger exists.

use crate::{
    EventKey, FlowGeneratorState, FlowId, GeneratorStatus, NodeId, PayloadId, RoceGenerator,
    RoceReceiverState,
};

/// The size of packet `psn` of a queue pair.
pub(crate) const fn packet_size(roce: &RoceGenerator, psn: u64) -> u64 {
    let remaining = roce.pacer.total_bytes - psn;
    if roce.pacer.mtu_bytes < remaining {
        roce.pacer.mtu_bytes
    } else {
        remaining
    }
}

/// Credit quanta a packet of `size_bytes` costs (the DCQCN pacer's denominator is always one).
const fn packet_cost(size_bytes: u64) -> u128 {
    size_bytes as u128 * 8 * 1_000_000_000
}

/// The status of an armed pacer's pending tick: `Scheduled` when one more tick of credit at the
/// controller's current rate covers the next packet, else `Blocked`. A pending tick with nothing
/// left to send (an ACK moved `next_psn` to the end while it waited) will send nothing.
pub(crate) fn armed_status(sender: &RoceGenerator) -> GeneratorStatus {
    if sender.next_psn >= sender.pacer.total_bytes || window_bound(sender) {
        return GeneratorStatus::Blocked;
    }
    let tick = u128::from(sender.controller.current_rate_bps)
        * u128::from(sender.pacer.pacing_interval_ns);
    let covered = sender
        .pacer
        .credit_quanta
        .checked_add(tick)
        .is_some_and(|credit| credit >= packet_cost(packet_size(sender, sender.next_psn)));
    if covered {
        GeneratorStatus::Scheduled
    } else {
        GeneratorStatus::Blocked
    }
}

/// Why a tick parked without adding pacing credit. The host checks for a PFC pause or
/// insufficient link credits before testing the queue pair's window.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TickPark {
    ClassPaused,
    WindowBlocked,
}

/// The queue pair's window at the current rate, or `None` when disabled. A fixed window holds
/// `window_bytes`. A variable window uses `max(1, floor(window_bytes * R_C / R_max))` (SimAI
/// `GetWin`). The `u128` product avoids overflow even when the two factors would overflow
/// SimAI's `u64`. The result never exceeds `window_bytes` because `R_C <= R_max`.
pub(crate) fn window_bytes(sender: &RoceGenerator) -> Option<u64> {
    window_bytes_at_rate(sender, sender.controller.current_rate_bps)
}

fn window_bytes_at_rate(roce: &RoceGenerator, rate_bps: u64) -> Option<u64> {
    if roce.window_bytes == 0 {
        return None;
    }
    if !roce.variable_window {
        return Some(roce.window_bytes);
    }
    let scaled = u128::from(roce.window_bytes) * u128::from(rate_bps)
        / u128::from(roce.controller.config.maximum_rate_bps.max(1));
    Some(u64::try_from(scaled).unwrap_or(u64::MAX).max(1))
}

/// A send may cross the window, and the last packet always triggers an ACK.
/// Use the static rates even on reload. The first group starts at the initial rate.
/// Later groups must fit even after a cut, since a parked sender earns no credit.
pub(crate) fn can_reach_acks(sender: &RoceGenerator, cadence: u64) -> bool {
    if cadence == 1 || sender.rto_ns != 0 {
        return true;
    }
    let config = &sender.controller.config;
    let Some(initial) = window_bytes_at_rate(sender, config.initial_rate_bps) else {
        return true;
    };
    let mtu = sender.pacer.mtu_bytes;
    let packets = sender.pacer.total_bytes.div_ceil(mtu);
    if initial.div_ceil(mtu) < cadence.min(packets) {
        return false;
    }
    if !sender.variable_window || packets <= cadence {
        return true;
    }
    let floor = crate::dcqcn::dcqcn_rate_floor_bps(config.minimum_rate_bps);
    window_bytes_at_rate(sender, floor)
        .is_none_or(|window| window.div_ceil(mtu) >= cadence.min(packets.saturating_sub(cadence)))
}

/// The window binds when `next_psn - snd_una >= w` (SimAI `IsWinBound`).
pub(crate) fn window_bound(sender: &RoceGenerator) -> bool {
    window_bytes(sender)
        .is_some_and(|window| sender.next_psn.saturating_sub(sender.snd_una) >= window)
}

/// The status a queue pair holds after a transition that leaves its pacer as it is: `Finished`
/// once every byte is acknowledged, the armed tick's prediction, or the parked status unchanged
/// (`Blocked` while waiting for feedback, `Stopped` beyond the stop time).
#[inline(always)]
pub(crate) fn settled_status(
    sender: &RoceGenerator,
    parked_status: GeneratorStatus,
) -> GeneratorStatus {
    if sender.snd_una >= sender.pacer.total_bytes {
        GeneratorStatus::Finished
    } else if sender.pacer_armed {
        armed_status(sender)
    } else {
        parked_status
    }
}

/// The first pacing grid point strictly after a rewind at `now_ns`, or `None` on overflow.
/// The pacer earns no credit while parked. For a window-parked pacer, `scalar::restart_roce_pacer`
/// handles ACKs and NACKs separately. Feedback can rearm the tick at the pacing floor or,
/// strictly after the floor, restart immediately and anchor a new grid at the feedback time.
pub(crate) fn restart_time_ns(sender: &RoceGenerator, now_ns: u64) -> Option<u64> {
    let first = sender.pacer.first_pacing_time_ns;
    let interval = sender.pacer.pacing_interval_ns;
    if now_ns < first {
        return Some(first);
    }
    let elapsed_ticks = (now_ns - first) / interval;
    elapsed_ticks
        .checked_add(1)
        .and_then(|ticks| ticks.checked_mul(interval))
        .and_then(|offset| first.checked_add(offset))
}

/// The receiver's response to one data arrival.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoceReceiverAction {
    /// A cumulative ACK: the cadence was reached or the last byte arrived.
    Ack = 0,
    /// A cumulative ACK answering a packet below the frontier.
    DuplicateAck = 1,
    /// A NACK for the frontier: an out-of-order packet, admitted by the rate limit.
    Nack = 2,
    /// An out-of-order packet whose NACK the rate limit suppressed.
    NackSuppressed = 3,
    /// No feedback: an in-order packet below the ACK cadence, or a silently dropped duplicate.
    None = 4,
}

impl RoceReceiverAction {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Ack => "ack",
            Self::DuplicateAck => "duplicate_ack",
            Self::Nack => "nack",
            Self::NackSuppressed => "nack_suppressed",
            Self::None => "none",
        }
    }

    /// Whether the action sends a feedback packet (an ACK or a NACK).
    pub const fn sends_feedback(self) -> bool {
        matches!(self, Self::Ack | Self::DuplicateAck | Self::Nack)
    }
}

/// Applies the Go-back-N receiver to one data arrival of `size_bytes` at `psn`, at `now_ns`.
///
/// In-order arrivals advance the frontier and trigger an ACK every `ack_every_packets` packets
/// and at the last byte. A duplicate below the frontier triggers an ACK only if `duplicate_ack`
/// is set. The receiver drops packets above the frontier and sends a NACK unless it already
/// sent one for the same expected PSN less than `nack_interval_ns` ago. Every ACK or NACK
/// carries the frontier and restarts the cadence.
pub(crate) fn receive(
    receiver: &mut RoceReceiverState,
    psn: u64,
    size_bytes: u64,
    now_ns: u64,
) -> RoceReceiverAction {
    let action = if psn == receiver.expected_psn {
        receiver.expected_psn += size_bytes;
        receiver.packets_since_ack += 1;
        if receiver.packets_since_ack >= receiver.ack_every_packets
            || receiver.expected_psn == receiver.total_bytes
        {
            RoceReceiverAction::Ack
        } else {
            RoceReceiverAction::None
        }
    } else if psn < receiver.expected_psn {
        if receiver.duplicate_ack {
            RoceReceiverAction::DuplicateAck
        } else {
            RoceReceiverAction::None
        }
    } else {
        // A repeat's earliest time beyond `u64::MAX` is never reached, as for the CNP interval.
        let admitted = receiver.last_nack.is_none_or(|mark| {
            mark.expected_psn != receiver.expected_psn
                || mark
                    .time_ns
                    .checked_add(receiver.nack_interval_ns)
                    .is_some_and(|earliest| now_ns >= earliest)
        });
        if admitted {
            receiver.last_nack = Some(crate::RoceNackMark {
                expected_psn: receiver.expected_psn,
                time_ns: now_ns,
            });
            RoceReceiverAction::Nack
        } else {
            RoceReceiverAction::NackSuppressed
        }
    };
    if action.sends_feedback() {
        receiver.packets_since_ack = 0;
    }
    action
}

/// The DCQCN notification point of an unreliable DCQCN flow's data arrival: a CE-marked packet
/// admitted by the CNP interval sends a CNP. (A queue pair echoes ECN on its ACKs instead.)
pub(crate) fn notification_point_sends_cnp(
    np: &mut crate::DcqcnReceiverState,
    now_ns: u64,
    congestion_experienced: bool,
) -> bool {
    let interval_open = np.last_cnp_time_ns.is_none_or(|last| {
        last.checked_add(np.cnp_interval_ns)
            .is_some_and(|earliest| now_ns >= earliest)
    });
    if !congestion_experienced || !interval_open {
        return false;
    }
    np.last_cnp_time_ns = Some(now_ns);
    true
}

/// A queue pair's pacer as the sender CSV names it.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RocePacerState {
    /// One pacing tick is pending.
    Armed = 0,
    /// No tick is pending: everything is sent, or the pair finished.
    Parked = 1,
    /// The next tick lies beyond the stop time.
    Stopped = 2,
}

impl RocePacerState {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Armed => "armed",
            Self::Parked => "parked",
            Self::Stopped => "stopped",
        }
    }
}

/// The sender state one record compares before and after a transition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceSenderView {
    pub next_psn: u64,
    pub snd_una: u64,
    /// The high-water mark: first transmissions only.
    pub bytes_emitted: u64,
    pub packets_emitted: u64,
    pub credit_quanta: u128,
    /// `None` while no retransmission timeout is armed.
    pub rto_deadline_ns: Option<u64>,
    pub pacer: RocePacerState,
    /// The pending tick's time while armed, or the beyond-stop tick while stopped.
    pub next_tick_ns: Option<u64>,
    pub status: GeneratorStatus,
    /// The pacing grid's anchor, `RocePacer::first_pacing_time_ns`. An ACK or NACK that restarts
    /// a window-parked pacer strictly after its pacing floor sets the anchor to the feedback
    /// time. The field fits in the view's tail padding.
    pub grid_anchor_ns: u64,
}

impl RoceSenderView {
    pub(crate) fn of(generator: &FlowGeneratorState, sender: &RoceGenerator) -> Self {
        let pacer = if sender.pacer_armed {
            RocePacerState::Armed
        } else if generator.next_emission.status == GeneratorStatus::Stopped {
            RocePacerState::Stopped
        } else {
            RocePacerState::Parked
        };
        Self {
            next_psn: sender.next_psn,
            snd_una: sender.snd_una,
            bytes_emitted: generator.bytes_emitted,
            packets_emitted: generator.packets_emitted,
            credit_quanta: sender.pacer.credit_quanta,
            rto_deadline_ns: (sender.rto_ns != 0 && sender.snd_una < generator.bytes_emitted)
                .then_some(sender.rto_deadline_ns),
            pacer,
            next_tick_ns: (pacer != RocePacerState::Parked)
                .then_some(generator.next_emission.departure_time_ns),
            status: generator.next_emission.status,
            grid_anchor_ns: sender.pacer.first_pacing_time_ns,
        }
    }
}

/// The sender transitions of the schema's `kind` column.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoceSenderKind {
    Tick = 0,
    Ack = 1,
    Nack = 2,
    Timeout = 3,
    /// A host RESUME or credit return restarted a pacer blocked at host egress.
    Resume = 4,
}

impl RoceSenderKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Tick => "tick",
            Self::Ack => "ack",
            Self::Nack => "nack",
            Self::Timeout => "timeout",
            Self::Resume => "resume",
        }
    }
}

/// The data packet a pacing tick sent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceEmission {
    pub psn: u64,
    pub bytes: u64,
    pub retransmission: bool,
    pub payload: PayloadId,
}

/// One transition of a queue pair's sender (`roce_sender_transitions_csv`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceSenderRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub flow: FlowId,
    pub kind: RoceSenderKind,
    /// A tick blocked by host-link PFC or insufficient link credits.
    pub class_paused: bool,
    /// A tick that found the queue pair's window closed.
    pub window_blocked: bool,
    /// The queue pair's data priority.
    pub data_class: u8,
    pub mtu_bytes: u64,
    pub total_bytes: u64,
    pub pacing_interval_ns: u64,
    pub rto_ns: u64,
    /// Window size in bytes (zero disables the window). When `variable_window` is set, the
    /// controller's maximum rate supplies the denominator for scaling.
    pub window_bytes: u64,
    pub variable_window: bool,
    pub maximum_rate_bps: u64,
    /// The configured rate before the first controller feedback. This lets the checker verify
    /// the rate even when the pair has no DCQCN row.
    pub initial_rate_bps: u64,
    /// A fixed-rate pair has no DCQCN rows and uses `initial_rate_bps` throughout.
    pub congestion_control: crate::RoceCongestionControl,
    /// The controller rate a tick credited, for a tick that credited one.
    pub rate_bps: Option<u64>,
    /// The ACK or NACK value of an `ack` or `nack` transition.
    pub input_acknowledgment: Option<u64>,
    /// The ECN echo carried by the incoming ACK or NACK.
    pub input_ce_echo: Option<bool>,
    pub emitted: Option<RoceEmission>,
    pub before: RoceSenderView,
    pub after: RoceSenderView,
    /// The earliest rate-changing instant after materialization and any `on_feedback` call,
    /// or `u64::MAX` when none is armed (`DcqcnController::due_ns`).
    pub controller_due_ns: u64,
}

/// The receiver state one record compares before and after an arrival.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceReceiverView {
    pub expected_psn: u64,
    pub packets_since_ack: u64,
    pub last_nack_psn: Option<u64>,
    pub last_nack_time_ns: Option<u64>,
}

impl RoceReceiverView {
    pub(crate) fn of(receiver: &RoceReceiverState) -> Self {
        Self {
            expected_psn: receiver.expected_psn,
            packets_since_ack: receiver.packets_since_ack,
            last_nack_psn: receiver.last_nack.map(|mark| mark.expected_psn),
            last_nack_time_ns: receiver.last_nack.map(|mark| mark.time_ns),
        }
    }
}

/// One data arrival at a queue pair's receiver (`roce_receiver_transitions_csv`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceReceiverRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub flow: FlowId,
    pub total_bytes: u64,
    pub ack_every_packets: u64,
    pub nack_interval_ns: u64,
    pub duplicate_ack: bool,
    pub ack_size_bytes: u64,
    pub packet_psn: u64,
    pub packet_bytes: u64,
    pub packet_sent_time_ns: u64,
    pub packet_retransmission: bool,
    pub packet_ce: bool,
    pub action: RoceReceiverAction,
    /// The frontier an ACK or NACK carried.
    pub feedback_acknowledgment: Option<u64>,
    pub feedback_payload: Option<PayloadId>,
    /// The ACK or NACK echoes the CE mark of the packet that triggered it.
    pub feedback_ce_echo: Option<bool>,
    pub before: RoceReceiverView,
    pub after: RoceReceiverView,
}

/// One queue-pair reliability transition: exactly one per event that touches a pair's sender or
/// receiver reliability state. Sender and receiver events run on different LPs, so the event key
/// alone orders them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoceTransitionRecord {
    Sender(RoceSenderRecord),
    Receiver(RoceReceiverRecord),
}

impl RoceTransitionRecord {
    pub const fn key(&self) -> EventKey {
        match self {
            Self::Sender(record) => record.key,
            Self::Receiver(record) => record.key,
        }
    }

    pub const fn flow(&self) -> FlowId {
        match self {
            Self::Sender(record) => record.flow,
            Self::Receiver(record) => record.flow,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        RoceReceiverAction, armed_status, receive, restart_time_ns, window_bound, window_bytes,
    };
    use crate::{FlowId, GeneratorStatus, RoceNackMark, RoceReceiverState};

    /// A queue pair with a window, at controller rate `current` of `maximum`.
    fn windowed(
        window: u64,
        variable_window: bool,
        current: u64,
        maximum: u64,
    ) -> crate::RoceGenerator {
        let config = crate::DcqcnControllerConfig {
            initial_rate_bps: maximum,
            minimum_rate_bps: 3,
            maximum_rate_bps: maximum,
            additive_rate_bps: 1,
            hyper_rate_bps: 1,
            g_q63: 1,
            alpha_interval_ns: 1,
            decrease_interval_ns: 1,
            increase_interval_ns: 1,
            fast_recovery_steps: 1,
            clamp_target_rate: false,
        };
        let mut controller = crate::DcqcnController::pristine(config);
        controller.current_rate_bps = current;
        crate::RoceGenerator {
            pacer: crate::RocePacer {
                first_pacing_time_ns: 0,
                pacing_interval_ns: 1,
                mtu_bytes: 1_000,
                total_bytes: 10_000,
                credit_quanta: 0,
            },
            controller,
            pacing_timer_payload: crate::PayloadId(0),
            next_psn: 0,
            snd_una: 0,
            rto_deadline_ns: 0,
            rto_ns: 0,
            pacer_armed: true,
            window_bytes: window,
            variable_window,
            window_parked: false,
            congestion_control: crate::RoceCongestionControl::Dcqcn,
        }
    }

    #[test]
    fn restart_is_strictly_after_now_or_reports_an_unrepresentable_time() {
        let mut sender = windowed(0, false, 100, 100);
        for (first, interval, now, tick) in [
            (10, 3, 0, Some(10)),
            (10, 3, 10, Some(13)),
            (10, 3, 15, Some(16)),
            (0, 1, u64::MAX - 1, Some(u64::MAX)),
            (0, 1, u64::MAX, None),                // period count
            (0, 2, u64::MAX - 1, None),            // offset
            (u64::MAX - 9, 5, u64::MAX - 4, None), // anchor plus offset
        ] {
            sender.pacer.first_pacing_time_ns = first;
            sender.pacer.pacing_interval_ns = interval;
            assert_eq!(restart_time_ns(&sender, now), tick);
        }
    }

    #[test]
    fn the_window_is_fixed_or_scaled_by_the_rate_floored_and_at_least_one() {
        assert_eq!(window_bytes(&windowed(0, false, 5, 10)), None);
        assert_eq!(window_bytes(&windowed(8_000, false, 5, 10)), Some(8_000));
        assert_eq!(window_bytes(&windowed(8_000, true, 5, 10)), Some(4_000));
        assert_eq!(window_bytes(&windowed(8_001, true, 1, 3)), Some(2_667));
        assert_eq!(window_bytes(&windowed(7, true, 1, 100)), Some(1));
        // 10^8 B at 4 x 10^11 b/s is a 4 x 10^19 product, past u64 (SimAI's u64 product wraps).
        let maximum = 400_000_000_000;
        assert_eq!(
            window_bytes(&windowed(100_000_000, true, maximum - 1, maximum)),
            Some(99_999_999)
        );
    }

    #[test]
    fn a_closed_window_predicts_blocked_whatever_the_credit() {
        let mut roce = windowed(2_000, false, 10, 10);
        roce.next_psn = 2_000;
        roce.pacer.credit_quanta = u128::MAX / 2;
        assert!(window_bound(&roce));
        assert_eq!(armed_status(&roce), GeneratorStatus::Blocked);
        roce.snd_una = 1_000;
        assert!(!window_bound(&roce));
        assert_eq!(armed_status(&roce), GeneratorStatus::Scheduled);
        roce.window_bytes = 0;
        roce.snd_una = 0;
        assert!(!window_bound(&roce), "no window never binds");
    }

    fn receiver(ack_every_packets: u64, duplicate_ack: bool) -> RoceReceiverState {
        RoceReceiverState {
            flow: FlowId(0),
            total_bytes: 2_500,
            expected_psn: 0,
            ack_every_packets,
            packets_since_ack: 0,
            ack_size_bytes: 64,
            nack_interval_ns: 100,
            last_nack: None,
            duplicate_ack,
        }
    }

    #[test]
    fn the_receiver_acks_on_cadence_and_at_the_last_byte() {
        let mut state = receiver(2, true);
        assert_eq!(receive(&mut state, 0, 1_000, 1), RoceReceiverAction::None);
        assert_eq!(
            receive(&mut state, 1_000, 1_000, 2),
            RoceReceiverAction::Ack
        );
        assert_eq!(state.packets_since_ack, 0);
        // The short last packet completes the frontier before the cadence.
        assert_eq!(receive(&mut state, 2_000, 500, 3), RoceReceiverAction::Ack);
        assert_eq!(state.expected_psn, 2_500);
    }

    #[test]
    fn duplicates_are_acked_or_dropped_silently_by_profile() {
        let mut acking = receiver(4, true);
        acking.expected_psn = 2_000;
        acking.packets_since_ack = 1;
        assert_eq!(
            receive(&mut acking, 1_000, 1_000, 5),
            RoceReceiverAction::DuplicateAck
        );
        assert_eq!(acking.packets_since_ack, 0);
        let mut silent = receiver(4, false);
        silent.expected_psn = 2_000;
        assert_eq!(receive(&mut silent, 0, 1_000, 5), RoceReceiverAction::None);
        assert_eq!(silent.expected_psn, 2_000);
    }

    /// If the earliest repeat NACK would fall beyond `u64::MAX`, the receiver suppresses it
    /// for the rest of the run, just as a notification point suppresses a CNP on overflow.
    #[test]
    fn a_nack_interval_beyond_u64_never_expires() {
        let mut state = receiver(1, true);
        state.nack_interval_ns = u64::MAX - 5;
        assert_eq!(
            receive(&mut state, 1_000, 1_000, 10),
            RoceReceiverAction::Nack
        );
        assert_eq!(
            receive(&mut state, 2_000, 500, u64::MAX),
            RoceReceiverAction::NackSuppressed
        );
    }

    #[test]
    fn nacks_are_rate_limited_per_expected_psn() {
        let mut state = receiver(1, true);
        assert_eq!(
            receive(&mut state, 1_000, 1_000, 10),
            RoceReceiverAction::Nack
        );
        assert_eq!(
            state.last_nack,
            Some(RoceNackMark {
                expected_psn: 0,
                time_ns: 10
            })
        );
        // The same expected PSN within the interval is suppressed; at the interval's end it is
        // admitted again.
        assert_eq!(
            receive(&mut state, 2_000, 500, 109),
            RoceReceiverAction::NackSuppressed
        );
        assert_eq!(
            receive(&mut state, 2_000, 500, 110),
            RoceReceiverAction::Nack
        );
        // A new frontier is NACKed at once.
        assert_eq!(receive(&mut state, 0, 1_000, 111), RoceReceiverAction::Ack);
        assert_eq!(
            receive(&mut state, 2_000, 500, 112),
            RoceReceiverAction::Nack
        );
        assert_eq!(state.expected_psn, 1_000);
    }
}
