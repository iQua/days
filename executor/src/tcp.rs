//! Days TCP v1 — RFC 5681 startup, RFC 6582 NewReno and RFC 9438 CUBIC.
//! RFC 8257 DCTCP counts marked bytes over the same Reno stream.
//!
//! Windows use bytes (Reno) or decimal nanosegments (CUBIC). Convert bytes before
//! applying ratios, truncate each division and cubic magnitude toward zero, and
//! floor K in ns. Both senders use Reno startup, switching at equality. This
//! closed-loop model has data ready until the last send and no application pauses.
//! It uses the RFC 6582 full-ACK option 2, rearms on every advancing ACK and
//! leaves Limited Transmit off. The first two duplicates grant no credit.
//!
//! Sequence numbers are byte offsets. A nonzero recovery high is the *exclusive*
//! end of the flight at fast retransmit or timeout. Equality ends recovery but
//! only progress beyond that point releases the next fast retransmit.

/// Number of fixed-point CUBIC window units in one MSS-sized segment.
pub const CUBIC_WINDOW_SCALE: u64 = 1_000_000_000;

#[cfg(test)]
const NANOS_PER_SECOND: u64 = 1_000_000_000;
const CUBIC_MAX_SEGMENTS: u64 = 2_000_000;
pub(crate) const CUBIC_MAX_WINDOW_SCALED: u64 = CUBIC_MAX_SEGMENTS * CUBIC_WINDOW_SCALE;
const INITIAL_SSTHRESH_BYTES: u64 = 65_535;
pub(crate) const MIN_RTO_NS: u64 = 1_000_000_000;
pub(crate) const MAX_RTO_NS: u64 = 60_000_000_000;
const RTO_CLOCK_GRANULARITY_NS: u64 = 1_000_000;

/// RFC 8257 §4.2, one in the DCTCP fixed-point representation.
pub const DCTCP_SCALE: u64 = 65_536;

/// One observation window, stored beside Reno inside the existing controller union.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DctcpWindow {
    pub alpha: u64,
    pub window_end: u64,
    pub bytes_acked: u64,
    pub bytes_marked: u64,
}

impl DctcpWindow {
    pub(crate) fn valid(self, una: u64, nxt: u64) -> bool {
        self.alpha <= DCTCP_SCALE
            && self.bytes_marked <= self.bytes_acked
            && self.bytes_acked <= una
            && una <= self.window_end
            && self.window_end <= nxt
    }

    // RFC 8257 §4.2. Gain 1/16, floor each term, flush the last quantum.
    fn estimate(alpha: u64, marked: u64, total: u64) -> u64 {
        let base = if alpha < 16 { 0 } else { alpha };
        let fraction = mul_ratio(DCTCP_SCALE, marked, total.max(1));
        (base - base / 16 + fraction / 16).min(DCTCP_SCALE)
    }

    // The crossing ACK belongs to this window. Capture SND.NXT before filling.
    fn observe(&mut self, bytes: u64, ack: u64, nxt: u64, ece: bool) -> bool {
        let total = self.bytes_acked.saturating_add(bytes);
        let marked = self
            .bytes_marked
            .saturating_add(if ece { bytes } else { 0 });
        if ack <= self.window_end {
            self.bytes_acked = total;
            self.bytes_marked = marked;
            return false;
        }
        self.alpha = Self::estimate(self.alpha, marked, total);
        self.window_end = nxt;
        self.bytes_acked = 0;
        self.bytes_marked = 0;
        marked != 0
    }

    fn on_ack(&mut self, reno: &mut TcpReno, bytes: u64, ack: u64, flight: u64, ece: bool) {
        let nxt = ack.saturating_add(flight.saturating_sub(bytes));
        if self.observe(bytes, ack, nxt, ece)
            && reno.recovery_high_sequence == 0
            && reno.phase != TcpPhase::FastRecovery
        {
            let factor = 2 * DCTCP_SCALE - self.alpha;
            let cwnd = mul_ratio(reno.cwnd_bytes, factor, 2 * DCTCP_SCALE).max(reno.mss_bytes);
            reno.cwnd_bytes = cwnd;
            reno.ssthresh_bytes = cwnd;
            reno.phase = TcpPhase::CongestionAvoidance;
            reno.duplicate_acks = 0;
            reno.ca_credit = 0;
        } else if ece && reno.recovery_high_sequence == 0 && reno.phase != TcpPhase::FastRecovery {
            // RFC 3168 section 6.1.2: an ACK with ECE does not grow the window.
            reno.duplicate_acks = 0;
        } else {
            reno.on_new_ack(bytes, ack);
        }
    }
}

/// Observable sender phase shared by TCP controllers.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TcpPhase {
    SlowStart = 0,
    CongestionAvoidance = 1,
    FastRecovery = 2,
}

const fn initial_phase(window: u64, threshold: u64) -> TcpPhase {
    if window < threshold {
        TcpPhase::SlowStart
    } else {
        TcpPhase::CongestionAvoidance
    }
}

/// Fixed-width Reno state.
///
/// `ca_credit` is Appropriate Byte Counting credit. Congestion avoidance consumes one current
/// window of newly acknowledged bytes to add exactly one MSS. This fixed-width form gives the
/// closed-form Reno sawtooth its exact one-segment-per-window slope; it intentionally replaces the
/// legacy controller's `f64` accumulation of `MSS * acknowledged_bytes / cwnd`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpReno {
    pub mss_bytes: u64,
    pub cwnd_bytes: u64,
    pub ssthresh_bytes: u64,
    pub phase: TcpPhase,
    pub duplicate_acks: u64,
    pub recovery_high_sequence: u64,
    pub ca_credit: u64,
}

/// Fixed-width CUBIC state using decimal nanosegments.
///
/// RFC defaults are represented as exact ratios: beta is `7/10`, C is `2/5`, and fast
/// convergence multiplies by `(1 + beta) / 2 = 17/20`. `epoch_start_ns == u64::MAX` denotes no
/// active epoch; no floating-point sentinel is involved.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpCubic {
    pub mss_bytes: u64,
    pub cwnd_scaled: u64,
    pub ssthresh_scaled: u64,
    pub phase: TcpPhase,
    pub duplicate_acks: u64,
    pub recovery_high_sequence: u64,
    pub w_max_scaled: u64,
    /// Unadjusted cwnd_prior, distinct from the fast-convergence peak W_max.
    pub w_last_max_scaled: u64,
    /// RFC 9438 Figure 4, zero outside an active epoch.
    pub w_est_scaled: u64,
    pub epoch_start_ns: u64,
    pub srtt_ns: u64,
    pub k_ns: u64,
}

/// Copyable, byte-comparable congestion-control state embedded in a simulation image.
#[repr(C, u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TcpCongestionControl {
    Reno(TcpReno) = 0,
    Cubic(TcpCubic) = 1,
    Dctcp(TcpReno, DctcpWindow) = 2,
}

impl TcpCongestionControl {
    /// Stable controller name used by capability and trace diagnostics.
    pub const fn label(&self) -> &'static str {
        match self {
            Self::Reno(_) => "Reno",
            Self::Cubic(_) => "CUBIC",
            Self::Dctcp(..) => "DCTCP",
        }
    }

    /// Constructs Reno with the legacy initial window of two MSS and the legacy initial threshold.
    pub const fn reno(mss_bytes: u64) -> Self {
        Self::Reno(Self::initial_reno(mss_bytes))
    }

    /// RFC 8257 §3.3 starts at alpha = 1 and WindowEnd = SND.UNA.
    pub const fn dctcp(mss_bytes: u64) -> Self {
        Self::Dctcp(
            Self::initial_reno(mss_bytes),
            DctcpWindow {
                alpha: DCTCP_SCALE,
                window_end: 0,
                bytes_acked: 0,
                bytes_marked: 0,
            },
        )
    }

    const fn initial_reno(mss_bytes: u64) -> TcpReno {
        let mss_bytes = nonzero_mss(mss_bytes);
        TcpReno {
            mss_bytes,
            cwnd_bytes: saturating_product(mss_bytes, 2),
            ssthresh_bytes: INITIAL_SSTHRESH_BYTES,
            phase: initial_phase(saturating_product(mss_bytes, 2), INITIAL_SSTHRESH_BYTES),
            duplicate_acks: 0,
            recovery_high_sequence: 0,
            ca_credit: 0,
        }
    }

    /// Constructs CUBIC with the legacy initial window of one MSS.
    pub const fn cubic(mss_bytes: u64) -> Self {
        let mss_bytes = nonzero_mss(mss_bytes);
        let threshold = bytes_to_scaled_const(INITIAL_SSTHRESH_BYTES, mss_bytes);
        Self::Cubic(TcpCubic {
            mss_bytes,
            cwnd_scaled: CUBIC_WINDOW_SCALE,
            ssthresh_scaled: threshold,
            phase: initial_phase(CUBIC_WINDOW_SCALE, threshold),
            duplicate_acks: 0,
            recovery_high_sequence: 0,
            w_max_scaled: 0,
            w_last_max_scaled: 0,
            w_est_scaled: 0,
            epoch_start_ns: u64::MAX,
            srtt_ns: 0,
            k_ns: 0,
        })
    }

    pub const fn phase(self) -> TcpPhase {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.phase,
            Self::Cubic(state) => state.phase,
        }
    }

    /// Returns the integral byte window. CUBIC discards sub-byte fixed-point residue.
    ///
    /// `mss_bytes` is explicit because callers already carry the frozen transport parameter. The
    /// controller's frozen MSS is authoritative; a mismatching argument is ignored so malformed
    /// input cannot make otherwise identical controller states behave differently.
    pub const fn cwnd_bytes(self, mss_bytes: u64) -> u64 {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.cwnd_bytes,
            Self::Cubic(state) => {
                let _ = mss_bytes;
                scaled_to_bytes_const(state.cwnd_scaled, state.mss_bytes)
            }
        }
    }

    pub const fn ssthresh_bytes(self) -> u64 {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.ssthresh_bytes,
            Self::Cubic(state) => scaled_to_bytes_const(state.ssthresh_scaled, state.mss_bytes),
        }
    }

    pub const fn duplicate_acks(self) -> u64 {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.duplicate_acks,
            Self::Cubic(state) => state.duplicate_acks,
        }
    }

    pub const fn recovery_high_sequence(self) -> u64 {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.recovery_high_sequence,
            Self::Cubic(state) => state.recovery_high_sequence,
        }
    }

    /// Trace credit is in bytes for Reno and W_est nanosegments for CUBIC.
    pub const fn ca_credit(self) -> u64 {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.ca_credit,
            Self::Cubic(state) => state.w_est_scaled,
        }
    }

    pub const fn cwnd_scaled(self) -> u64 {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => {
                bytes_to_scaled_const(state.cwnd_bytes, state.mss_bytes)
            }
            Self::Cubic(state) => state.cwnd_scaled,
        }
    }

    pub const fn ssthresh_scaled(self) -> u64 {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => {
                bytes_to_scaled_const(state.ssthresh_bytes, state.mss_bytes)
            }
            Self::Cubic(state) => state.ssthresh_scaled,
        }
    }

    pub const fn w_max_scaled(self) -> u64 {
        match self {
            Self::Reno(_) | Self::Dctcp(..) => 0,
            Self::Cubic(state) => state.w_max_scaled,
        }
    }

    pub const fn w_last_max_scaled(self) -> u64 {
        match self {
            Self::Reno(_) | Self::Dctcp(..) => 0,
            Self::Cubic(state) => state.w_last_max_scaled,
        }
    }

    pub const fn epoch_start_ns(self) -> Option<u64> {
        match self {
            Self::Cubic(state) if state.epoch_start_ns != u64::MAX => Some(state.epoch_start_ns),
            _ => None,
        }
    }

    pub const fn srtt_ns(self) -> u64 {
        match self {
            Self::Reno(_) | Self::Dctcp(..) => 0,
            Self::Cubic(state) => state.srtt_ns,
        }
    }

    pub const fn cubic_k_ns(self) -> u64 {
        match self {
            Self::Reno(_) | Self::Dctcp(..) => 0,
            Self::Cubic(state) => state.k_ns,
        }
    }

    pub const fn set_recovery_high_sequence(&mut self, sequence: u64) {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.recovery_high_sequence = sequence,
            Self::Cubic(state) => state.recovery_high_sequence = sequence,
        }
    }

    /// Applies one cumulative ACK that advances the sender's ACK sequence.
    ///
    /// The last two arguments make recovery handling replayable without hidden packet state:
    /// `flight_size_bytes` is the flight before applying the ACK, and `acknowledgment` is the new
    /// cumulative transport sequence.
    pub fn on_new_ack(
        &mut self,
        acknowledged_bytes: u64,
        now_ns: u64,
        rtt_sample_ns: u64,
        flight_size_bytes: u64,
        acknowledgment: u64,
    ) {
        self.on_ack(
            acknowledged_bytes,
            now_ns,
            rtt_sample_ns,
            flight_size_bytes,
            acknowledgment,
            false,
        );
    }

    /// Apply one advancing cumulative ACK, including the receiver's ECN echo.
    pub fn on_ack(
        &mut self,
        acknowledged_bytes: u64,
        now_ns: u64,
        rtt_sample_ns: u64,
        flight_size_bytes: u64,
        acknowledgment: u64,
        ece: bool,
    ) {
        if matches!(self, Self::Dctcp(..)) {
            self.on_ack_mode::<true>(
                acknowledged_bytes,
                now_ns,
                rtt_sample_ns,
                flight_size_bytes,
                acknowledgment,
                ece,
            );
        } else {
            self.on_ack_mode::<false>(
                acknowledged_bytes,
                now_ns,
                rtt_sample_ns,
                flight_size_bytes,
                acknowledgment,
                ece,
            );
        }
    }

    /// Host arrivals have already selected the mode from the validated flow.
    pub(crate) fn on_ack_mode<const DCTCP: bool>(
        &mut self,
        acknowledged_bytes: u64,
        now_ns: u64,
        rtt_sample_ns: u64,
        flight_size_bytes: u64,
        acknowledgment: u64,
        ece: bool,
    ) {
        if DCTCP {
            if let Self::Dctcp(reno, window) = self {
                window.on_ack(
                    reno,
                    acknowledged_bytes,
                    acknowledgment,
                    flight_size_bytes,
                    ece,
                );
            }
        } else {
            match self {
                Self::Reno(state) | Self::Dctcp(state, _) => {
                    state.on_new_ack(acknowledged_bytes, acknowledgment)
                }
                Self::Cubic(state) => {
                    state.on_new_ack(acknowledged_bytes, now_ns, rtt_sample_ns, acknowledgment)
                }
            }
        }
        let high = self.recovery_high_sequence();
        if high != 0 && acknowledgment > high {
            self.set_recovery_high_sequence(0);
        }
    }

    /// Signal fast retransmit only for the third duplicate outside a guarded
    /// flight. The sender installs next_sequence as the new high on entry.
    pub fn on_duplicate_ack(&mut self, flight_size_bytes: u64, now_ns: u64) -> bool {
        let duplicate_acks = match self {
            Self::Reno(state) | Self::Dctcp(state, _) => {
                state.duplicate_acks = state.duplicate_acks.saturating_add(1);
                state.duplicate_acks
            }
            Self::Cubic(state) => {
                state.duplicate_acks = state.duplicate_acks.saturating_add(1);
                state.duplicate_acks
            }
        };
        if self.phase() == TcpPhase::FastRecovery {
            self.on_more_duplicate_ack();
        } else if (duplicate_acks == 3) & (self.recovery_high_sequence() == 0) {
            self.on_fast_retransmit(flight_size_bytes, now_ns);
            return true;
        }
        false
    }

    /// Enters fast recovery after a fast-retransmit loss signal.
    pub fn on_fast_retransmit(&mut self, flight_size_bytes: u64, _now_ns: u64) {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => {
                state.on_fast_retransmit(flight_size_bytes)
            }
            Self::Cubic(state) => state.on_fast_retransmit(flight_size_bytes),
        }
    }

    /// Inflate on every duplicate in recovery, including after a partial ACK.
    pub fn on_more_duplicate_ack(&mut self) {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.on_more_duplicate_ack(),
            Self::Cubic(state) => state.on_more_duplicate_ack(),
        }
    }

    /// Alias used by scalar call sites that classify a non-timeout loss directly.
    pub fn on_loss(&mut self, flight_size_bytes: u64, now_ns: u64) {
        self.on_fast_retransmit(flight_size_bytes, now_ns);
    }

    /// Explicit exit without an ACK timestamp. The next CUBIC ACK starts its
    /// epoch. A full cumulative ACK normally goes through `on_new_ack`.
    pub fn on_recovery_exit(&mut self) {
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.on_recovery_exit(),
            Self::Cubic(state) => state.on_recovery_exit(),
        }
    }

    /// Use the old recovery point before the sender records `next_sequence`.
    pub fn on_timeout(&mut self, flight_size_bytes: u64, _now_ns: u64, next_sequence: u64) {
        let una = next_sequence.saturating_sub(flight_size_bytes);
        match self {
            Self::Reno(state) | Self::Dctcp(state, _) => state.on_timeout(flight_size_bytes, una),
            Self::Cubic(state) => state.on_timeout(flight_size_bytes, una),
        }
    }

    /// Test/certificate hook that installs an exact CUBIC epoch.
    pub fn force_cubic_epoch_for_test(&mut self, w_max_scaled: u64, epoch_start_ns: u64) {
        if let Self::Cubic(state) = self {
            state.phase = TcpPhase::CongestionAvoidance;
            state.w_max_scaled = w_max_scaled.min(CUBIC_MAX_WINDOW_SCALED);
            state.w_last_max_scaled = state.w_max_scaled;
            state.cwnd_scaled = mul_ratio(state.w_max_scaled, 7, 10).max(CUBIC_WINDOW_SCALE);
            state.start_epoch(epoch_start_ns);
        }
    }

    /// Returns the exact fixed-point CUBIC target at `now + rtt` for fixture generation.
    pub fn cubic_target_for_test(self, now_ns: u64, rtt_ns: u64) -> u64 {
        let Self::Cubic(state) = self else {
            return 0;
        };
        let elapsed_ns = now_ns
            .saturating_sub(state.epoch_start_ns)
            .saturating_add(rtt_ns);
        cubic_window_scaled(state.w_max_scaled, state.k_ns, elapsed_ns)
    }
}

// Duplicate ACKs can leave more bytes outstanding than the deflated
// window covers, even after recovery ends (RFC 5681 §§3.2, 4.3).
fn loss_window(phase: TcpPhase, cwnd: u64, threshold: u64) -> u64 {
    if phase == TcpPhase::FastRecovery {
        threshold
    } else {
        cwnd
    }
}

// (ssthresh, prior window) in the controller's own units.
type Windows = (u64, u64);

// Only an advancing ACK can grow the loss window below the recovery point.
fn timeout_loss(phase: TcpPhase, below: bool, one: u64, old: Windows, cut: Windows) -> Windows {
    if (phase == TcpPhase::FastRecovery) | below {
        if (phase == TcpPhase::SlowStart) & (cut.1 == one) {
            old
        } else {
            (old.0.min(cut.0), cut.1)
        }
    } else {
        cut
    }
}

impl TcpReno {
    fn on_new_ack(&mut self, acknowledged_bytes: u64, acknowledgment: u64) {
        self.duplicate_acks = 0;
        match self.phase {
            TcpPhase::SlowStart => {
                self.cwnd_bytes = self
                    .cwnd_bytes
                    .saturating_add(self.mss_bytes.min(acknowledged_bytes));
                if self.cwnd_bytes >= self.ssthresh_bytes {
                    self.cwnd_bytes = self.ssthresh_bytes;
                    self.phase = TcpPhase::CongestionAvoidance;
                    self.ca_credit = 0;
                }
            }
            TcpPhase::CongestionAvoidance => {
                self.ca_credit = self.ca_credit.saturating_add(acknowledged_bytes);
                while self.ca_credit >= self.cwnd_bytes.max(1) {
                    self.ca_credit -= self.cwnd_bytes.max(1);
                    self.cwnd_bytes = self.cwnd_bytes.saturating_add(self.mss_bytes);
                }
            }
            TcpPhase::FastRecovery => {
                if self.recovery_high_sequence != 0 && acknowledgment >= self.recovery_high_sequence
                {
                    self.on_recovery_exit();
                } else {
                    self.cwnd_bytes =
                        partial_window(self.cwnd_bytes, acknowledged_bytes, self.mss_bytes);
                }
            }
        }
    }

    fn loss_threshold(&self, flight: u64, window: u64) -> u64 {
        (flight.min(window) / 2).max(saturating_product(self.mss_bytes, 2))
    }

    fn on_fast_retransmit(&mut self, flight: u64) {
        self.ssthresh_bytes = self.loss_threshold(flight, self.cwnd_bytes);
        self.cwnd_bytes = self
            .ssthresh_bytes
            .saturating_add(saturating_product(self.mss_bytes, 3));
        self.phase = TcpPhase::FastRecovery;
        self.ca_credit = 0;
    }

    fn on_more_duplicate_ack(&mut self) {
        if self.phase == TcpPhase::FastRecovery {
            self.cwnd_bytes = self.cwnd_bytes.saturating_add(self.mss_bytes);
        }
    }

    fn on_recovery_exit(&mut self) {
        self.cwnd_bytes = self.ssthresh_bytes.max(self.mss_bytes);
        self.phase = TcpPhase::CongestionAvoidance;
        self.duplicate_acks = 0;
        self.ca_credit = 0;
    }

    fn on_timeout(&mut self, flight: u64, una: u64) {
        let old = self.ssthresh_bytes;
        let window = loss_window(self.phase, self.cwnd_bytes, old);
        let below = una < self.recovery_high_sequence;
        let cut = (self.loss_threshold(flight, window), window);
        self.ssthresh_bytes = timeout_loss(self.phase, below, self.mss_bytes, (old, 0), cut).0;
        self.cwnd_bytes = self.mss_bytes;
        self.phase = TcpPhase::SlowStart;
        self.duplicate_acks = 0;
        self.ca_credit = 0;
    }
}

// Subtract only the net deflation so a cumulative ACK larger than the
// inflated window cannot underflow. Retain one segment for progress.
fn partial_window(window: u64, acked: u64, segment: u64) -> u64 {
    let debit = if acked >= segment {
        acked - segment
    } else {
        acked
    };
    window.saturating_sub(debit).max(segment)
}

impl TcpCubic {
    fn on_new_ack(
        &mut self,
        acknowledged_bytes: u64,
        now_ns: u64,
        rtt_sample_ns: u64,
        acknowledgment: u64,
    ) {
        self.duplicate_acks = 0;
        let sample = rtt_sample_ns.max(1);
        self.srtt_ns = if self.srtt_ns == 0 {
            sample
        } else {
            ((u128::from(self.srtt_ns) * 7 + u128::from(sample)) / 8) as u64
        };
        let acked = bytes_to_scaled_const(acknowledged_bytes, self.mss_bytes);
        match self.phase {
            TcpPhase::SlowStart => {
                self.cwnd_scaled =
                    (self.cwnd_scaled + acked.min(CUBIC_WINDOW_SCALE)).min(CUBIC_MAX_WINDOW_SCALED);
                if self.cwnd_scaled >= self.ssthresh_scaled {
                    self.phase = TcpPhase::CongestionAvoidance;
                    self.start_epoch(now_ns);
                }
            }
            TcpPhase::CongestionAvoidance => self.update_cubic_window(now_ns, acked),
            TcpPhase::FastRecovery => {
                if self.recovery_high_sequence != 0 && acknowledgment >= self.recovery_high_sequence
                {
                    self.on_recovery_exit();
                    self.start_epoch(now_ns);
                } else {
                    self.cwnd_scaled = partial_window(self.cwnd_scaled, acked, CUBIC_WINDOW_SCALE);
                }
            }
        }
    }

    fn start_epoch(&mut self, now_ns: u64) {
        self.epoch_start_ns = now_ns;
        if self.w_max_scaled == 0 {
            // First avoidance interval, or first after a timeout (RFC 9438 §§4.8, 4.10).
            self.w_max_scaled = self.cwnd_scaled;
        }
        if self.w_last_max_scaled == 0 {
            self.w_last_max_scaled = self.cwnd_scaled;
        }
        self.w_est_scaled = self.cwnd_scaled;
        self.k_ns = cubic_k_ns(self.w_max_scaled.saturating_sub(self.cwnd_scaled));
    }

    fn update_cubic_window(&mut self, now_ns: u64, acked: u64) {
        if self.epoch_start_ns == u64::MAX {
            self.start_epoch(now_ns);
        }
        let elapsed = now_ns.saturating_sub(self.epoch_start_ns);
        let cwnd = self.cwnd_scaled;
        // Update the estimate on *every* new ACK, even in the cubic region.
        let (num, den) = if self.w_est_scaled < self.w_last_max_scaled {
            (9, 17)
        } else {
            (1, 1)
        };
        let growth = mul_ratio(acked, num * CUBIC_WINDOW_SCALE, den * cwnd);
        self.w_est_scaled = self
            .w_est_scaled
            .saturating_add(growth)
            .min(CUBIC_MAX_WINDOW_SCALED);
        if cubic_window_scaled(self.w_max_scaled, self.k_ns, elapsed) < self.w_est_scaled {
            self.cwnd_scaled = cwnd.max(self.w_est_scaled);
        } else {
            let target = cubic_window_scaled(
                self.w_max_scaled,
                self.k_ns,
                elapsed.saturating_add(self.srtt_ns),
            )
            .clamp(cwnd, cwnd + cwnd / 2);
            self.cwnd_scaled = (cwnd + mul_ratio(target - cwnd, CUBIC_WINDOW_SCALE, cwnd))
                .min(CUBIC_MAX_WINDOW_SCALED);
        }
    }

    fn reduce(&mut self, flight: u64, window: u64) {
        let covered = flight.min(scaled_to_bytes_const(window, self.mss_bytes));
        let flight = bytes_to_scaled(covered, self.mss_bytes);
        self.ssthresh_scaled = mul_ratio(flight, 7, 10).max(2 * CUBIC_WINDOW_SCALE);
        self.w_last_max_scaled = window;
        self.epoch_start_ns = u64::MAX;
        self.k_ns = 0;
        self.w_est_scaled = 0;
    }

    fn on_fast_retransmit(&mut self, flight_size_bytes: u64) {
        self.reduce(flight_size_bytes, self.cwnd_scaled);
        self.w_max_scaled = if self.cwnd_scaled < self.w_max_scaled {
            mul_ratio(self.cwnd_scaled, 17, 20)
        } else {
            self.cwnd_scaled
        };
        // RFC 9438 Figure 5 sets the loss window. RFC 5681 §3.2 adds three
        // temporary segments until NewReno deflates on the full ACK.
        self.cwnd_scaled =
            (self.ssthresh_scaled + 3 * CUBIC_WINDOW_SCALE).min(CUBIC_MAX_WINDOW_SCALED);
        self.phase = TcpPhase::FastRecovery;
    }

    fn on_more_duplicate_ack(&mut self) {
        if self.phase == TcpPhase::FastRecovery {
            self.cwnd_scaled = (self.cwnd_scaled + CUBIC_WINDOW_SCALE).min(CUBIC_MAX_WINDOW_SCALED);
        }
    }

    fn on_recovery_exit(&mut self) {
        self.cwnd_scaled = self
            .ssthresh_scaled
            .clamp(CUBIC_WINDOW_SCALE, CUBIC_MAX_WINDOW_SCALED);
        self.phase = TcpPhase::CongestionAvoidance;
        self.duplicate_acks = 0;
    }

    fn on_timeout(&mut self, flight: u64, una: u64) {
        let old = (self.ssthresh_scaled, self.w_last_max_scaled);
        let window = loss_window(self.phase, self.cwnd_scaled, old.0);
        self.reduce(flight, window);
        let below = una < self.recovery_high_sequence;
        let cut = (self.ssthresh_scaled, window);
        (self.ssthresh_scaled, self.w_last_max_scaled) =
            timeout_loss(self.phase, below, CUBIC_WINDOW_SCALE, old, cut);
        self.cwnd_scaled = CUBIC_WINDOW_SCALE;
        self.w_max_scaled = 0;
        self.phase = TcpPhase::SlowStart;
        self.duplicate_acks = 0;
    }
}

/// Updates RFC 6298 integer estimators and returns a bounded integral-nanosecond RTO.
///
/// All fractional EWMA results round down. This is deterministic and deliberately differs from
/// the legacy source's binary floating-point EWMA at sub-nanosecond boundaries.
pub fn update_rto_ns(srtt_ns: &mut u64, rtt_var_ns: &mut u64, sample_ns: u64) -> u64 {
    let sample_ns = sample_ns.max(1);
    if *srtt_ns == 0 {
        *srtt_ns = sample_ns;
        *rtt_var_ns = sample_ns / 2;
    } else {
        let deviation = distance(*srtt_ns, sample_ns);
        *rtt_var_ns = ((u128::from(*rtt_var_ns) * 3 + u128::from(deviation)) / 4)
            .min(u128::from(u64::MAX)) as u64;
        *srtt_ns = ((u128::from(*srtt_ns) * 7 + u128::from(sample_ns)) / 8)
            .min(u128::from(u64::MAX)) as u64;
    }
    srtt_ns
        .saturating_add(saturating_product(*rtt_var_ns, 4).max(RTO_CLOCK_GRANULARITY_NS))
        .clamp(MIN_RTO_NS, MAX_RTO_NS)
}

// Helpers built from operations the proof extraction models: a checked product
// for `saturating_mul`, a branch for `abs_diff`, explicit products for `pow`.
const fn saturating_product(value: u64, factor: u64) -> u64 {
    match value.checked_mul(factor) {
        Some(product) => product,
        None => u64::MAX,
    }
}

#[allow(clippy::manual_abs_diff)] // the extraction has no model of `abs_diff`
const fn distance(left: u64, right: u64) -> u64 {
    if left < right {
        right - left
    } else {
        left - right
    }
}

const fn nonzero_mss(mss_bytes: u64) -> u64 {
    if mss_bytes == 0 { 1 } else { mss_bytes }
}

const fn bytes_to_scaled_const(bytes: u64, mss_bytes: u64) -> u64 {
    let product = (bytes as u128) * (CUBIC_WINDOW_SCALE as u128);
    let result = product / (nonzero_mss(mss_bytes) as u128);
    if result > u64::MAX as u128 {
        u64::MAX
    } else {
        result as u64
    }
}

const fn scaled_to_bytes_const(scaled: u64, mss_bytes: u64) -> u64 {
    let product = (scaled as u128) * (nonzero_mss(mss_bytes) as u128);
    let result = product / (CUBIC_WINDOW_SCALE as u128);
    if result > u64::MAX as u128 {
        u64::MAX
    } else {
        result as u64
    }
}

fn bytes_to_scaled(bytes: u64, mss_bytes: u64) -> u64 {
    bytes_to_scaled_const(bytes, mss_bytes).min(CUBIC_MAX_WINDOW_SCALED)
}

fn mul_ratio(value: u64, numerator: u64, denominator: u64) -> u64 {
    ((u128::from(value) * u128::from(numerator)) / u128::from(denominator))
        .min(u128::from(u64::MAX)) as u64
}

// S = 1e9 nanosegments, C = 2/5. K is zero if the loss floor or fast
// convergence has already put the epoch window at or above the peak.
const CUBIC_DIVISOR: u128 = 2_500_000_000_000_000_000;

fn cubic_k_ns(gap_scaled: u64) -> u64 {
    if gap_scaled == 0 {
        return 0;
    }
    let radicand = u128::from(gap_scaled) * CUBIC_DIVISOR;
    // The two-million-segment bound gives K³ <= 5e33 < 2^114.
    let mut low = 0;
    let mut high = 1_u64 << 38;
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        let middle_wide = u128::from(middle);
        if middle_wide * middle_wide * middle_wide <= radicand {
            low = middle;
        } else {
            high = middle;
        }
    }
    low
}

#[allow(clippy::manual_unwrap_or)] // the saturating cube stays a match for the extraction
fn cubic_window_scaled(w_max_scaled: u64, k_ns: u64, elapsed_ns: u64) -> u64 {
    // An overflowing cube already exceeds the entire fixed-point window range.
    let gap = u128::from(distance(elapsed_ns, k_ns));
    let cube = match (gap * gap).checked_mul(gap) {
        Some(cube) => cube,
        None => u128::MAX,
    };
    let magnitude = cube / CUBIC_DIVISOR;
    let magnitude = magnitude.min(u128::from(u64::MAX)) as u64;
    if elapsed_ns < k_ns {
        w_max_scaled
            .saturating_sub(magnitude)
            .max(CUBIC_WINDOW_SCALE)
    } else {
        w_max_scaled
            .saturating_add(magnitude)
            .clamp(CUBIC_WINDOW_SCALE, CUBIC_MAX_WINDOW_SCALED)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MSS: u64 = 512;

    #[test]
    fn exact_cubic_k_is_floored() {
        let k = cubic_k_ns(30 * CUBIC_WINDOW_SCALE);
        let radicand = 75 * u128::from(NANOS_PER_SECOND).pow(3);
        let cube = |v: u64| u128::from(v).pow(3);
        assert!(cube(k) <= radicand);
        assert!(cube(k + 1) > radicand);
    }

    #[test]
    fn required_slow_start_and_cubic_fixture_api_is_exact() {
        let mut reno = TcpCongestionControl::reno(MSS);
        reno.on_new_ack(MSS, 100, 100, 2 * MSS, 2 * MSS);
        reno.on_new_ack(MSS, 100, 100, MSS, 2 * MSS);
        assert_eq!(reno.phase(), TcpPhase::SlowStart);
        assert_eq!(reno.cwnd_bytes(MSS), 4 * MSS);

        let mut cubic = TcpCongestionControl::cubic(MSS);
        cubic.force_cubic_epoch_for_test(100 * CUBIC_WINDOW_SCALE, 0);
        let first = cubic.cubic_target_for_test(1_000_000_000, 100_000_000);
        let second = cubic.cubic_target_for_test(2_000_000_000, 100_000_000);
        assert!(first > 0);
        assert!(second > first);
    }

    #[test]
    fn reno_fast_recovery_and_timeout_are_exact() {
        let mut control = TcpCongestionControl::reno(MSS);
        assert!(!control.on_duplicate_ack(8 * MSS, 1));
        assert!(!control.on_duplicate_ack(8 * MSS, 2));
        assert!(control.on_duplicate_ack(8 * MSS, 3));
        assert_eq!(control.phase(), TcpPhase::FastRecovery);
        // The flight exceeds the initial window. The two-segment floor applies.
        assert_eq!(control.ssthresh_bytes(), 2 * MSS);
        assert_eq!(control.cwnd_bytes(MSS), 5 * MSS);
        control.on_timeout(8 * MSS, 4, 8 * MSS);
        assert_eq!(control.phase(), TcpPhase::SlowStart);
        assert_eq!(control.cwnd_bytes(MSS), MSS);
    }

    #[test]
    fn reno_ca_adds_exactly_one_mss_per_acknowledged_window() {
        let mut control = TcpCongestionControl::reno(MSS);
        let TcpCongestionControl::Reno(ref mut state) = control else {
            unreachable!();
        };
        state.phase = TcpPhase::CongestionAvoidance;
        state.cwnd_bytes = 4 * MSS;
        for acknowledgment in 1..=4 {
            control.on_new_ack(MSS, 0, 1, 4 * MSS, acknowledgment * MSS);
        }
        assert_eq!(control.cwnd_bytes(MSS), 5 * MSS);
        assert_eq!(control.ca_credit(), 0);
    }

    #[test]
    fn extractable_helpers_match_core_arithmetic() {
        let half = u64::MAX / 2;
        let words = [0, 1, 2, 3, 7, half / 2, half, half + 1, u64::MAX];
        for left in words {
            for right in words {
                assert_eq!(saturating_product(left, right), left.saturating_mul(right));
                assert_eq!(distance(left, right), left.abs_diff(right));
                // W_max = K = `right`, elapsed = `left`: the former saturating cube.
                let gap = u128::from(left.abs_diff(right));
                let magnitude =
                    (gap.saturating_pow(3) / CUBIC_DIVISOR).min(u128::from(u64::MAX)) as u64;
                let expected = if left < right {
                    right.saturating_sub(magnitude).max(CUBIC_WINDOW_SCALE)
                } else {
                    right
                        .saturating_add(magnitude)
                        .clamp(CUBIC_WINDOW_SCALE, CUBIC_MAX_WINDOW_SCALED)
                };
                assert_eq!(cubic_window_scaled(right, right, left), expected);
            }
        }
        for gap in [1, 2, 7, 1 << 20, CUBIC_MAX_WINDOW_SCALED] {
            let k = cubic_k_ns(gap);
            let radicand = u128::from(gap) * CUBIC_DIVISOR;
            assert!(u128::from(k).pow(3) <= radicand && u128::from(k + 1).pow(3) > radicand);
        }
    }

    #[test]
    fn rto_uses_integer_rfc_6298_bounds() {
        let mut srtt = 0;
        let mut variation = 0;
        assert_eq!(
            update_rto_ns(&mut srtt, &mut variation, 100_000_000),
            MIN_RTO_NS
        );
        assert_eq!(srtt, 100_000_000);
        assert_eq!(variation, 50_000_000);
    }
}
