import Mathlib.Data.Nat.Find

/-!
# TCP congestion control and retransmission timeout (Days TCP v1)

This file states what one Days TCP sender's congestion controller and its
retransmission-timeout estimator compute. It is written from the standards
below and from the documented Days rules, not from the Rust code.

* **Slow start and congestion avoidance.** RFC 5681, §3.1. Slow start "is
  used when cwnd < ssthresh, while the congestion avoidance algorithm is
  used when cwnd > ssthresh. When cwnd and ssthresh are equal, the sender
  may use either". During slow start cwnd grows per equation (2),
  `cwnd += min (N, SMSS)`, where N is "the number of previously
  unacknowledged bytes acknowledged in the incoming ACK". In congestion
  avoidance, "the RECOMMENDED way to increase cwnd ... is to count the
  number of bytes that have been acknowledged by ACKs for new data ... When
  the number of bytes acknowledged reaches cwnd, then cwnd can be
  incremented by up to SMSS bytes" (also RFC 3465, §2.1).
* **Loss detected by the timer.** RFC 5681 §3.1 limits ssthresh on the
  first timeout of a segment to equation (4),
  `max (FlightSize / 2, 2*SMSS)`. On a further timeout of that segment
  the sender holds ssthresh constant. Every timeout reduces cwnd to the
  loss window of one SMSS. RFC 5681 §4.3 requires a second reduction of
  cwnd and ssthresh when a retransmission is lost. See also
  [RFC 3168 §6.1.2](https://www.rfc-editor.org/rfc/rfc3168#section-6.1.2).
* **Fast retransmit and fast recovery.** RFC 5681, §3.2, steps 2–4: on the
  third duplicate ACK bound ssthresh by equation (4), retransmit, and set
  "cwnd ... to ssthresh plus 3*SMSS"; "For each additional duplicate ACK
  received (after the third), cwnd MUST be incremented by SMSS".
* **NewReno.** RFC 6582, §3.2. Step 2 enters fast retransmit only if the
  cumulative ACK "covers more than recover", and then sets recover to "the
  highest sequence number transmitted". Step 3: a full acknowledgment
  ("acknowledges all of the data up to and including recover") sets cwnd to
  option (2), ssthresh, and exits fast recovery; a partial acknowledgment
  deflates cwnd "by the amount of new data acknowledged" and, if it
  "acknowledges at least one SMSS of new data, then add back SMSS bytes",
  and stays in fast recovery. Step 4: after a retransmit timeout, "record
  the highest sequence number transmitted in the variable recover, and exit
  the fast recovery procedure".
* **CUBIC.** RFC 9438 §4.1.2 defines `cwnd_prior` as the window when the
  sender last set ssthresh. A timeout in fast recovery saves the window
  before inflation (the old ssthresh). A repeated timeout holds both
  ssthresh and `cwnd_prior`. Other timeouts save cwnd.
  Figure 1 `W_cubic(t) = C * (t - K)^3 + W_max`;
  Figure 2 `K = cubic_root((W_max - cwnd_epoch) / C)`; §4.2 `target` is
  `W_cubic(t + RTT)` bounded below by cwnd and above by `1.5 * cwnd`; §4.3
  `W_est` starts at `cwnd_epoch` and grows by
  `alpha_cubic * segments_acked / cwnd` per new ACK (Figure 4) with
  `alpha_cubic = 3 * (1 - beta_cubic) / (1 + beta_cubic)`, and 1 once
  `W_est >= cwnd_prior`; when `W_cubic(t) < W_est` "cwnd SHOULD be set to
  W_est"; §§4.4–4.5 otherwise cwnd grows by `(target - cwnd) / cwnd` per
  new ACK; §4.6 Figure 5 `ssthresh = flight_size * beta_cubic`,
  `cwnd_prior = cwnd`, `ssthresh >= 2`; §4.7 fast convergence
  `W_max = cwnd * (1 + beta_cubic) / 2` if `cwnd < W_max`, else `cwnd`;
  §4.8 a timeout reduces cwnd as Reno does and sets ssthresh with
  beta_cubic, and the next avoidance stage uses `K = 0` and
  `W_max = cwnd_epoch`; §4.10 after a first slow start without loss,
  `cwnd_prior = cwnd`, `K = 0` and `W_max = cwnd_epoch`. §4.6 and §5:
  "beta_cubic SHOULD be set to 0.7" and "C SHOULD be set to 0.4".
* **Retransmission timeout.** RFC 6298, §2: (2.2) on the first measurement
  R, `SRTT <- R`, `RTTVAR <- R/2`; (2.3) on later measurements R',
  `RTTVAR <- (1 - beta) * RTTVAR + beta * |SRTT - R'|` with the SRTT before
  the update, then `SRTT <- (1 - alpha) * SRTT + alpha * R'`, with
  alpha = 1/8 and beta = 1/4; `RTO <- SRTT + max (G, K*RTTVAR)` with K = 4;
  (2.4) an RTO below 1 second is rounded up to 1 second; (2.5) a maximum of
  at least 60 seconds may be placed on it. (2.1) the initial RTO is 1 second.
  §5 (5.5): on expiry "RTO <- RTO * 2", bounded by the (2.5) maximum.
* **Days rules.** `executor/src/tcp.rs` module documentation and
  `docs/content/docs/configuration/flows.mdx` (Days TCP v1). Windows are in
  bytes for Reno and in fixed-point nanosegments (10^9 per SMSS) for CUBIC,
  times are integer nanoseconds, and sequence numbers are byte offsets.

The texts of RFCs 3465, 5681, 6298, 6582, 9293 and 9438 and their
SHA-256 digests are kept with the H4 evidence
(`evidence/proof/coverage/H4/spec/rfc`).

## Differences from the standard

* Integer arithmetic only. Every division truncates toward zero at the point
  written below. CUBIC windows are in nanosegments, so `alpha_cubic = 9/17`,
  `beta_cubic = 7/10`, `(1 + beta_cubic) / 2 = 17/20` and C = 0.4
  segments/s^3 is `1 / 2.5 * 10^18` nanosegments per ns^3. K is the floor
  of the cube root for `cwnd_epoch ≤ W_max`. Above W_max, RFC 9438 Figure 2
  gives a negative K and Days uses zero. After a recovery entered under
  the rule below, only the two-segment floor can cause this. Before the
  floor the cut gives at most 70% of the old cwnd, while even fast
  convergence keeps 85% in W_max (both rounded down).
* Counters and windows have 64 bits. Reno additions and the byte to
  nanosegment conversion saturate at `2^64 - 1`. CUBIC windows and W_est
  are kept within `[1, 2 * 10^6]` segments (the W_cubic value also below
  one segment is raised to one).
* Initial windows: Reno starts at `2 * SMSS` bytes, CUBIC at one segment
  (RFC 5681 allows up to 2–4 segments). The initial ssthresh is 65,535
  bytes, the largest unscaled advertised window, not "arbitrarily high".
  At `cwnd = ssthresh`, RFC 5681 §3.1 allows either algorithm. RFC 9438
  §4.10 says "When cwnd is no more than ssthresh, CUBIC MUST employ a slow
  start algorithm." Days leaves slow start at equality even for CUBIC.
  RFC 5681 §4.3 requires avoidance after recovery, when cwnd equals
  ssthresh here. We use the same rule at every transition.
* Reno leaves slow start by clamping cwnd to ssthresh. Congestion avoidance
  spends the byte counter one current window (at least one byte) at a time
  and adds one SMSS per window spent, possibly more than one SMSS for one
  very large cumulative ACK.
* `recover` is stored as the **exclusive** end of the flight (the next
  sequence number to send), and 0 means that no recovery point is pending:
  an ACK beyond recover clears it, and a third duplicate ACK enters fast
  retransmit only when it is 0. A full ACK is one with `ack >= recover`.
  Duplicate ACKs beyond the third outside fast recovery do nothing.
  Limited Transmit (RFC 3042) is off despite the SHOULD in RFC 5681 §3.2
  step 1. A loss with fewer than three later segments in flight waits for
  the timer, at least 1 s.
* NewReno uses the full-ACK option (2) but never deflates below one SMSS;
  a partial ACK's deflated window is also at least one SMSS, and every
  duplicate ACK in fast recovery inflates, including after a partial ACK.
* Data sent using duplicate ACK credit can still count in SND.NXT − SND.UNA
  after recovery ends. RFC 5681 §3.2 step 4 notes that without advanced
  recovery "this increase in FlightSize can cause equation (4) to slightly
  inflate cwnd and ssthresh". The excess here can span many windows. We
  follow §4.3 and lower both twice on successive losses. Equation (4) is
  an upper bound (§§3.1, 3.2). For CUBIC we give the required reduction
  in RFC 9438 §4.6 precedence over using the entire flight in Figure 5.
* Every cut at fast retransmit or timeout uses the smaller of the flight
  and the window without inflation. This window is ssthresh during fast
  recovery and cwnd otherwise, rounded down to whole bytes for CUBIC.
  A smaller flight still counts in full as RFC 9438 §4.6 requires. On timeout
  in fast recovery or below recover the result also cannot exceed the
  old threshold. Outside fast recovery SND.UNA = recover is ordinary.
* On fresh flows, slow start at one SMSS below recover identifies a
  repeated timeout. Only a timeout can put a sender below recover outside
  fast recovery. Duplicates cannot restart recovery there. The first
  advancing ACK grows the loss window or ends slow start, including for
  DCTCP while recover is pending. CUBIC sends whole segments except for
  the flow tail, whose ACK reaches recover. Imported states use the same
  test. It can miss progress when a short imported segment rounds to zero
  nanosegments (see `Examples.lean`).
* CUBIC grows cwnd to `W_est` only upward (`max (cwnd, W_est)`), applies
  the concave/convex increment once per new ACK, and keeps W_est in every
  region. Its smoothed RTT is the RFC 6298 SRTT recurrence without RTTVAR.
  CUBIC's fast retransmit adds RFC 5681's three-segment inflation to the
  Figure 5 window, and leaving recovery on a full ACK starts a new epoch at
  that ACK. Its window and threshold use the flight converted to
  nanosegments and capped at the window limit. An epoch start time of
  `2^64 - 1` means that no epoch is active.
* The retransmission timer's clock granularity G is 1 ms; RTT samples are
  in ns and at least 1 ns. An SRTT of 0 means that no sample has been taken.
  The maximum RTO is 60 s. Days samples the RTT from the send time echoed in
  each ACK, including ACKs of retransmissions, as RFC 6298 §3 permits with
  timestamps. The backoff doubles the expired timer's RTO.
-/

namespace TcpSpec

/-- The largest 64-bit word. -/
def word : ℕ := 2 ^ 64 - 1

/-- A 64-bit saturating result. -/
def sat (n : ℕ) : ℕ := min n word

/-- One segment in CUBIC's fixed-point window unit (nanosegments). -/
def seg : ℕ := 1000000000

/-- The CUBIC window limit, two million segments. -/
def maxWindow : ℕ := 2000000 * seg

/-- RFC 5681 §3.1: the initial slow start threshold (bytes). -/
def initialSsthresh : ℕ := 65535

/-- Sender phase: RFC 5681 §3.1 slow start and congestion avoidance, §3.2 fast recovery. -/
inductive Phase
  | slowStart
  | avoidance
  | recovery
deriving DecidableEq, Repr

/-- RFC 5681 §3.1: slow start while `cwnd < ssthresh`, avoidance otherwise. -/
def entry (cwnd ssthresh : ℕ) : Phase :=
  if cwnd < ssthresh then .slowStart else .avoidance

/-- RFC 6582 §3.2, recover after a cumulative ACK: an ACK beyond the exclusive
recovery point clears it. -/
def passed (recover ack : ℕ) : ℕ :=
  if recover ≠ 0 ∧ recover < ack then 0 else recover

/-- RFC 6582 §3.2 step 3: whether a new cumulative ACK acknowledges all data
through recover. -/
def full (recover ack : ℕ) : Prop := recover ≠ 0 ∧ recover ≤ ack

instance (recover ack : ℕ) : Decidable (full recover ack) := by
  unfold full; infer_instance

/-- RFC 6582 §3.2 step 3, partial window deflation: remove the newly
acknowledged data, add back one SMSS when at least one SMSS was acknowledged,
and keep at least one SMSS. -/
def deflate (cwnd acked smss : ℕ) : ℕ :=
  max smss (if smss ≤ acked then cwnd - (acked - smss) else cwnd - acked)

/-- Bytes covered by the uninflated window at fast retransmit or timeout. -/
def lossFlight (flight window : ℕ) (bytes : ℕ → ℕ) : ℕ := min flight (bytes window)

/-- The new threshold and RFC 9438 §4.1.2 prior window. Reno uses only
the threshold. The flight and its exclusive end `high` are bytes,
so `high - flight` is SND.UNA. The controller supplies its window conversion
to bytes and its cut, RFC 5681 equation (4) or RFC 9438 Figure 5. -/
def timeoutWindows (phase : Phase) (recover flight high cwnd ssthresh one prior : ℕ)
    (bytes cut : ℕ → ℕ) : ℕ × ℕ :=
  let fast := phase = .recovery
  let window := if fast then ssthresh else cwnd
  let threshold := cut (lossFlight flight window bytes)
  if fast ∨ high - flight < recover then
    if phase = .slowStart ∧ cwnd = one then (ssthresh, prior)
    else (min ssthresh threshold, window)
  else (threshold, window)

/-! ## Reno and NewReno, in bytes -/

/-- RFC 5681 §§3.1–3.2 and RFC 6582 §3.2 state, in bytes. -/
structure Reno where
  smss : ℕ
  cwnd : ℕ
  ssthresh : ℕ
  phase : Phase
  dupacks : ℕ
  recover : ℕ
  /-- The RFC 5681 §3.1 count of bytes acknowledged in congestion avoidance. -/
  counted : ℕ
deriving DecidableEq, Repr

/-- RFC 5681 §3.1: the initial window `2 * SMSS` and threshold 65,535. -/
def Reno.initial (smss : ℕ) : Reno :=
  let iw := sat (2 * smss)
  { smss, cwnd := iw, ssthresh := initialSsthresh, phase := entry iw initialSsthresh,
    dupacks := 0, recover := 0, counted := 0 }

/-- RFC 5681 §3.1 byte counting in congestion avoidance: while the counted bytes
reach the window (at least one byte), spend one window and add one SMSS. -/
def count (smss cwnd counted : ℕ) : ℕ × ℕ :=
  if counted < max cwnd 1 then (cwnd, counted)
  else count smss (sat (cwnd + smss)) (counted - max cwnd 1)
termination_by counted
decreasing_by omega

/-- RFC 5681 equation (4). -/
def lossThreshold (flight smss : ℕ) : ℕ := max (flight / 2) (sat (2 * smss))

/-- A new cumulative ACK of `acked` bytes up to `ack`. -/
def Reno.newAck (s : Reno) (acked ack : ℕ) : Reno :=
  let s0 := { s with dupacks := 0 }
  let s1 : Reno :=
    match s.phase with
    | .slowStart =>
        -- RFC 5681 equation (2); leave slow start at the threshold.
        let w := sat (s.cwnd + min s.smss acked)
        if s.ssthresh ≤ w then { s0 with cwnd := s.ssthresh, phase := .avoidance, counted := 0 }
        else { s0 with cwnd := w }
    | .avoidance =>
        let r := count s.smss s.cwnd (sat (s.counted + acked))
        { s0 with cwnd := r.1, counted := r.2 }
    | .recovery =>
        if full s.recover ack then
          -- RFC 6582 step 3, full acknowledgment, option (2).
          { s0 with cwnd := max s.ssthresh s.smss, phase := .avoidance, counted := 0 }
        else { s0 with cwnd := deflate s.cwnd acked s.smss }
  { s1 with recover := passed s1.recover ack }

/-- A duplicate ACK while `flight` bytes are outstanding and `high` is the
exclusive end of the data sent. Returns whether fast retransmit starts. -/
def Reno.dupAck (s : Reno) (flight high : ℕ) : Reno × Bool :=
  let d := sat (s.dupacks + 1)
  if s.phase = .recovery then
    -- RFC 5681 §3.2 step 4.
    ({ s with dupacks := d, cwnd := sat (s.cwnd + s.smss) }, false)
  else if d = 3 ∧ s.recover = 0 then
    -- RFC 5681 §3.2 steps 2–3 and RFC 6582 step 2.
    let t := lossThreshold (lossFlight flight s.cwnd id) s.smss
    ({ s with dupacks := d, ssthresh := t, cwnd := sat (t + sat (3 * s.smss)),
              phase := .recovery, counted := 0, recover := high }, true)
  else ({ s with dupacks := d }, false)

/-- RFC 5681 §§3.1, 4.3 and RFC 6582 §3.2 step 4. -/
def Reno.timeout (s : Reno) (flight high : ℕ) : Reno :=
  let windows := timeoutWindows s.phase s.recover flight high s.cwnd s.ssthresh s.smss 0
    id (fun f => lossThreshold f s.smss)
  { s with ssthresh := windows.1, cwnd := s.smss, phase := .slowStart,
           dupacks := 0, counted := 0, recover := high }

/-! ## CUBIC, in nanosegments and nanoseconds -/

/-- RFC 9438 §4.1 state. Windows are nanosegments, times nanoseconds. -/
structure Cubic where
  smss : ℕ
  cwnd : ℕ
  ssthresh : ℕ
  phase : Phase
  dupacks : ℕ
  recover : ℕ
  wmax : ℕ
  /-- `cwnd_prior`. -/
  prior : ℕ
  /-- `W_est`, 0 outside an epoch. -/
  west : ℕ
  /-- `t_epoch`; `word` when no epoch is active. -/
  epoch : ℕ
  /-- The smoothed RTT used for `target`. -/
  srtt : ℕ
  k : ℕ
deriving DecidableEq, Repr

/-- Bytes as nanosegments, truncated and saturated. -/
def toSeg (bytes smss : ℕ) : ℕ := sat (bytes * seg / smss)

/-- RFC 9438 §4.10 with RFC 5681 §3.1: one segment, threshold 65,535 bytes. -/
def Cubic.initial (smss : ℕ) : Cubic :=
  let t := toSeg initialSsthresh smss
  { smss, cwnd := seg, ssthresh := t, phase := entry seg t, dupacks := 0, recover := 0,
    wmax := 0, prior := 0, west := 0, epoch := word, srtt := 0, k := 0 }

/-- The floor of the cube root. -/
def cbrt (r : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ 3 ≤ r) r

/-- RFC 9438 Figure 2 in nanoseconds, with `1 / C = 2.5 * 10^18` ns^3 per
nanosegment. Natural subtraction gives K = 0 when the epoch starts above W_max. -/
def kOf (wmax cwnd : ℕ) : ℕ := cbrt ((wmax - cwnd) * 2500000000000000000)

/-- RFC 9438 Figure 1 at elapsed time `t`, truncating `C * |t - K|^3` and
keeping the result within one segment and the window limit. -/
def wCubic (wmax k t : ℕ) : ℕ :=
  let d := if t < k then k - t else t - k
  let m := d ^ 3 / 2500000000000000000
  if t < k then max seg (wmax - m) else max seg (min maxWindow (sat (wmax + m)))

/-- RFC 9438 §§4.2, 4.3, 4.8, 4.10: a congestion avoidance stage starts at `now`.
A zero `W_max` (first stage, or after a timeout) becomes `cwnd_epoch`, as does
a zero `cwnd_prior`. -/
def Cubic.start (s : Cubic) (now : ℕ) : Cubic :=
  let wmax := if s.wmax = 0 then s.cwnd else s.wmax
  { s with epoch := now, wmax, prior := if s.prior = 0 then s.cwnd else s.prior,
           west := s.cwnd, k := kOf wmax s.cwnd }

/-- RFC 9438 §§4.2–4.5 for a new ACK of `acked` nanosegments in avoidance. -/
def Cubic.grow (s : Cubic) (now acked : ℕ) : Cubic :=
  let e := if s.epoch = word then s.start now else s
  let t := now - e.epoch
  -- Figure 4 with alpha_cubic = 9/17, or 1 once W_est reaches cwnd_prior.
  let inc := if e.west < e.prior then acked * 9 * seg / (17 * e.cwnd)
    else acked * seg / e.cwnd
  let west := min maxWindow (sat (e.west + inc))
  let cwnd :=
    if wCubic e.wmax e.k t < west then max e.cwnd west
    else
      let target := min (e.cwnd + e.cwnd / 2) (max e.cwnd (wCubic e.wmax e.k (sat (t + e.srtt))))
      min maxWindow (e.cwnd + (target - e.cwnd) * seg / e.cwnd)
  { e with west, cwnd }

/-- RFC 6298 (2.2)–(2.3) without RTTVAR: the smoothed RTT after a sample (≥ 1 ns). -/
def smooth (srtt sample : ℕ) : ℕ :=
  if srtt = 0 then max sample 1 else (7 * srtt + max sample 1) / 8

/-- A new cumulative ACK of `acked` bytes up to `ack` at `now` with RTT sample `rtt`. -/
def Cubic.newAck (s : Cubic) (acked now rtt ack : ℕ) : Cubic :=
  let s0 := { s with dupacks := 0, srtt := smooth s.srtt rtt }
  let a := toSeg acked s.smss
  let s1 : Cubic :=
    match s.phase with
    | .slowStart =>
        -- RFC 5681 equation (2) in segments, bounded by the window limit.
        let w := min (s.cwnd + min a seg) maxWindow
        if s.ssthresh ≤ w then ({ s0 with cwnd := w, phase := .avoidance }).start now
        else { s0 with cwnd := w }
    | .avoidance => s0.grow now a
    | .recovery =>
        if full s.recover ack then
          ({ s0 with cwnd := max seg (min s.ssthresh maxWindow), phase := .avoidance }).start now
        else { s0 with cwnd := deflate s.cwnd a seg }
  { s1 with recover := passed s1.recover ack }

/-- Window in whole bytes, rounded down before bounding the flight. -/
def Cubic.windowBytes (s : Cubic) (window : ℕ) : ℕ := sat (window * s.smss / seg)

/-- RFC 9438 Figure 5 threshold from the covered flight in bytes. -/
def Cubic.threshold (s : Cubic) (flight : ℕ) : ℕ :=
  max (min (toSeg flight s.smss) maxWindow * 7 / 10) (2 * seg)

/-- RFC 9438 §4.6: a congestion event ends the epoch and saves `cwnd_prior`. -/
def Cubic.reduce (s : Cubic) (flight : ℕ) : Cubic :=
  { s with ssthresh := s.threshold flight, prior := s.cwnd, epoch := word, k := 0, west := 0 }

/-- A duplicate ACK; see `Reno.dupAck`. Fast retransmit applies §§4.6–4.7. -/
def Cubic.dupAck (s : Cubic) (flight high : ℕ) : Cubic × Bool :=
  let d := sat (s.dupacks + 1)
  if s.phase = .recovery then
    ({ s with dupacks := d, cwnd := min (s.cwnd + seg) maxWindow }, false)
  else if d = 3 ∧ s.recover = 0 then
    let r := s.reduce (lossFlight flight s.cwnd s.windowBytes)
    ({ r with dupacks := d, wmax := if s.cwnd < s.wmax then s.cwnd * 17 / 20 else s.cwnd,
              cwnd := min (r.ssthresh + 3 * seg) maxWindow, phase := .recovery,
              recover := high }, true)
  else ({ s with dupacks := d }, false)

/-- RFC 9438 §4.8 timeout, with RFC 6582 step 4. -/
def Cubic.timeout (s : Cubic) (flight high : ℕ) : Cubic :=
  let windows := timeoutWindows s.phase s.recover flight high s.cwnd s.ssthresh seg s.prior
    s.windowBytes s.threshold
  { s with ssthresh := windows.1, prior := windows.2, cwnd := seg, wmax := 0,
           epoch := word, k := 0, west := 0, phase := .slowStart, dupacks := 0, recover := high }

/-! ## Retransmission timeout, RFC 6298 §2 and §5 -/

/-- RFC 6298 (2.1): the initial RTO, 1 s. -/
def initialRto : ℕ := 1000000000
/-- RFC 6298 (2.4). -/
def minRto : ℕ := 1000000000
/-- RFC 6298 (2.5). -/
def maxRto : ℕ := 60000000000
/-- The clock granularity G, 1 ms. -/
def granularity : ℕ := 1000000

/-- RFC 6298 estimator state, ns. -/
structure Estimator where
  srtt : ℕ
  rttvar : ℕ
deriving DecidableEq, Repr

/-- RFC 6298 (2.2)–(2.3) for a sample `r` (at least 1 ns). -/
def Estimator.sample (e : Estimator) (r : ℕ) : Estimator :=
  let r := max r 1
  if e.srtt = 0 then ⟨r, r / 2⟩
  else ⟨(7 * e.srtt + r) / 8, (3 * e.rttvar + (max e.srtt r - min e.srtt r)) / 4⟩

/-- RFC 6298 (2.2)–(2.5): the RTO from an estimator. -/
def Estimator.rto (e : Estimator) : ℕ :=
  min maxRto (max minRto (e.srtt + max granularity (4 * e.rttvar)))

/-- RFC 6298 (5.5): back off, bounded by the (2.5) maximum. -/
def backoff (rto : ℕ) : ℕ := min maxRto (2 * rto)

end TcpSpec
