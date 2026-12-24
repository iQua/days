import Std

/-!
# Swift delay-based congestion control (R28)

This module specifies Days' Swift congestion controller for reliable RoCE queue pairs,
independently of the Rust implementation.

## Normative sources

* **Tier 1:** Open Compute Project, *Falcon Networking Transport Protocol Specification*,
  version 1.2.0 (8 November 2026):
  * §10.1 & Table 16 (pp. 88–89): hardware timestamps `T1`, `T2`, `T3`, `T4`,
    `rtt = T4 - T1`, `fabric_delay = (T4 - T1) - (T3 - T2)`, and EWMA delay smoothing
    `smoothed = (1 - α) * smoothed + α * sample`.
  * §10.2 (p. 90): NIC receive buffer occupancy measurement over the two network request
    resource pools (network Rx packet and network Rx buffer), per-change occupancy EMA,
    32-level quantization (`0..=31`, 31 interior thresholds) and returning the maximum
    quantized level across both pools on feedback.
  * §10.3.1 (pp. 90–92): `ProcessAckNackCommon`, `ComputeAckFabricCongestionWindow`
    (AIMD with `smoothed_delay ≤ delay_target` and RTT-guarded multiplicative decrease),
    and `ComputeAckNICCongestionWindow` (per-RTT increase/decrease with direction state).
  * §10.3.2 (p. 92): `ProcessRetransmit` (`retransmit_count`, first-retransmit cut,
    reset to `min_fcwnd` at `retransmit_limit`, and dynamic RTO floor).
  * §10.3.3 (p. 92): `ProcessNackResourceExhaustion` (`fcwnd` update plus maximum
    NIC window cut on `kIncrease` or elapsed RTT).
  * §10.3.4 (p. 93): `Initialize`, `FabricDelayTarget`, `HasRttElapsed`,
    `UpdateTimeMarker` and `ComputeInterPacketGap`.
  * §10.3.5 (pp. 93–94): dual congestion windows `fcwnd` and `ncwnd`, integer window
    enforcement when effective window `≥ 1`, single outstanding packet with pacing
    when effective window `< 1`.
  * §10.3.6 & Figs. 29–30 (pp. 94–96): `fabric_window_time_marker` and
    `nic_window_time_marker` updates including clamping robustness at min/max bounds.
  * §10.5 Tables 17–18 and 20–23 (pp. 97–101): parameter, measurement, state and
    output definitions.
  * §9.2.4 & Table 15 (pp. 85–86) and §11 Tables 26–27 (pp. 110–111): stale NACK
    discard below the cumulative frontier and resource-drop NACK handling.
* **Lineage & scaling formula:** G. Kumar et al., *Swift: Delay is Simple and Effective
  for Congestion Control in the Datacenter*, ACM SIGCOMM 2020:
  * §3 & Algorithm 1 (pp. 516–518): delay decomposition, AIMD reaction, sub-unity
    pacing (`pacing_delay = rtt / cwnd`) and `RETX_RESET_THRESHOLD`.
  * §3.5, "Overall Scaling" (p. 519): endpoint-preserving inverse-square-root flow
    scaling with denominator `1 / sqrt(min) - 1 / sqrt(max)`.

## Differences from the standard and recorded source discrepancies

1. **Falcon §10.3.4 scaling denominator discrepancy (binding).** Falcon v1.2.0 §10.3.4
   `Initialize()` prints `flow_scaling_alpha = max_flow_scaling / (sqrt(min) - sqrt(max))`.
   Because `min < max` on every ordinary interval, `sqrt(min) - sqrt(max) < 0`, which
   produces a negative `alpha` and a nonpositive flow-scaling adder throughout `[min, max]`.
   When `flow_scale_ns > 0`, Days uses the endpoint-preserving formula of Kumar et al.
   §3.5 ("Overall Scaling"):
   `adder(w) = flow_scale_ns * (1/sqrt(w) - 1/sqrt(w_max)) / (1/sqrt(w_min) - 1/sqrt(w_max))`
   `= flow_scale_ns * (sqrt(w_min) * (sqrt(w_max) - sqrt(w))) / (sqrt(w) * (sqrt(w_max) - sqrt(w_min)))`,
   which equals `flow_scale_ns` at `w = w_min` and `0` at `w = w_max`.
   When `flow_scale_ns = 0`, the adder is identically zero.
2. **Falcon §10.3.4 `GetSmoothed` and `ComputeInterPacketGap` pseudocode discrepancies.**
   * Falcon §10.1 (p. 89) and §10.2 (p. 90) define EWMA as
     `(1 - α) * old + α * sample`, explicitly stating that `α = 1` yields the
     instantaneous sample. Falcon §10.3.4 `GetSmoothed` swaps `α` and `1 - α`.
     Days follows §10.1 and §10.2 (`ema_q16 = 65536` is instantaneous), and seeds
     `smoothed_rtt` and `smoothed_delay` from the first arriving feedback sample.
   * Falcon §10.3.4 `ComputeInterPacketGap` prints `else: return inter_packet_gap / fcwnd`
     when `inter_packet_gap != 0`, which diverges geometrically on consecutive ACKs
     while `fcwnd < 1`. Days follows Swift Algorithm 1 (lines 29–32) and Falcon §10.3.5:
     when `effective_cwnd < 1` (`effective_cwnd = min(fcwnd, ncwnd)`),
     `inter_packet_gap = ceil(rtt / effective_cwnd)` (and `0` when `effective_cwnd ≥ 1`
     or when no RTT sample exists yet).
3. **Quantized Q16.16 fixed-point arithmetic and bounded scaling table.**
   Windows (`fcwnd`, `ncwnd`) and gains (`ai`, `beta`, `max_cut`, `ema`) use exact
   unsigned Q16.16 fixed point (`Q16 = 65536`). No floating point, `sqrt` or `pow`
   runs on the simulation path. Every ratio, EMA, quantization and window product
   uses integer floor (`Nat.div`); every computed duration (receiver service time and
   inter-packet gap) uses integer ceiling (`divCeil`). Flow scaling is evaluated at
   config time into a 130-entry integer table (bin `0` for `w ≤ w_min`, 128 octave × 4
   mantissa bins for `w_min < w < w_max`, bin `129` for `w ≥ w_max`) using exact
   integer square roots `isqrt(w * 2^32)` satisfying `r^2 ≤ n < (r + 1)^2`.
4. **Modeled receiver service and per-flow pools.**
   Falcon §10.2 describes NIC-level Rx packet and Rx buffer pools. In Days, each
   Swift flow owns an isolated receiver pool pair configured under `[flow.traffic.swift]`
   (`rx_packets`, `rx_bytes`, `rx_service_bps`, `ema_q16`, `rx_target`), with a bounded
   FIFO reservation ring of capacity `rx_packets` and at most one earliest local drain
   timer pending per pool pair. An admitted data arrival of `bytes` reserves one packet
   slot and `bytes` until `max(now, last_finish_ns) + ceil(8 * bytes * 10^9 / rx_service_bps)`.
   Both pool EMAs share `ema_q16` (stored in Q16.16, initialized to `0`) and are
   quantized uniformly across 32 levels (`level = min(31, floor(ema_q16 / (cap * 2048)))`,
   corresponding to the 31 thresholds `i * cap / 32`, `i = 1..31`). Because `bytes ≥ 1`
   and `rx_service_bps ≥ 1`, every service duration is strictly positive (`≥ 1` ns), so
   ring release times are strictly increasing and each drain event releases exactly one
   reservation.
5. **Single-path Days reliable Go-Back-N transport underneath.**
   Days runs Swift on a single-path unidirectional RoCE queue pair with byte-offset
   PSNs, Go-Back-N retransmission, optional fixed-floor RTO (`retransmit_timeout_ns = 0`
   disables timeouts), configurable `ack_every_packets`, `nack_interval_ns`,
   `duplicate_ack` and `ack_size_bytes`. There is no Falcon transaction sublayer,
   multipathing, PLB (deferred to R29), SACK/EACK bitmap (R25), RNR/Resync, hardware
   PSP/IPSEC encryption, or 24-bit timestamp wraparound.
   Timestamps `T1` and `T3` are taken at host egress wire-entry (`TxReady`); `T2` and
   `T4` are taken at remote host NIC arrival (`RemoteArrival`). Forward serialization
   delay is therefore included in `T2 - T1` (as in Kumar et al. §3.1). Feedback headers
   fit in 24 bytes by bounding Swift timestamps and turnarounds to 56 bits
   (`maxSwiftTimeNs = 2^56 - 1`, ≈ 2.28 years).
6. **Pinned profile constants.**
   * `retransmit_limit = 5` (Falcon Table 20; Swift Algorithm 1 `RETX_RESET_THRESHOLD`).
   * `retransmit_timeout_scalar = 2` (Falcon Table 20; `rto = max(2 * smoothed_rtt, min_rto_ns)`
     when `min_rto_ns > 0`).
   * `nic_additive_increment = ai_q16`, `nic_multiplicative_decrease_factor = Q16` (1.0,
     matching Falcon §10.3.1 pseudocode), `max_nic_multiplicative_decrease_factor = max_cut_q16`,
     `min_ncwnd = min_cwnd_q16`, `max_ncwnd = max_cwnd_packets * Q16`.
   * Both `fcwnd` and `ncwnd` are Q16.16 fixed-point windows in `[min_cwnd_q16, max_cwnd_q16]`,
     initialized symmetrically to `max(min_cwnd_q16, Q16)` with `ncwnd_direction = increase`.
     The flow-scaling domain is `[min_cwnd_q16, max_cwnd_packets * Q16]`.
   * `max_cwnd_packets ≤ 65536` (`max_cwnd_q16 ≤ 2^32`) and `rx_packets ≤ 4096`.
7. **Event ordering and timer policy.**
   Time is integral in nanoseconds. Arrivals (`RemoteArrival`) run at phase 0,
   timers (`PacingTimer`, `RetransmissionTimeout`, `TxComplete`) at phase 1, and
   transmission starts (`TxReady`) at phase 2. A drain timer at `t` (phase 1) runs
   after any arrival at `t` (phase 0). Each Swift sender holds at most one pending
   `PacingTimer` (each tick emits at most one packet) and at most one live
   `RetransmissionTimeout`. When `effective_cwnd < 1`, the first permitted send time
   is `max(now, last_send_ns + inter_packet_gap_ns)` (after the first packet); when
   `effective_cwnd ≥ 1`, `inter_packet_gap_ns = 0` and sends are gated only by
   `in_flight_packets < floor(effective_cwnd / Q16)` and host link flow control.
   The simulation stop time `stop_time_ns` is inclusive.
8. **A NACK that reports a loss cuts the window.**
   Kumar et al., Algorithm 1 (lines 3 and 22-25): on fast recovery the window is cut by the largest factor if one RTT
   has passed since the last cut. Falcon has the same cut in `ProcessRetransmit` (§10.3.2), which it calls for an early
   retransmission too (§10.6.2.1). Falcon starts it from the bitmap of an ACK; here the Go-Back-N NACK starts it
   (`SwiftNack`, not `SwiftResourceNack`). One feedback packet is then two events of Falcon, in this order: the ACK
   rule, then the cut. If the ACK rule already cut the window, this is the only cut of the step.
   Both events decide with the RTT that the NACK measured. The paper has one `rtt`, and in Falcon §10.3.4
   `HasRttElapsed` and `UpdateTimeMarker` use the same one. Falcon uses the smoothed RTT for a retransmission only
   because that event has no measurement (Table 24, `rtt_state`); `onTimeout` does so.
   The retransmission count becomes 0, as in the paper. Falcon sets it to 1, so its next timeout counts as the second.
-/

namespace SwiftSpec

/-! ## Constants and arithmetic helpers -/

def Q16 : Nat := 65536
def maxU32 : Nat := 2 ^ 32 - 1
def maxU64 : Nat := 2 ^ 64 - 1
def maxSwiftTimeNs : Nat := 2 ^ 56 - 1
def maxCwndPacketsBound : Nat := 65536
def maxRxPacketsBound : Nat := 4096
def retransmitLimit : Nat := 5
def retransmitTimeoutScalar : Nat := 2
def scaleTableLen : Nat := 130
def maxRxLevel : Nat := 31
def nsPerSecond : Nat := 1_000_000_000

/-- Ceiling division for positive divisor `b`. Returns `0` when `b = 0`. -/
def divCeil (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

def clampNat (x lo hi : Nat) : Nat :=
  min hi (max lo x)

/-- Number of packets needed to cover `bytes` with packet payload size `mtu`. -/
def packetsForBytes (bytes mtu : Nat) : Nat :=
  divCeil bytes mtu

/-- Size of the packet starting at byte offset `psn` of a `total`-byte transfer. -/
def packetSize (mtu total psn : Nat) : Nat :=
  min mtu (total - psn)

/-- A valid packet boundary lies at a multiple of `mtu` or at `total`. -/
def aligned (mtu total pos : Nat) : Bool :=
  mtu > 0 && pos ≤ total && (pos = total || pos % mtu = 0)

/-- Exact EWMA update (Falcon §§10.1, 10.2) with floor rounding. -/
def emaUpdate (old sample emaQ16 : Nat) : Nat :=
  ((Q16 - emaQ16) * old + emaQ16 * sample) / Q16

/-! ## Integer square-root flow scaling (Swift §3.5, Falcon §10.3.4) -/

/-- Scaled integer square root `floor(sqrt(w * 2^32))`. Satisfies `r^2 ≤ w * 2^32 < (r + 1)^2`. -/
def sqrtScale (w : Nat) : Nat :=
  Nat.sqrt (w * 2 ^ 32)

/-- Exact discrete endpoint-preserving inverse-square-root scaling adder in nanoseconds
    (Kumar et al. SIGCOMM 2020 §3.5, replacing Falcon §10.3.4's inverted denominator). -/
def flowScaleExact (w wMin wMax flowScaleNs : Nat) : Nat :=
  if flowScaleNs = 0 ∨ wMax ≤ w then 0
  else if w ≤ wMin then flowScaleNs
  else
    let sMin := sqrtScale wMin
    let sMax := sqrtScale wMax
    let sW := sqrtScale w
    if sMax ≤ sMin ∨ sW = 0 ∨ sMax ≤ sW then 0
    else (flowScaleNs * sMin * (sMax - sW)) / (sW * (sMax - sMin))

/-- Octave index `floor(log2(w))` for `w ≥ 1`, bounded to `0..31` for `w < 2^32`. -/
def octaveOf (w : Nat) : Nat :=
  min 31 (Nat.log2 w)

/-- Sub-bin index in `0..3` within octave `e`. -/
def mantissaOf (w e : Nat) : Nat :=
  if e < 2 then
    if e = 0 then 0 else w - 2
  else
    (w / 2 ^ (e - 2)) % 4

/-- Quantized window bin in `0..=129`:
    `0` for `w ≤ wMin`, `129` for `w ≥ wMax`, and `1 + 4 * e + q` otherwise. -/
def scaleBin (w wMin wMax : Nat) : Nat :=
  if w ≤ wMin then 0
  else if wMax ≤ w then scaleTableLen - 1
  else
    let e := octaveOf w
    let q := mantissaOf w e
    1 + 4 * e + q

/-- Representative window of interior bin `idx = 4 * e + q` (`0 ≤ idx < 128`). -/
def interiorRep (idx : Nat) : Nat :=
  let e := idx / 4
  let q := idx % 4
  if e = 0 then 1
  else if e = 1 then 2 + min q 1
  else (4 + q) * 2 ^ (e - 2)

/-- Representative window of table bin `b ∈ 0..130`, clamped to `[wMin, wMax]`. -/
def binWindow (b wMin wMax : Nat) : Nat :=
  if b = 0 then wMin
  else if b + 1 ≥ scaleTableLen then wMax
  else clampNat (interiorRep (b - 1)) wMin wMax

/-- Table entry at bin `b ∈ 0..130`. -/
def scaleTableEntry (b wMin wMax flowScaleNs : Nat) : Nat :=
  flowScaleExact (binWindow b wMin wMax) wMin wMax flowScaleNs

/-- Full 130-entry config-time scaling table. -/
def buildScaleTable (wMin wMax flowScaleNs : Nat) : List Nat :=
  (List.range scaleTableLen).map fun b => scaleTableEntry b wMin wMax flowScaleNs

/-- Discrete flow-scaling delay adder looked up by quantized window bin. -/
def flowScaleDelay (w wMin wMax flowScaleNs : Nat) : Nat :=
  scaleTableEntry (scaleBin w wMin wMax) wMin wMax flowScaleNs

/-- Fabric delay target (Falcon §10.3.4, Swift §3.5). -/
def fabricDelayTarget (baseTargetNs hopNs forwardHops flowScaleNs fcwndQ16 wMin wMax : Nat) : Nat :=
  baseTargetNs + hopNs * forwardHops + flowScaleDelay fcwndQ16 wMin wMax flowScaleNs

/-! ## Wire timestamping (Falcon §10.1, Table 16) -/

inductive FeedbackKind where
  | ack
  | nack
  | resourceNack
  deriving DecidableEq, Repr

structure DataHeader where
  psn : Nat
  t1Ns : Nat
  retransmission : Bool
  departed : Bool
  deriving DecidableEq, Repr

structure FeedbackHeader where
  kind : FeedbackKind
  acknowledgment : Nat
  t1Ns : Nat
  /-- Before wire departure (`departed = false`): receiver arrival time `T2`.
      After wire departure (`departed = true`): receiver turnaround `T3 - T2`. -/
  turnaroundOrT2Ns : Nat
  rxBufferLevel : Nat
  departed : Bool
  deriving DecidableEq, Repr

inductive Refusal where
  | invalidConfig
  | nonMonotoneTimestamp
  | unstampedPacket
  | doubleStampedPacket
  | inconsistentPacket
  | invalidState
  | timeOverflow
  | counterOverflow
  | payloadExhausted
  deriving DecidableEq, Repr

/-- Stamp `T1` on a Swift data packet at sender host `TxReady`. -/
def stampDataDeparture (h : DataHeader) (nowNs : Nat) : Except Refusal DataHeader :=
  if h.departed then .error .doubleStampedPacket
  else if nowNs > maxSwiftTimeNs then .error .nonMonotoneTimestamp
  else .ok { h with t1Ns := nowNs, departed := true }

/-- Stamp `T3` on a Swift feedback packet at receiver host `TxReady`, recording `T3 - T2`. -/
def stampFeedbackDeparture (h : FeedbackHeader) (nowNs : Nat) : Except Refusal FeedbackHeader :=
  if h.departed then .error .doubleStampedPacket
  else if nowNs < h.turnaroundOrT2Ns ∨ nowNs > maxSwiftTimeNs then .error .nonMonotoneTimestamp
  else
    let turnaround := nowNs - h.turnaroundOrT2Ns
    if turnaround > maxSwiftTimeNs then .error .nonMonotoneTimestamp
    else .ok { h with turnaroundOrT2Ns := turnaround, departed := true }

/-! ## Receiver resource pools, quantization and Go-Back-N receipt (Falcon §10.2) -/

structure RxReservation where
  finishNs : Nat
  bytes : Nat
  deriving DecidableEq, Repr

structure ReceiverConfig where
  totalBytes : Nat
  mtuBytes : Nat
  ackEveryPackets : Nat
  nackIntervalNs : Nat
  duplicateAck : Bool
  ackSizeBytes : Nat
  rxPackets : Nat
  rxBytes : Nat
  rxServiceBps : Nat
  emaQ16 : Nat
  deriving DecidableEq, Repr

structure NackMark where
  expectedPsn : Nat
  timeNs : Nat
  deriving DecidableEq, Repr

structure ReceiverState where
  expectedPsn : Nat
  packetsSinceAck : Nat
  lastNack : Option NackMark
  usedPackets : Nat
  usedBytes : Nat
  emaPacketsQ16 : Nat
  emaBytesQ16 : Nat
  lastFinishNs : Nat
  drainArmed : Bool
  /-- Active reservations in FIFO order (head is the earliest release). -/
  reservations : List RxReservation
  deriving DecidableEq, Repr

inductive ReceiverAction where
  | ack
  | duplicateAck
  | nack
  | resourceNack
  | nackSuppressed
  | silent
  deriving DecidableEq, Repr

def ReceiverAction.sendsFeedback : ReceiverAction → Bool
  | .ack | .duplicateAck | .nack | .resourceNack => true
  | .nackSuppressed | .silent => false

def ReceiverAction.feedbackKind? : ReceiverAction → Option FeedbackKind
  | .ack | .duplicateAck => some .ack
  | .nack => some .nack
  | .resourceNack => some .resourceNack
  | .nackSuppressed | .silent => none

/-- Receiver service duration for a packet of `bytes` at `rxServiceBps` (ceiling ns). -/
def rxServiceNs (bytes rxServiceBps : Nat) : Nat :=
  divCeil (8 * bytes * nsPerSecond) rxServiceBps

/-- Uniform 32-level quantization (`0..=31`, 31 thresholds `i * cap / 32`) of a Q16.16 pool EMA. -/
def quantizePool (emaQ16Val cap : Nat) : Nat :=
  if cap = 0 then 0 else min maxRxLevel (emaQ16Val / (cap * 2048))

/-- Quantized receiver buffer level returned on feedback: maximum across both pools (Falcon §10.2). -/
def rxBufferLevel (c : ReceiverConfig) (r : ReceiverState) : Nat :=
  max (quantizePool r.emaPacketsQ16 c.rxPackets) (quantizePool r.emaBytesQ16 c.rxBytes)

def validReceiverConfig (c : ReceiverConfig) : Bool :=
  c.totalBytes > 0 && c.totalBytes ≤ maxU64 &&
    c.mtuBytes > 0 && c.mtuBytes ≤ maxU32 &&
    c.ackEveryPackets ≥ 1 && c.ackEveryPackets ≤ maxU64 &&
    c.nackIntervalNs ≤ maxU64 &&
    c.ackSizeBytes ≥ 1 && c.ackSizeBytes ≤ maxU64 &&
    c.rxPackets ≥ 1 && c.rxPackets ≤ maxRxPacketsBound &&
    c.rxBytes ≥ 1 && c.rxBytes ≤ maxU64 &&
    c.rxServiceBps ≥ 1 && c.rxServiceBps ≤ maxU64 &&
    rxServiceNs (min c.mtuBytes c.totalBytes) c.rxServiceBps ≤ maxU64 &&
    c.emaQ16 ≥ 1 && c.emaQ16 ≤ Q16

/-- Strict monotonicity of FIFO release timestamps. -/
def strictFinishes : List RxReservation → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a.finishNs < b.finishNs && strictFinishes (b :: rest)

def sumBytes (rs : List RxReservation) : Nat :=
  rs.foldl (fun acc r => acc + r.bytes) 0

def validReceiverState (c : ReceiverConfig) (r : ReceiverState) (stopTimeNs : Nat) : Bool :=
  aligned c.mtuBytes c.totalBytes r.expectedPsn &&
    r.packetsSinceAck < c.ackEveryPackets &&
    r.lastNack.all (fun m => m.expectedPsn ≤ r.expectedPsn && m.timeNs ≤ maxSwiftTimeNs) &&
    r.usedPackets = r.reservations.length &&
    r.usedPackets ≤ c.rxPackets &&
    r.usedBytes = sumBytes r.reservations &&
    r.usedBytes ≤ c.rxBytes &&
    r.emaPacketsQ16 ≤ c.rxPackets * Q16 &&
    r.emaBytesQ16 ≤ c.rxBytes * Q16 &&
    r.lastFinishNs ≤ maxU64 &&
    r.reservations.all (fun x => x.bytes > 0 && x.finishNs ≤ maxU64) &&
    strictFinishes r.reservations &&
    (match r.reservations.getLast? with
      | none => true
      | some last => last.finishNs ≤ r.lastFinishNs) &&
    (r.drainArmed = match r.reservations.head? with
      | none => false
      | some h => decide (h.finishNs ≤ stopTimeNs))

def initialReceiver : ReceiverState :=
  { expectedPsn := 0
    packetsSinceAck := 0
    lastNack := none
    usedPackets := 0
    usedBytes := 0
    emaPacketsQ16 := 0
    emaBytesQ16 := 0
    lastFinishNs := 0
    drainArmed := false
    reservations := [] }

def nackAdmitted (c : ReceiverConfig) (r : ReceiverState) (nowNs : Nat) : Bool :=
  match r.lastNack with
  | none => true
  | some mark =>
      mark.expectedPsn != r.expectedPsn || mark.timeNs + c.nackIntervalNs ≤ nowNs

structure ReceiverStepResult where
  state : ReceiverState
  action : ReceiverAction
  advanceBytes : Nat
  feedback : Option FeedbackHeader
  drainTimerNs : Option Nat
  deriving DecidableEq, Repr

/-- Receiver data arrival at `nowNs = T2`.
    Checks timestamp provenance and pool room before Go-Back-N receipt. -/
def onData (c : ReceiverConfig) (r : ReceiverState) (stopTimeNs nowNs sizeBytes : Nat)
    (h : DataHeader) : Except Refusal ReceiverStepResult :=
  if !h.departed then .error .unstampedPacket
  else if h.t1Ns > nowNs ∨ nowNs > maxSwiftTimeNs then .error .nonMonotoneTimestamp
  else if sizeBytes = 0 ∨ h.psn + sizeBytes > c.totalBytes then .error .inconsistentPacket
  else if r.usedPackets + 1 > c.rxPackets ∨ r.usedBytes + sizeBytes > c.rxBytes then
    -- Pool exhaustion: do not advance frontier or touch pools; return Resource NACK.
    let next : ReceiverState := { r with packetsSinceAck := 0 }
    let level := rxBufferLevel c next
    let fb : FeedbackHeader :=
      { kind := .resourceNack
        acknowledgment := r.expectedPsn
        t1Ns := h.t1Ns
        turnaroundOrT2Ns := nowNs
        rxBufferLevel := level
        departed := false }
    .ok
      { state := next
        action := .resourceNack
        advanceBytes := 0
        feedback := some fb
        drainTimerNs := none }
  else
    let serviceNs := rxServiceNs sizeBytes c.rxServiceBps
    let finishNs := max nowNs r.lastFinishNs + serviceNs
    if finishNs > maxU64 then .error .timeOverflow
    else
      let usedPkts' := r.usedPackets + 1
      let usedBytes' := r.usedBytes + sizeBytes
      let emaPkts' := emaUpdate r.emaPacketsQ16 (usedPkts' * Q16) c.emaQ16
      let emaBytes' := emaUpdate r.emaBytesQ16 (usedBytes' * Q16) c.emaQ16
      let res' := r.reservations ++ [{ finishNs := finishNs, bytes := sizeBytes }]
      let armDrain := !r.drainArmed && finishNs ≤ stopTimeNs
      let drainTimer := if armDrain then some finishNs else none
      let drainArmed' := r.drainArmed || armDrain
      let base : ReceiverState :=
        { r with
          usedPackets := usedPkts'
          usedBytes := usedBytes'
          emaPacketsQ16 := emaPkts'
          emaBytesQ16 := emaBytes'
          lastFinishNs := finishNs
          drainArmed := drainArmed'
          reservations := res' }
      let (afterGbn, action, advance) :=
        if h.psn = r.expectedPsn then
          let exp' := r.expectedPsn + sizeBytes
          let cnt' := r.packetsSinceAck + 1
          let act :=
            if cnt' ≥ c.ackEveryPackets ∨ exp' = c.totalBytes then ReceiverAction.ack
            else ReceiverAction.silent
          ({ base with expectedPsn := exp', packetsSinceAck := cnt' }, act, sizeBytes)
        else if h.psn < r.expectedPsn then
          let act := if c.duplicateAck then ReceiverAction.duplicateAck else ReceiverAction.silent
          (base, act, 0)
        else if nackAdmitted c r nowNs then
          ({ base with lastNack := some ⟨r.expectedPsn, nowNs⟩ }, ReceiverAction.nack, 0)
        else
          (base, ReceiverAction.nackSuppressed, 0)
      let finalState :=
        if action.sendsFeedback then { afterGbn with packetsSinceAck := 0 } else afterGbn
      let fb :=
        action.feedbackKind?.map fun k =>
          { kind := k
            acknowledgment := finalState.expectedPsn
            t1Ns := h.t1Ns
            turnaroundOrT2Ns := nowNs
            rxBufferLevel := rxBufferLevel c finalState
            departed := false }
      .ok
        { state := finalState
          action := action
          advanceBytes := advance
          feedback := fb
          drainTimerNs := drainTimer }

structure DrainStepResult where
  state : ReceiverState
  nextDrainTimerNs : Option Nat
  deriving DecidableEq, Repr

/-- Receiver FIFO pool drain event at `nowNs` (phase 1). -/
def onDrain (c : ReceiverConfig) (r : ReceiverState) (stopTimeNs nowNs : Nat) :
    Except Refusal DrainStepResult :=
  if !r.drainArmed then .error .invalidState
  else
    match r.reservations with
    | [] => .error .invalidState
    | head :: tail =>
      if head.finishNs ≠ nowNs ∨ r.usedPackets = 0 ∨ r.usedBytes < head.bytes then
        .error .invalidState
      else
        let usedPkts' := r.usedPackets - 1
        let usedBytes' := r.usedBytes - head.bytes
        let emaPkts' := emaUpdate r.emaPacketsQ16 (usedPkts' * Q16) c.emaQ16
        let emaBytes' := emaUpdate r.emaBytesQ16 (usedBytes' * Q16) c.emaQ16
        let nextTimer :=
          match tail.head? with
          | none => none
          | some nxt => if nxt.finishNs ≤ stopTimeNs then some nxt.finishNs else none
        .ok
          { state :=
              { r with
                usedPackets := usedPkts'
                usedBytes := usedBytes'
                emaPacketsQ16 := emaPkts'
                emaBytesQ16 := emaBytes'
                drainArmed := nextTimer.isSome
                reservations := tail }
            nextDrainTimerNs := nextTimer }

/-! ## Sender controller and transport state (Falcon §§10.3.1–10.3.6, §10.5) -/

inductive NicDirection where
  | increase
  | decrease
  deriving DecidableEq, Repr

inductive Status where
  | scheduled
  | blocked
  | stopped
  | finished
  deriving DecidableEq, Repr

structure SenderConfig where
  mtuBytes : Nat
  totalBytes : Nat
  minRtoNs : Nat
  baseTargetNs : Nat
  hopNs : Nat
  forwardHops : Nat
  flowScaleNs : Nat
  minCwndQ16 : Nat
  maxCwndPackets : Nat
  aiQ16 : Nat
  betaQ16 : Nat
  maxCutQ16 : Nat
  emaQ16 : Nat
  rxTarget : Nat
  deriving DecidableEq, Repr

def SenderConfig.maxCwndQ16 (c : SenderConfig) : Nat :=
  c.maxCwndPackets * Q16

def SenderConfig.initialCwndQ16 (c : SenderConfig) : Nat :=
  max c.minCwndQ16 Q16

def validSenderConfig (c : SenderConfig) (stopTimeNs : Nat) : Bool :=
  let wMax := c.maxCwndQ16
  stopTimeNs ≤ maxSwiftTimeNs &&
    c.mtuBytes > 0 && c.mtuBytes ≤ maxU32 &&
    c.totalBytes > 0 && c.totalBytes ≤ maxU64 &&
    c.minRtoNs ≤ maxU64 &&
    c.maxCwndPackets ≥ 1 && c.maxCwndPackets ≤ maxCwndPacketsBound &&
    c.maxCwndPackets * c.mtuBytes ≤ maxU64 &&
    c.minCwndQ16 ≥ 1 && c.minCwndQ16 ≤ wMax &&
    (c.flowScaleNs = 0 || (c.minCwndQ16 < wMax && sqrtScale c.minCwndQ16 < sqrtScale wMax)) &&
    c.aiQ16 ≥ 1 && c.aiQ16 ≤ wMax &&
    c.betaQ16 ≤ Q16 &&
    c.maxCutQ16 < Q16 &&
    c.emaQ16 ≥ 1 && c.emaQ16 ≤ Q16 &&
    c.rxTarget ≥ 1 && c.rxTarget ≤ maxRxLevel &&
    c.baseTargetNs + c.hopNs * c.forwardHops + c.flowScaleNs ≤ maxU64

structure SenderState where
  nextPsn : Nat
  sndUna : Nat
  bytesEmitted : Nat
  packetsEmitted : Nat
  rtoNs : Nat
  rtoDeadlineNs : Nat
  smoothedRttNs : Nat
  smoothedDelayNs : Nat
  fcwndQ16 : Nat
  ncwndQ16 : Nat
  fabricMarkerNs : Nat
  nicMarkerNs : Nat
  interPacketGapNs : Nat
  lastSendNs : Nat
  retransmitCount : Nat
  ncwndDirection : NicDirection
  hasSample : Bool
  hasSent : Bool
  inRetransmit : Bool
  pacerArmed : Bool
  pauseParked : Bool
  nextTickNs : Nat
  status : Status
  deriving DecidableEq, Repr

/-- Effective congestion window in Q16.16 packets (Falcon §10.3.5). -/
def effectiveCwndQ16 (s : SenderState) : Nat :=
  min s.fcwndQ16 s.ncwndQ16

/-- Allowed outstanding packets: `max(1, floor(effective_cwnd))` (Falcon §10.3.5). -/
def allowedPackets (cwndQ16 : Nat) : Nat :=
  max 1 (cwndQ16 / Q16)

/-- Packets currently in flight between `sndUna` and `nextPsn`. -/
def inFlightPackets (c : SenderConfig) (s : SenderState) : Nat :=
  packetsForBytes (s.nextPsn - s.sndUna) c.mtuBytes

/-- Window is open iff more packets may be sent before the effective window fills. -/
def windowOpen (c : SenderConfig) (s : SenderState) : Bool :=
  inFlightPackets c s < allowedPackets (effectiveCwndQ16 s)

/-- First permitted send time at or after `nowNs` given current sub-unity pacing state. -/
def firstPermittedSend (s : SenderState) (nowNs : Nat) : Except Refusal Nat :=
  if s.hasSent && s.interPacketGapNs > 0 then
    let due := s.lastSendNs + s.interPacketGapNs
    if due > maxU64 then .error .timeOverflow
    else .ok (max nowNs due)
  else
    .ok nowNs

/-- RTT guard predicate (Falcon §§10.3.4, 10.3.6). -/
def hasRttElapsed (markerNs nowNs rttNs : Nat) : Bool :=
  nowNs ≥ markerNs && nowNs - markerNs ≥ rttNs

/-- Wrap-tolerant time marker advance (Falcon §§10.3.4, 10.3.6). -/
def updateTimeMarker (markerNs nowNs rttNs : Nat) : Nat :=
  if nowNs ≥ markerNs && nowNs - markerNs > rttNs then nowNs - rttNs
  else markerNs

/-- Inter-packet gap in ns when `cwndQ16 < Q16` (Swift Algorithm 1 lines 29–32, Falcon §10.3.5). -/
def computeIpg (cwndQ16 rttNs : Nat) : Except Refusal Nat :=
  if cwndQ16 ≥ Q16 ∨ rttNs = 0 then .ok 0
  else
    let ipg := divCeil (rttNs * Q16) cwndQ16
    if ipg > maxU64 then .error .timeOverflow else .ok ipg

/-- Fabric congestion window update on ACK or NACK (Falcon §§10.3.1, 10.3.4, 10.3.6). -/
def computeFabricWindow (c : SenderConfig) (fcwndQ16 markerNs smoothedDelayNs rttNs nowNs numAcked : Nat) :
    Nat × Nat :=
  let wMax := c.maxCwndQ16
  let target :=
    fabricDelayTarget c.baseTargetNs c.hopNs c.forwardHops c.flowScaleNs fcwndQ16 c.minCwndQ16 wMax
  let raw :=
    if smoothedDelayNs ≤ target then
      if fcwndQ16 ≥ Q16 then
        fcwndQ16 + (c.aiQ16 * numAcked * Q16) / fcwndQ16
      else
        fcwndQ16 + c.aiQ16 * numAcked
    else if hasRttElapsed markerNs nowNs rttNs then
      let excess := smoothedDelayNs - target
      let cutQ16 := (c.betaQ16 * excess) / smoothedDelayNs
      let effCut := min cutQ16 c.maxCutQ16
      let factor := Q16 - effCut
      (fcwndQ16 * factor) / Q16
    else
      fcwndQ16
  let next := clampNat raw c.minCwndQ16 wMax
  let marker' :=
    if next < fcwndQ16 ∨ next = c.minCwndQ16 then nowNs
    else updateTimeMarker markerNs nowNs rttNs
  (next, marker')

/-- The window after a cut by the largest factor. -/
def lossCut (c : SenderConfig) (fcwndQ16 : Nat) : Nat :=
  clampNat (fcwndQ16 * (Q16 - c.maxCutQ16) / Q16) c.minCwndQ16 c.maxCwndQ16

/-- **A loss cuts the window, at most once per RTT** (Kumar et al., Algorithm 1, lines 20-25; Falcon §10.3.2). Gives the
window and its time marker. -/
def cutForLoss (c : SenderConfig) (window : Nat × Nat) (rttNs nowNs : Nat) : Nat × Nat :=
  if hasRttElapsed window.2 nowNs rttNs then (lossCut c window.1, nowNs) else window

/-- NIC congestion window update on non-resource-exhaustion ACK/NACK (Falcon §§10.3.1, 10.3.6). -/
def computeNicWindow (c : SenderConfig) (ncwndQ16 : Nat) (dir : NicDirection)
    (markerNs rxLevel rttNs nowNs : Nat) : Nat × NicDirection × Nat :=
  let wMax := c.maxCwndQ16
  let (raw, dir') :=
    if rxLevel < c.rxTarget then
      if dir = .decrease ∨ hasRttElapsed markerNs nowNs rttNs then
        (ncwndQ16 + c.aiQ16, NicDirection.increase)
      else
        (ncwndQ16, dir)
    else if hasRttElapsed markerNs nowNs rttNs then
      let rxDelta := rxLevel - c.rxTarget
      let cutQ16 := (Q16 * rxDelta) / rxLevel
      let effCut := min cutQ16 c.maxCutQ16
      let factor := Q16 - effCut
      ((ncwndQ16 * factor) / Q16, NicDirection.decrease)
    else
      (ncwndQ16, dir)
  let next := clampNat raw c.minCwndQ16 wMax
  let marker' :=
    if next < ncwndQ16 ∨ next = c.minCwndQ16 then nowNs
    else if next > ncwndQ16 ∨ next = wMax then nowNs
    else updateTimeMarker markerNs nowNs rttNs
  (next, dir', marker')

/-- NIC congestion window update on NIC resource-exhaustion NACK (Falcon §10.3.3). -/
def computeNicResourceNack (c : SenderConfig) (ncwndQ16 : Nat) (dir : NicDirection)
    (markerNs rttNs nowNs : Nat) : Nat × NicDirection × Nat :=
  if dir = .increase ∨ hasRttElapsed markerNs nowNs rttNs then
    let factor := Q16 - c.maxCutQ16
    let next := clampNat ((ncwndQ16 * factor) / Q16) c.minCwndQ16 c.maxCwndQ16
    (next, NicDirection.decrease, nowNs)
  else
    (ncwndQ16, dir, markerNs)

/-- Initial sender state at `startNs` (or blocked with anchor 0 when gated by a collective stage). -/
def initialSender (c : SenderConfig) (startNs stopTimeNs : Nat) (gated : Bool) : SenderState :=
  let initW := c.initialCwndQ16
  let armed := !gated && startNs ≤ stopTimeNs
  let st :=
    if gated then Status.blocked
    else if startNs ≤ stopTimeNs then Status.scheduled
    else Status.stopped
  { nextPsn := 0
    sndUna := 0
    bytesEmitted := 0
    packetsEmitted := 0
    rtoNs := c.minRtoNs
    rtoDeadlineNs := 0
    smoothedRttNs := 0
    smoothedDelayNs := 0
    fcwndQ16 := initW
    ncwndQ16 := initW
    fabricMarkerNs := 0
    nicMarkerNs := 0
    interPacketGapNs := 0
    lastSendNs := 0
    retransmitCount := 0
    ncwndDirection := .increase
    hasSample := false
    hasSent := false
    inRetransmit := false
    pacerArmed := armed
    pauseParked := false
    nextTickNs := if gated then 0 else startNs
    status := st }

def validSenderState (c : SenderConfig) (s : SenderState) (stopTimeNs : Nat) : Bool :=
  let wMax := c.maxCwndQ16
  let expectedBytes := min (s.packetsEmitted * c.mtuBytes) c.totalBytes
  s.sndUna ≤ s.nextPsn && s.nextPsn ≤ s.bytesEmitted && s.bytesEmitted ≤ c.totalBytes &&
    s.bytesEmitted = expectedBytes &&
    aligned c.mtuBytes c.totalBytes s.sndUna &&
    aligned c.mtuBytes c.totalBytes s.nextPsn &&
    aligned c.mtuBytes c.totalBytes s.bytesEmitted &&
    (c.minRtoNs = 0 ↔ s.rtoNs = 0) &&
    (c.minRtoNs = 0 || c.minRtoNs ≤ s.rtoNs) &&
    s.rtoNs ≤ maxU64 &&
    (if s.rtoNs > 0 ∧ s.sndUna < s.bytesEmitted then s.rtoDeadlineNs ≤ maxU64 else s.rtoDeadlineNs = 0) &&
    c.minCwndQ16 ≤ s.fcwndQ16 && s.fcwndQ16 ≤ wMax &&
    c.minCwndQ16 ≤ s.ncwndQ16 && s.ncwndQ16 ≤ wMax &&
    s.fabricMarkerNs ≤ maxSwiftTimeNs &&
    s.nicMarkerNs ≤ maxSwiftTimeNs &&
    s.lastSendNs ≤ maxSwiftTimeNs &&
    (s.hasSample || (s.smoothedRttNs = 0 && s.smoothedDelayNs = 0 && s.interPacketGapNs = 0)) &&
    (effectiveCwndQ16 s < Q16 || s.interPacketGapNs = 0) &&
    (if s.inRetransmit then s.retransmitCount ≥ 1 else s.retransmitCount = 0) &&
    (!s.pacerArmed || !s.pauseParked) &&
    ((s.status = .finished) ↔ (s.sndUna = c.totalBytes)) &&
    (s.status ≠ .stopped || (!s.pacerArmed && s.nextTickNs > stopTimeNs))

/-- Status after a sender transition given whether the pacer is armed, stopped, or parked. -/
def settleStatus (c : SenderConfig) (s : SenderState) (parked : Status) : Status :=
  if s.sndUna ≥ c.totalBytes then .finished
  else if s.pacerArmed then .scheduled
  else parked

/-- Arm a single pacing timer if not already armed, data remains, the window is open,
    and the sender is not parked by host link flow control. -/
def maybeSchedulePace (c : SenderConfig) (s : SenderState) (nowNs stopTimeNs : Nat) :
    Except Refusal (SenderState × Option Nat) :=
  if s.pacerArmed then
    .ok ({ s with status := settleStatus c s .blocked }, none)
  else if s.sndUna ≥ c.totalBytes then
    .ok ({ s with pauseParked := false, status := .finished }, none)
  else if s.pauseParked ∨ s.nextPsn ≥ c.totalBytes ∨ !windowOpen c s then
    .ok ({ s with status := .blocked }, none)
  else do
    let target ← firstPermittedSend s nowNs
    if target > stopTimeNs then
      .ok ({ s with nextTickNs := target, status := .stopped }, none)
    else
      .ok ({ s with pacerArmed := true, nextTickNs := target, status := .scheduled }, some target)

structure FeedbackStepResult where
  state : SenderState
  supersededRtoNs : Option Nat
  newRtoNs : Option Nat
  paceTimerNs : Option Nat
  completedNow : Bool
  deriving DecidableEq, Repr

/-- Sender feedback transition on `SwiftAck`, `SwiftNack`, or `SwiftResourceNack` at `nowNs = T4`
    (Falcon §§9.2.4, 10.1, 10.3.1–10.3.6). A `SwiftNack` also starts a repair, so the window is cut for the loss after the
    rule for each ACK (point 8 of the list above). -/
def onFeedback (c : SenderConfig) (s : SenderState) (stopTimeNs nowNs : Nat)
    (h : FeedbackHeader) : Except Refusal FeedbackStepResult :=
  if !h.departed then .error .unstampedPacket
  else if h.t1Ns > nowNs ∨ nowNs > maxSwiftTimeNs then .error .nonMonotoneTimestamp
  else if h.turnaroundOrT2Ns > nowNs - h.t1Ns then .error .nonMonotoneTimestamp
  else if h.rxBufferLevel > maxRxLevel then .error .inconsistentPacket
  else if h.acknowledgment > s.bytesEmitted ∨ !aligned c.mtuBytes c.totalBytes h.acknowledgment then
    .error .inconsistentPacket
  else if s.sndUna ≥ c.totalBytes ∨ h.acknowledgment < s.sndUna then
    -- Flow already finished or stale reply strictly behind `sndUna` (Falcon §9.2.4).
    .ok
      { state := s
        supersededRtoNs := none
        newRtoNs := none
        paceTimerNs := none
        completedNow := false }
  else do
    let rtt := nowNs - h.t1Ns
    let fabricDelay := rtt - h.turnaroundOrT2Ns
    let (srtt', sdelay') :=
      if !s.hasSample then (rtt, fabricDelay)
      else (emaUpdate s.smoothedRttNs rtt c.emaQ16, emaUpdate s.smoothedDelayNs fabricDelay c.emaQ16)
    let isNack := h.kind != .ack
    let oldUna := s.sndUna
    let newUna := max oldUna h.acknowledgment
    let numAcked := if newUna > oldUna then packetsForBytes (newUna - oldUna) c.mtuBytes else 0
    let fresh := h.acknowledgment > oldUna ∨ (isNack ∧ h.acknowledgment = oldUna)
    let outstandingBefore := oldUna < s.bytesEmitted
    let nextPsn' :=
      if !fresh then s.nextPsn
      else if isNack then newUna
      else max s.nextPsn newUna
    let (superseded, newRto, rtoDeadline') ←
      if fresh ∧ s.rtoNs > 0 then
        let sup := if outstandingBefore then some s.rtoDeadlineNs else none
        if newUna < s.bytesEmitted then
          let d := nowNs + s.rtoNs
          if d > maxU64 then .error .timeOverflow
          else .ok (sup, some d, d)
        else
          .ok (sup, none, 0)
      else
        .ok (none, none, s.rtoDeadlineNs)
    let completedNow := oldUna < c.totalBytes ∧ newUna ≥ c.totalBytes
    if newUna ≥ c.totalBytes then
      let doneState : SenderState :=
        { s with
          nextPsn := nextPsn'
          sndUna := newUna
          rtoDeadlineNs := rtoDeadline'
          smoothedRttNs := srtt'
          smoothedDelayNs := sdelay'
          retransmitCount := 0
          hasSample := true
          inRetransmit := false
          pauseParked := false
          status := .finished }
      .ok
        { state := doneState
          supersededRtoNs := superseded
          newRtoNs := newRto
          paceTimerNs := none
          completedNow := completedNow }
    else
      let ackWindow := computeFabricWindow c s.fcwndQ16 s.fabricMarkerNs sdelay' rtt nowNs numAcked
      let (fcwnd', fabricMarker') :=
        match h.kind with
        | .nack => cutForLoss c ackWindow rtt nowNs
        | .ack | .resourceNack => ackWindow
      let (ncwnd', nicDir', nicMarker') :=
        match h.kind with
        | .resourceNack =>
          computeNicResourceNack c s.ncwndQ16 s.ncwndDirection s.nicMarkerNs rtt nowNs
        | .ack | .nack =>
          computeNicWindow c s.ncwndQ16 s.ncwndDirection s.nicMarkerNs h.rxBufferLevel rtt nowNs
      let ipg' ← computeIpg (min fcwnd' ncwnd') rtt
      let updated : SenderState :=
        { s with
          nextPsn := nextPsn'
          sndUna := newUna
          rtoDeadlineNs := rtoDeadline'
          smoothedRttNs := srtt'
          smoothedDelayNs := sdelay'
          fcwndQ16 := fcwnd'
          ncwndQ16 := ncwnd'
          fabricMarkerNs := fabricMarker'
          nicMarkerNs := nicMarker'
          interPacketGapNs := ipg'
          retransmitCount := 0
          ncwndDirection := nicDir'
          hasSample := true
          inRetransmit := false }
      let (finalState, paceTimer) ← maybeSchedulePace c updated nowNs stopTimeNs
      .ok
        { state := finalState
          supersededRtoNs := superseded
          newRtoNs := newRto
          paceTimerNs := paceTimer
          completedNow := false }

structure TimeoutStepResult where
  state : SenderState
  newRtoNs : Nat
  paceTimerNs : Option Nat
  deriving DecidableEq, Repr

/-- Live retransmission timeout predicate. -/
def liveTimeout (s : SenderState) (nowNs : Nat) : Bool :=
  s.rtoNs > 0 && s.sndUna < s.bytesEmitted && s.rtoDeadlineNs = nowNs

/-- Sender retransmission timeout transition at `nowNs` (Falcon §10.3.2). -/
def onTimeout (c : SenderConfig) (s : SenderState) (stopTimeNs nowNs : Nat) :
    Except Refusal TimeoutStepResult :=
  if !liveTimeout s nowNs then .error .invalidState
  else if nowNs > maxSwiftTimeNs then .error .nonMonotoneTimestamp
  else do
    let retxCount' :=
      if !s.inRetransmit then 1
      else if s.retransmitCount < maxU32 then s.retransmitCount + 1 else maxU32
    let (fcwnd', fabricMarker') :=
      if retxCount' = 1 then cutForLoss c (s.fcwndQ16, s.fabricMarkerNs) s.smoothedRttNs nowNs
      else if retxCount' ≥ retransmitLimit then
        (c.minCwndQ16, nowNs)
      else
        (s.fcwndQ16, s.fabricMarkerNs)
    let scaledRtt := retransmitTimeoutScalar * s.smoothedRttNs
    if scaledRtt > maxU64 then .error .timeOverflow
    else
      let rto' := max scaledRtt c.minRtoNs
      let deadline' := nowNs + rto'
      if deadline' > maxU64 then .error .timeOverflow
      else do
        let ipg' ← computeIpg (min fcwnd' s.ncwndQ16) s.smoothedRttNs
        let updated : SenderState :=
          { s with
            nextPsn := s.sndUna
            rtoNs := rto'
            rtoDeadlineNs := deadline'
            fcwndQ16 := fcwnd'
            fabricMarkerNs := fabricMarker'
            interPacketGapNs := ipg'
            retransmitCount := retxCount'
            inRetransmit := true }
        let (finalState, paceTimer) ← maybeSchedulePace c updated nowNs stopTimeNs
        .ok
          { state := finalState
            newRtoNs := deadline'
            paceTimerNs := paceTimer }

structure Emission where
  psn : Nat
  bytes : Nat
  retransmission : Bool
  deriving DecidableEq, Repr

structure PaceStepResult where
  state : SenderState
  emitted : Option Emission
  paceTimerNs : Option Nat
  rtoTimerNs : Option Nat
  deriving DecidableEq, Repr

/-- Sender pacing timer transition at `nowNs` (phase 1). Emits at most one packet. -/
def onPace (c : SenderConfig) (s : SenderState) (stopTimeNs nowNs : Nat) (linkBlocked : Bool) :
    Except Refusal PaceStepResult :=
  if !s.pacerArmed then .error .invalidState
  else if nowNs > maxSwiftTimeNs then .error .nonMonotoneTimestamp
  else
    let disarmed := { s with pacerArmed := false }
    if s.sndUna ≥ c.totalBytes then
      .ok { state := { disarmed with pauseParked := false, status := .finished }, emitted := none, paceTimerNs := none, rtoTimerNs := none }
    else if s.nextPsn ≥ c.totalBytes then
      .ok { state := { disarmed with status := .blocked }, emitted := none, paceTimerNs := none, rtoTimerNs := none }
    else if linkBlocked then
      .ok { state := { disarmed with pauseParked := true, status := .blocked }, emitted := none, paceTimerNs := none, rtoTimerNs := none }
    else if !windowOpen c disarmed then
      .ok { state := { disarmed with status := .blocked }, emitted := none, paceTimerNs := none, rtoTimerNs := none }
    else do
      let permitted ← firstPermittedSend disarmed nowNs
      if nowNs < permitted then
        if permitted > stopTimeNs then
          .ok { state := { disarmed with nextTickNs := permitted, status := .stopped }, emitted := none, paceTimerNs := none, rtoTimerNs := none }
        else
          .ok { state := { disarmed with pacerArmed := true, nextTickNs := permitted, status := .scheduled }, emitted := none, paceTimerNs := some permitted, rtoTimerNs := none }
      else
        let psn := disarmed.nextPsn
        let size := packetSize c.mtuBytes c.totalBytes psn
        let retx := psn < disarmed.bytesEmitted
        let outstandingBefore := disarmed.sndUna < disarmed.bytesEmitted
        let nextPsn' := psn + size
        let bytesEmitted' := if retx then disarmed.bytesEmitted else nextPsn'
        let packetsEmitted' := if retx then disarmed.packetsEmitted else disarmed.packetsEmitted + 1
        if packetsEmitted' > maxU64 then .error .counterOverflow
        else do
          let (rtoTimer, rtoDeadline') ←
            if disarmed.rtoNs > 0 ∧ !outstandingBefore then
              let d := nowNs + disarmed.rtoNs
              if d > maxU64 then .error .timeOverflow
              else .ok (some d, d)
            else
              .ok (none, disarmed.rtoDeadlineNs)
          let afterSend : SenderState :=
            { disarmed with
              nextPsn := nextPsn'
              bytesEmitted := bytesEmitted'
              packetsEmitted := packetsEmitted'
              rtoDeadlineNs := rtoDeadline'
              lastSendNs := nowNs
              hasSent := true }
          let (finalState, paceTimer) ← maybeSchedulePace c afterSend nowNs stopTimeNs
          .ok
            { state := finalState
              emitted := some ⟨psn, size, retx⟩
              paceTimerNs := paceTimer
              rtoTimerNs := rtoTimer }

/-- Resume a Swift sender parked by host-link PFC or hop-by-hop credit backpressure. -/
def onResume (c : SenderConfig) (s : SenderState) (stopTimeNs nowNs : Nat) :
    Except Refusal (SenderState × Option Nat) :=
  if !s.pauseParked then .error .invalidState
  else if nowNs > maxSwiftTimeNs then .error .nonMonotoneTimestamp
  else
    let unparked := { s with pauseParked := false }
    maybeSchedulePace c unparked nowNs stopTimeNs

/-! ## Spec-level sanity theorems (endpoints, zero scaling, quantization bounds) -/

theorem flowScaleDelay_zero (w wMin wMax : Nat) :
    flowScaleDelay w wMin wMax 0 = 0 := by
  simp [flowScaleDelay, scaleTableEntry, flowScaleExact]

theorem flowScaleDelay_at_min (wMin wMax flowScaleNs : Nat) (hlt : wMin < wMax) :
    flowScaleDelay wMin wMin wMax flowScaleNs = flowScaleNs := by
  by_cases h0 : flowScaleNs = 0
  · subst h0; exact flowScaleDelay_zero wMin wMin wMax
  · simp [flowScaleDelay, scaleBin, scaleTableEntry, binWindow, flowScaleExact, h0, Nat.not_le.mpr hlt]

theorem flowScaleDelay_at_max (wMin wMax flowScaleNs : Nat) (hlt : wMin < wMax) :
    flowScaleDelay wMax wMin wMax flowScaleNs = 0 := by
  have hne : ¬ wMax ≤ wMin := Nat.not_le.mpr hlt
  simp [flowScaleDelay, scaleBin, scaleTableEntry, binWindow, flowScaleExact, hne, scaleTableLen]

theorem quantizePool_le_max (emaQ16Val cap : Nat) :
    quantizePool emaQ16Val cap ≤ maxRxLevel := by
  unfold quantizePool
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem rxBufferLevel_le_max (c : ReceiverConfig) (r : ReceiverState) :
    rxBufferLevel c r ≤ maxRxLevel := by
  unfold rxBufferLevel
  exact Nat.max_le.mpr ⟨quantizePool_le_max _ _, quantizePool_le_max _ _⟩

end SwiftSpec
