import Proof.Selective.Spec

/-!
# NSCC, the network-signal congestion control of Ultra Ethernet (R42)

A sender keeps a window of bytes. Each acknowledgement carries two signals: the ECN mark of the packet that it answers, and
its round trip, from which the sender takes the queueing delay. Together they choose one of four reactions. A trimmed packet, or
a very long delay, sets the window once per round trip to the bytes that have arrived.

## Normative source

Ultra Ethernet Consortium, *Ultra Ethernet Specification*, version 1.1 (12 October 2026). "UE" below is this document.
Its pseudocode "is a part of the algorithm itself" (§3.6.10, p. 467), so where the prose says something else, the
pseudocode holds.

* §3.6.13 (pp. 476-479): the window, the signals, the four cases.
* §3.6.13.1 (p. 479): the round trip and retransmitted packets. §3.6.4.2 (pp. 441-442) and §3.6.9.2.4 (p. 463): the service time.
* Table 3-97, §3.6.13.3 (pp. 480-482): parameters. Table 3-98 (pp. 482-483): state and its first values.
* §3.6.13.5 (pp. 483-486): `OnACK`, `OnInferredLoss`, `OnNACK`, `OnSend`, `CanSend`.
* §3.6.13.6 (pp. 486-489): the functions that they call.
* Table 3-99, §3.6.13.9 (p. 490): the bytes that the receiver counts. §3.6.9.2 (pp. 462-463): the field of the ACK.
* Who calls these functions: §3.6.10.3 (pp. 468-469, ACK), §3.6.10.5 (pp. 469-470, NACK), §3.6.10.6 (p. 470, timeout and
  inferred loss), §3.6.12.3 (pp. 472-476, order of the steps), §3.6.8.1 (pp. 458-460, when a sender may be scheduled),
  §3.6.12.2 (p. 472, nominal size), §3.5.15 (pp. 376-385, loss detection).

Second source, only for what UE leaves open: the simulator of the consortium, `ultraethernet/uet-htsim` at `65ea315b`,
`htsim/sim/uec.cpp` (called `uec.cpp` below). MRC 1.0 (Open Compute Project), §8.2-8.7, adopts the algorithm of UE.
`BRANCHES.md` has a line for each branch of the source.

## Differences from the source

1. **Where a switch marks.** UE §3.6.4.1 (p. 441) assumes that a switch sets the ECN mark when a packet leaves the queue, and
   says that the algorithm "will not perform as desired" otherwise. A switch of Days decides when the packet arrives. This
   file only reads the mark.
2. **One queue pair, one controller.** In UE all connections with the same source, destination and traffic class
   share one controller (§3.6.6, p. 456). Here each queue pair has its own, from the start of its flow to its end.
3. **Left out:** the receiver-credit controller (`rccc` is false) and the flow control TFC; the CSIG signal
   (`csig_maxdelay_enable` is false); the switch `disable_quick_adapt` (false).
4. **No back-pressure of the receiver.** `Rcv_Cwnd_Pend` is 0 and `Restore_Cwnd` is 0 in every ACK, as §3.6.13.2 permits.
   Then `apply_cwnd_penalty` changes nothing, `rcv_limit_mode` is false and `saved_cwnd` stays 0.
5. **No probe for the base round trip.** §3.6.13.7 (p. 489) recommends one after the first reply. Here `base_rtt` starts
   at the configured value and falls with the samples. `uec.cpp` sends none either, unless its option `sleek` is on.
6. **No request for an ACK.** Selective recovery acknowledges every packet, so `AckRequest` has no effect.
7. **Nominal size.** UE adds 40 bytes to the size of the transport packet (§3.6.12.2). A packet of Days has one size, which every
   link carries, and this is the nominal size. `MTU` is this size of a full packet.
8. **One link rate.** UE computes `BDP` from the slower one of the links of sender and receiver, but `max_wnd` in
   `update_base_rtt` from the link of the sender alone. Here `linkBps` is the slower one in both.
9. **Which parameters can be set:** `config_base_rtt`, `target_qdelay` and `qa_threshold`. The others have the values of Table 3-97.
10. **Integers.** UE leaves precision and rounding open (§3.6.13.3, p. 481). Here bytes and nanoseconds are natural numbers. Each
    assignment has one division, at its end, and it rounds down, as the integer variables of `uec.cpp` do. Two values have 16
    fractional bits: `alpha` and the average delay. `fi`, `alpha` and `eta` are computed once and rounded down.
11. **The largest window is at least one MTU.** Otherwise a short last packet with a very short round trip could make
    `max_wnd` smaller than one MTU, and `CanSend` would be false for ever.
12. **"`delay ~= 0`"** (p. 488) means a delay below 1000 ns, as in `uec.cpp` (line 1222).
13. **The average delay.** UE leaves the method open and allows a stored running average (p. 489). Here each sample has
    the weight 1/80 and the average starts at 0, as in `uec.cpp` (`_delay_alpha = 0.0125`). `uec.cpp` replaces the sample by
    a quarter of `base_rtt` when the packet has no mark and its delay is above the target. We do not: UE says "add this sample".
14. **A loss is inferred only by the timeout.** UE permits other methods and prescribes none (§3.5.15.4, p. 378). The timeout of
    selective recovery is one per sender and queues all unacknowledged packets again; UE has one per packet. Each newly queued
    packet is one `OnInferredLoss`.
15. **A packet that was wrongly taken for lost.** The loss has taken its bytes out of `inflight`. If it is then acknowledged before
    it is sent again, `rcvd_bytes` takes them out a second time, for good. UE has no line for this, although `inflight` is
    by definition (p. 483) the bytes sent and not yet known to be acknowledged or lost. After a timeout of Days this could be
    a full window. So the step that takes the packet off the list of repairs (`unmark_packet_for_rtx`, p. 475) adds them back,
    as `uec.cpp` does (`handleAckno`, `handleCumulativeAck`).
16. **`CanSend`.** The prose (p. 476) asks for `cwnd > inflight + MTU`, the pseudocode (p. 485) for `inflight + MTU <= cwnd`. With
    the prose, a window of one MTU would never send. We follow the pseudocode.
17. **An ACK of a packet without a record** (it is already acknowledged, so this answers a second copy) gives no round trip.
    UE says this for a NACK (p. 470) and nothing for an ACK. `uec.cpp` goes on with the average delay.
18. **Times are exact.** The service time is in ns and not in units of 128 ns with a largest value (§3.6.9.2.4). Days counts the
    arrival of a packet from its last bit and not from its first, so a round trip contains the time of the data packet on its last
    link. `config_base_rtt` must contain it too.
19. **`rcvd_bytes` does not wrap.** It keeps the unit of 256 bytes. `newlyRcvd_wrapped` below shows that the field of 24 bits with
    modular arithmetic (p. 469) gives the same. `ooo_count` is not carried, because NSCC does not use it.
20. **NACKs for other reasons than trimming** do not exist in Days with selective recovery. In UE they lower `inflight` and
    `base_rtt` only.
21. **When a sender transmits.** The four states of §3.6.8.1 are replaced by the pacer of all queue pairs
    (`LeanGuard.Days.Turn`), at the rate of the link. NSCC has a window and no rate.
22. **Nothing happens when a flow is idle,** and no eager size is computed (`GetEagerEstimate`, p. 460). UE has no rule for idle
    flows.
23. **A second NACK for the same packet.** If the packet already waits to be sent again, a NACK for it does nothing: its bytes have
    left `inflight`, and its loss has counted. UE would run `OnNACK` a second time, because the packet has a record (p. 470).
    `uec.cpp` drops the record with the first NACK and then ignores the second, as we do.

## Units and ranges

Bytes, nanoseconds, bits per second. `inflight` is an integer, because it can be negative by the rounding of `rcvd_bytes`
(less than 256 bytes). `Config.valid` keeps the times and the largest window below `2^32`. The products of the four
reactions then fit in 128 bits; at 400 Gbit/s and with a round trip of some microseconds they fit in 64.
-/

namespace NsccSpec

open LeanGuard.Days

/-! ## Parameters (Table 3-97 and §3.6.13.3) -/

def maxU32 : Nat := 2 ^ 32 - 1
def maxU64 : Nat := 2 ^ 64 - 1

/-- `delay ~= 0` (difference 12). -/
def nearZeroNs : Nat := 1000

/-- One part of the average delay that a new sample gets is 1/80 (difference 13). -/
def delayWeight : Nat := 80

/-- One in Q16.16. -/
def Q16 : Nat := 65536

structure Config where
  /-- The slower one of the links of sender and receiver (difference 8). -/
  linkBps : Nat
  /-- `MTU`: the size of a full packet. -/
  mtuBytes : Nat
  /-- `config_base_rtt`: the round trip of a full packet on the longest path without queues. -/
  baseRttNs : Nat
  /-- `target_qdelay`. -/
  targetNs : Nat
  /-- `qa_threshold`; `none` if it is switched off, which UE asks for when switches trim. -/
  qaThresholdNs : Option Nat
  deriving DecidableEq, Repr

/-- The defaults of §3.6.13.3 (p. 482). With trimming the target is 0.75 of the base round trip and `qa_threshold` is off;
without it the target is the base round trip. `qa_threshold` is then `(drop threshold / Plane_BDP - 1) * config_base_rtt`, which
is four base round trips for the recommended drop threshold of `5 * Plane_BDP`. UE also calls this four times the target, which is
the same as long as the target has its default. If a scenario sets another target, `qa_threshold` stays as it is here. -/
def Config.default (linkBps mtuBytes baseRttNs : Nat) (trimming : Bool) : Config :=
  if trimming then ⟨linkBps, mtuBytes, baseRttNs, 3 * baseRttNs / 4, none⟩
  else ⟨linkBps, mtuBytes, baseRttNs, baseRttNs, some (4 * baseRttNs)⟩

/-- `BDP = min(linkspeeds) * config_base_rtt` (p. 481), in bytes. -/
def Config.bdp (c : Config) : Nat := c.linkBps * c.baseRttNs / 8_000_000_000

/-- `fi = 5 * MTU * scaling_a`, with `scaling_a = BDP / 150000`. -/
def Config.fi (c : Config) : Nat := c.mtuBytes * c.bdp / 30_000

/-- `alpha = 4.0 * scaling_a * scaling_b * MTU / target_qdelay` in bytes per ns, with 16 fractional bits. Because
`scaling_b = target_qdelay / 12000 ns`, the target cancels: `alpha = 4 * MTU * BDP / (150000 * 12000)`. -/
def Config.alphaQ16 (c : Config) : Nat := Q16 * c.mtuBytes * c.bdp / 450_000_000

/-- `eta = 0.15 * MTU * scaling_a`. -/
def Config.eta (c : Config) : Nat := c.mtuBytes * c.bdp / 1_000_000

/-- `adjust_bytes_threshold = 8 * MTU`. -/
def Config.adjustBytes (c : Config) : Nat := 8 * c.mtuBytes

/-- `adjust_period_threshold = config_base_rtt`. -/
def Config.adjustPeriodNs (c : Config) : Nat := c.baseRttNs

/-- `1.5 * linkspeed * base_rtt`: `MaxWnd` for the configured round trip, `max_wnd` for a measured one (p. 488). At
least one MTU (difference 11). -/
def Config.maxWndAt (c : Config) (baseRttNs : Nat) : Nat :=
  max c.mtuBytes (3 * c.linkBps * baseRttNs / 16_000_000_000)

/-- What is admitted. -/
def Config.valid (c : Config) : Bool :=
  1 ≤ c.linkBps && c.linkBps ≤ maxU64 && 1 ≤ c.mtuBytes && c.mtuBytes ≤ maxU32 &&
    1 ≤ c.baseRttNs && c.baseRttNs ≤ maxU32 && 1 ≤ c.targetNs && c.targetNs ≤ maxU32 &&
    c.qaThresholdNs.all (· ≤ maxU64) && c.maxWndAt c.baseRttNs ≤ maxU32

/-! ## State of the sender (Table 3-98) -/

structure State where
  cwnd : Nat
  inflight : Int
  baseRttNs : Nat
  maxWnd : Nat
  /-- Bytes that arrived since quick adapt last looked. -/
  achievedBytes : Nat
  /-- Bytes that arrived since the window was last adjusted. -/
  receivedBytes : Nat
  /-- Bytes in a row that saw no delay. -/
  fiCount : Nat
  triggerQa : Bool
  /-- `qa_endtime`; 0 before the first look. -/
  qaEndNs : Nat
  bytesToIgnore : Nat
  bytesIgnored : Nat
  /-- The increase that waits to be applied, in bytes times bytes of window. -/
  incBytes : Nat
  lastAdjustNs : Nat
  increaseMode : Bool
  lastDecNs : Nat
  /-- The average delay in ns with 16 fractional bits. -/
  avgDelayQ16 : Nat
  /-- `pdc.prev_rcvd_bytes` in units of 256 bytes. -/
  prevRcvdUnits : Nat
  deriving DecidableEq, Repr

/-- The controller of a flow that starts at `startNs`. The flow starts with the largest window (§3.6.5.4, p. 454). For a later
stage of a collective, this is the time at which the stage starts. -/
def init (c : Config) (startNs : Nat) : State :=
  { cwnd := c.maxWndAt c.baseRttNs
    inflight := 0
    baseRttNs := c.baseRttNs
    maxWnd := c.maxWndAt c.baseRttNs
    achievedBytes := 0
    receivedBytes := 0
    fiCount := 0
    triggerQa := false
    qaEndNs := 0
    bytesToIgnore := 0
    bytesIgnored := 0
    incBytes := 0
    lastAdjustNs := startNs
    increaseMode := false
    lastDecNs := startNs
    avgDelayQ16 := 0
    prevRcvdUnits := 0 }

/-! ## The round trip and the delay (§3.6.13.1, §3.6.13.6) -/

/-- `pkt_tx_state`: what the sender keeps of a packet until it is acknowledged. -/
structure SendRecord where
  /-- When its last copy left. -/
  sentNs : Nat
  /-- How often it was sent again: 0, 1, or 2 for "more than once". -/
  resends : Nat
  deriving DecidableEq, Repr

/-- `calculate_rtt` (p. 486). `retx` is the flag of the packet that is answered: set if that copy was a retransmission. The
sample is valid only if it is clear which copy is answered. -/
def calculateRtt (record : SendRecord) (nowNs serviceNs : Nat) (retx : Bool) : Option Nat :=
  if (record.resends = 0 ∧ retx = false) ∨ (record.resends = 1 ∧ retx = true) then
    some (nowNs - (record.sentNs + serviceNs))
  else none

/-- `update_base_rtt` (p. 488). It does not touch `cwnd`. -/
def updateBaseRtt (c : Config) (rttNs : Nat) (s : State) : State :=
  if rttNs < s.baseRttNs then { s with baseRttNs := rttNs, maxWnd := c.maxWndAt rttNs } else s

/-- `update_delay` (p. 489, difference 13). -/
def updateDelay (delayNs : Nat) (s : State) : State :=
  { s with avgDelayQ16 := ((delayWeight - 1) * s.avgDelayQ16 + Q16 * delayNs) / delayWeight }

/-- `get_avg_delay` in whole ns. -/
def avgDelayNs (s : State) : Nat := s.avgDelayQ16 / Q16

/-! ## The reactions (§3.6.13.6) -/

/-- `fast_increase` (p. 488). -/
def fastIncrease (c : Config) (newly delayNs : Nat) (s : State) : State :=
  if delayNs < nearZeroNs then
    let count := s.fiCount + newly
    if count > s.cwnd ∨ s.increaseMode = true then
      -- `fi_scale = 0.25 * scaling_a = BDP / 600000`
      { s with fiCount := count
               cwnd := min (s.cwnd + newly * c.bdp / 600_000) s.maxWnd
               increaseMode := true }
    else { s with fiCount := count, increaseMode := false }
  else { s with fiCount := 0, increaseMode := false }

/-- `proportional_increase` (p. 487): no mark, and the delay is below the target. -/
def proportionalIncrease (c : Config) (newly delayNs : Nat) (s : State) : State :=
  let s := fastIncrease c newly delayNs s
  if s.increaseMode then s
  else { s with incBytes := s.incBytes + c.alphaQ16 * newly * (c.targetNs - delayNs) / Q16 }

/-- `fair_increase` (p. 487): no mark, and the delay is at the target or above. -/
def fairIncrease (c : Config) (newly : Nat) (s : State) : State :=
  { s with incBytes := s.incBytes + c.fi * newly }

/-- `cwnd * max(1 - gamma * (avg - target) / avg, max_md_jump)` with `gamma = 4/5` and `max_md_jump = 1/2`. The first
factor is `(avg + 4 * target) / (5 * avg)`. -/
def decreased (cwnd avgNs targetNs : Nat) : Nat :=
  max (cwnd * (avgNs + 4 * targetNs) / (5 * avgNs)) (cwnd / 2)

/-- `multiplicative_decrease` (p. 487): a mark, and the delay is at the target or above. The window falls only if the average
delay is above the target too, and more than one base round trip has passed since the last time. -/
def multiplicativeDecrease (c : Config) (nowNs : Nat) (s : State) : State :=
  let s := { s with increaseMode := false, fiCount := 0 }
  if avgDelayNs s > c.targetNs ∧ nowNs - s.lastDecNs > s.baseRttNs then
    { s with cwnd := max (decreased s.cwnd (avgDelayNs s) c.targetNs) c.mtuBytes, lastDecNs := nowNs }
  else s

/-- The delay is long enough for quick adapt without a loss. -/
def Config.veryLate (c : Config) (delayNs : Nat) : Bool :=
  match c.qaThresholdNs with
  | none => false
  | some threshold => threshold < delayNs

/-- `quick_adapt` (pp. 487-488). The result is true if the window was set, or if this packet is one of those that were on their
way when it was set. Then the step ends here. The first look only starts the first interval. -/
def quickAdapt (c : Config) (nowNs : Nat) (isLoss marked : Bool) (delayNs : Nat) (s : State) : Bool × State :=
  if s.bytesIgnored < s.bytesToIgnore ∧ marked = true then
    (true, { s with incBytes := 0, receivedBytes := 0 })
  else if s.qaEndNs ≤ nowNs then
    let next := { s with achievedBytes := 0, qaEndNs := nowNs + s.baseRttNs + c.targetNs }
    -- `qa_gate = 3`: less than an eighth of the largest window has arrived
    if s.qaEndNs ≠ 0 ∧ (s.triggerQa || isLoss || c.veryLate delayNs) = true ∧ s.achievedBytes < s.maxWnd / 8 then
      (true, { next with
        cwnd := max s.achievedBytes c.mtuBytes
        -- `bytes_to_ignore` is unsigned, so a negative `inflight` counts as 0
        bytesToIgnore := s.inflight.toNat
        bytesIgnored := 0
        triggerQa := false
        incBytes := 0
        receivedBytes := 0 })
    else (false, next)
  else (false, s)

/-- `fulfill_adjustment` (p. 486). -/
def fulfill (c : Config) (nowNs : Nat) (s : State) : State :=
  let increased := s.cwnd + s.incBytes / s.cwnd
  let late : Bool := c.adjustPeriodNs ≤ nowNs - s.lastAdjustNs
  { s with
    cwnd := min (if late then increased + c.eta else increased) s.maxWnd
    lastAdjustNs := if late then nowNs else s.lastAdjustNs
    incBytes := 0
    receivedBytes := 0 }

/-! ## What the receiver returns (§3.6.13.9, p. 490) -/

/-- `Rcvd_Bytes`: the bytes of all packets that the receiver has accepted, in units of 256 bytes, rounded up. A trimmed packet
and a second copy do not count. -/
def rcvdUnits (rcvdBytes : Nat) : Nat := (rcvdBytes + 255) / 256

/-- `newly_rcvd_bytes` (§3.6.10.3, p. 468). An ACK that comes late says nothing new. -/
def newlyRcvd (units prev : Nat) : Nat := (units - prev) * 256

/-! ## The steps of the sender (§3.6.13.5) -/

/-- What an ACK says to the controller. -/
structure Ack where
  /-- `pds.ack_cc_state.rcvd_bytes`. -/
  rcvdUnits : Nat
  /-- `pds.flags.m`: the packet that is answered had the ECN mark. -/
  marked : Bool
  /-- `pds.flags.retx`: the packet that is answered was a retransmission. -/
  retx : Bool
  /-- `Service_Time`: from the arrival of that packet to the departure of the ACK. -/
  serviceNs : Nat
  /-- What the sender has kept of that packet; `none` if it was already acknowledged (difference 17). -/
  record : Option SendRecord
  deriving DecidableEq, Repr

/-- `NSCC.OnACK` (pp. 483-484). -/
def onAck (c : Config) (nowNs : Nat) (a : Ack) (s : State) : State :=
  let newly := newlyRcvd a.rcvdUnits s.prevRcvdUnits
  let s := { s with
    prevRcvdUnits := max s.prevRcvdUnits a.rcvdUnits
    inflight := s.inflight - newly
    bytesIgnored := s.bytesIgnored + newly
    receivedBytes := s.receivedBytes + newly
    achievedBytes := s.achievedBytes + newly }
  match a.record.bind fun r => calculateRtt r nowNs a.serviceNs a.retx with
  | none => s
  | some rttNs =>
    let s := updateBaseRtt c rttNs s
    let delayNs := rttNs - s.baseRttNs
    let s := updateDelay delayNs s
    let (done, s) := quickAdapt c nowNs false a.marked delayNs s
    if done then s
    else
      let s :=
        match a.marked, decide (c.targetNs ≤ delayNs) with
        | false, true => fairIncrease c newly s
        | false, false => proportionalIncrease c newly delayNs s
        | true, true => multiplicativeDecrease c nowNs s
        | true, false => s
      if c.adjustPeriodNs ≤ nowNs - s.lastAdjustNs ∨ c.adjustBytes < s.receivedBytes then fulfill c nowNs s else s

/-- Where the packet was trimmed: `UET_TRIMMED` or `UET_TRIMMED_LASTHOP`. The two differ only if the receiver-credit
controller runs beside NSCC, which it does not here. -/
inductive TrimReason where
  | trimmed
  | trimmedLastHop
  deriving DecidableEq, Repr

/-- What a NACK for a trimmed packet says to the controller. It names a packet that the sender still has a record of; otherwise
nothing happens (§3.6.10.5, p. 470). -/
structure Nack where
  reason : TrimReason
  /-- The nominal size of the packet before it was trimmed. -/
  bytes : Nat
  retx : Bool
  record : SendRecord
  deriving DecidableEq, Repr

/-- The window after one packet was lost: `max(cwnd - nominal_pktsize, MTU)`. -/
def lessOne (c : Config) (bytes cwnd : Nat) : Nat := max (cwnd - bytes) c.mtuBytes

/-- `NSCC.OnNACK` (pp. 484-485) for both reasons. The service time counts as 0 and the packet as marked. -/
def onNack (c : Config) (nowNs : Nat) (n : Nack) (s : State) : State :=
  let s := { s with inflight := s.inflight - n.bytes }
  let s :=
    match calculateRtt n.record nowNs 0 n.retx with
    | none => s
    | some rttNs => updateBaseRtt c rttNs s
  let s := updateDelay c.baseRttNs s
  let s := { s with bytesIgnored := s.bytesIgnored + n.bytes, triggerQa := true }
  let (done, s) := quickAdapt c nowNs true true 0 s
  if done then s else { s with cwnd := lessOne c n.bytes s.cwnd }

/-- `NSCC.OnInferredLoss` (p. 484), for one packet. It does not start quick adapt. -/
def onInferredLoss (c : Config) (bytes : Nat) (s : State) : State :=
  { s with
    cwnd := lessOne c bytes s.cwnd
    bytesIgnored := s.bytesIgnored + bytes
    inflight := s.inflight - bytes }

/-- `unmark_packet_for_rtx` (p. 475): packets with `bytes` in all, which were taken for lost, are acknowledged before they were
sent again (difference 15). It comes before `onAck` of the same ACK (p. 472). -/
def onUnmark (bytes : Nat) (s : State) : State := { s with inflight := s.inflight + bytes }

/-- `NSCC.OnSend` (p. 485), for new packets and retransmissions. -/
def onSend (bytes : Nat) (s : State) : State := { s with inflight := s.inflight + bytes }

/-- `NSCC.CanSend` (p. 485). It asks for the room of a full packet, also if the next one is shorter. -/
def canSend (c : Config) (s : State) : Bool := s.inflight + c.mtuBytes ≤ s.cwnd

/-! ## Which event of selective recovery calls which step

The sender of a queue pair is the sender of selective recovery (`SelectiveSpec`), the controller, and the records of the packets
that are not yet acknowledged. Three things differ from a sender with another controller:

* Retransmissions wait for the window too (`update_state`, p. 475). Without NSCC they pass it.
* `window_bytes` is not used.
* The rate is the rate of the link. -/

structure Sender where
  recovery : SelectiveSpec.SelectiveSenderState
  control : State
  /-- Ordinals of packets that were sent and are not acknowledged, with their records. -/
  records : List (Nat × SendRecord)
  deriving DecidableEq, Repr

def Sender.record (s : Sender) (ord : Nat) : Option SendRecord :=
  (s.records.find? (·.1 = ord)).map (·.2)

/-- The nominal sizes of the packets `ords`. -/
def sizesOf (c : SelectiveSpec.Config) (ords : List Nat) : List Nat :=
  ords.map (SelectiveSpec.sizeOfOrd c.sender.mtuBytes c.sender.totalBytes)

/-- The packets that a step has newly taken for lost, in ascending order. -/
def marked (before after : SelectiveSpec.SelectiveSenderState) : List Nat :=
  after.pendingRepairs.filter fun ord => !SelectiveSpec.mem ord before.pendingRepairs

/-- The packets that a step has taken off the list of repairs. -/
def unmarked (before after : SelectiveSpec.SelectiveSenderState) : List Nat :=
  before.pendingRepairs.filter fun ord => !SelectiveSpec.mem ord after.pendingRepairs

/-- What the sender could do if it were its turn. The reorder window holds back new packets only; the congestion window holds
back both. -/
def need (r : SelectiveSpec.Config) (c : Config) (s : Sender) : Turn.Need :=
  let q := s.recovery
  if SelectiveSpec.isComplete r q then .finished
  else if q.exhausted then .exhausted
  else if !SelectiveSpec.hasSendWork r q || !canSend c s.control ||
      (q.pendingRepairs.isEmpty && q.unaOrd + r.reorderPackets ≤ q.highOrd) then .rest
  else .send

/-- What comes next after a step: a tick, a place at the card, or neither (`LeanGuard.Days.Turn`). -/
def settle (r : SelectiveSpec.Config) (c : Config) (byNs stopNs : Nat) (s : Sender) : Sender :=
  let turn := SelectiveSpec.turnNs r c.linkBps s.recovery
  { s with recovery.pacer := s.recovery.pacer.next (need r c s) turn turn byNs stopNs }

/-- A flow that starts at `startNs`, or a later stage of a collective (`gated`) at the time at which it starts. -/
def initSender (c : Config) (startNs : Nat) (gated : Bool) : Sender :=
  { recovery := SelectiveSpec.initialSender startNs gated, control := init c startNs, records := [] }

/-- The tick: the turn has come. -/
def tick (r : SelectiveSpec.Config) (c : Config) (nowNs stopNs : Nat) (s : Sender) : Sender :=
  settle r c nowNs stopNs { s with recovery.pacer := .resting }

/-- The record of a packet that leaves now. -/
def SendRecord.sentAgain (old : Option SendRecord) (nowNs : Nat) : SendRecord :=
  { sentNs := nowNs, resends := (old.map fun o => min 2 (o.resends + 1)).getD 0 }

/-- **A packet leaves** at `nowNs`: `OnSend`. The next frame can leave at `endNs`. -/
def frame (r : SelectiveSpec.Config) (c : Config) (nowNs endNs stopNs : Nat) (s : Sender) :
    Option (Sender × Roce.Emission × Option Nat) :=
  match SelectiveSpec.nextOrdinal r s.recovery, SelectiveSpec.send r nowNs s.recovery with
  | some ord, some (recovery, emitted, timer) =>
    let records := (ord, SendRecord.sentAgain (s.record ord) nowNs) :: s.records.filter (·.1 ≠ ord)
    some (settle r c endNs stopNs ⟨recovery, onSend emitted.bytes s.control, records⟩, emitted, timer)
  | _, _ => none

/-- An ACK of a pair with NSCC: the selective ACK and the three values that NSCC adds. -/
structure AckPacket where
  sack : SelectiveSpec.SelectiveAck
  rcvdUnits : Nat
  serviceNs : Nat
  retx : Bool
  deriving DecidableEq, Repr

/-- **An ACK**, which changes selective recovery from `s.recovery` to `after`: `unmark_packet_for_rtx` for each packet that it takes
off the list of repairs, then `OnACK` with the record that the packet had before this ACK. A pair that has given up ignores it. -/
def controlAck (r : SelectiveSpec.Config) (c : Config) (nowNs : Nat) (a : AckPacket)
    (after : SelectiveSpec.SelectiveSenderState) (s : Sender) : State :=
  if s.recovery.exhausted then s.control
  else
    onAck c nowNs ⟨a.rcvdUnits, a.sack.ceEcho, a.retx, a.serviceNs, s.record a.sack.triggerOrd⟩
      (onUnmark (sizesOf r (unmarked s.recovery after)).sum s.control)

/-- **A NACK** for the trimmed packet `target`: `OnNACK`, if selective recovery now takes the packet for lost. It does not if
the packet is acknowledged, if it already waits to be sent again, or if the retries are used up. -/
def controlNack (r : SelectiveSpec.Config) (c : Config) (nowNs : Nat) (reason : TrimReason) (retx : Bool) (target : Nat)
    (after : SelectiveSpec.SelectiveSenderState) (s : Sender) : State :=
  match marked s.recovery after, s.record target with
  | [_], some record =>
    onNack c nowNs ⟨reason, SelectiveSpec.sizeOfOrd r.sender.mtuBytes r.sender.totalBytes target, retx, record⟩ s.control
  | _, _ => s.control

/-- **The timeout:** `OnInferredLoss` for each packet that is now newly taken for lost (difference 14). A packet that already
waits to be sent again has left `inflight` before. -/
def controlTimeout (r : SelectiveSpec.Config) (c : Config) (after : SelectiveSpec.SelectiveSenderState) (s : Sender) : State :=
  (sizesOf r (marked s.recovery after)).foldl (fun q bytes => onInferredLoss c bytes q) s.control

/-- An ACK arrives. No result for an ACK that selective recovery refuses. -/
def ack (r : SelectiveSpec.Config) (c : Config) (nowNs stopNs : Nat) (a : AckPacket) (s : Sender) :
    Option (Sender × SelectiveSpec.TimerChange) :=
  (SelectiveSpec.applyAck r nowNs a.sack s.recovery).map fun (after, timers) =>
    let records := s.records.filter fun p => after.unaOrd ≤ p.1 && !SelectiveSpec.mem p.1 after.acked
    (settle r c nowNs stopNs ⟨after, controlAck r c nowNs a after s, records⟩, timers)

/-- A NACK arrives. No result for a NACK that selective recovery refuses. -/
def nack (r : SelectiveSpec.Config) (c : Config) (nowNs stopNs : Nat) (reason : TrimReason) (retx : Bool)
    (n : SelectiveSpec.SelectiveNack) (s : Sender) : Option (Sender × SelectiveSpec.TimerChange) :=
  (SelectiveSpec.applyNack r nowNs n s.recovery).map fun (after, timers) =>
    (settle r c nowNs stopNs ⟨after, controlNack r c nowNs reason retx n.targetOrd after s, s.records⟩, timers)

/-- The timeout. A stale one does nothing. -/
def timeout (r : SelectiveSpec.Config) (c : Config) (nowNs stopNs generation : Nat) (s : Sender) :
    Sender × SelectiveSpec.TimerChange :=
  if SelectiveSpec.liveTimeout s.recovery nowNs generation then
    let (after, timers) := SelectiveSpec.applyTimeout r nowNs s.recovery
    (settle r c nowNs stopNs ⟨after, controlTimeout r c after s, s.records⟩, timers)
  else (s, ⟨none, none⟩)

/-- The receiver adds the size of a packet that it accepts (`OnRX`, p. 490). A second copy does not count. -/
def countRcvd (rcvdBytes bytes : Nat) : SelectiveSpec.ReceiverAction → Nat
  | .ack | .outOfOrderAck => rcvdBytes + bytes
  | .duplicateAck | .outOfWindowDrop | .oldDuplicateDrop => rcvdBytes

/-! ## Facts -/

/-- The field of 24 bits with modular arithmetic (§3.6.10.3, p. 469) gives the same as a count that does not wrap, if the
two values are less than half the range apart, which is 2 GB. -/
theorem newlyRcvd_wrapped (units prev : Nat) (h : units < prev + 2 ^ 23) (h' : prev ≤ units + 2 ^ 23) :
    (let d := (units % 2 ^ 24 + 2 ^ 24 - prev % 2 ^ 24) % 2 ^ 24
     if d < 2 ^ 23 then d * 256 else 0) = newlyRcvd units prev := by
  simp only [newlyRcvd]
  split <;> omega

/-- The window and its limit always have room for a full packet. -/
def Roomy (c : Config) (s : State) : Prop := c.mtuBytes ≤ s.cwnd ∧ c.mtuBytes ≤ s.maxWnd

theorem roomy_init (c : Config) (t : Nat) : Roomy c (init c t) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem roomy_updateBaseRtt {c : Config} {s : State} (rtt : Nat) (h : Roomy c s) : Roomy c (updateBaseRtt c rtt s) := by
  unfold updateBaseRtt
  split
  · exact ⟨h.1, Nat.le_max_left _ _⟩
  · exact h

theorem roomy_quickAdapt {c : Config} {s : State} (now : Nat) (l m : Bool) (d : Nat) (h : Roomy c s) :
    Roomy c (quickAdapt c now l m d s).2 := by
  unfold quickAdapt
  split
  · exact h
  · split
    · dsimp only
      split
      · exact ⟨Nat.le_max_right _ _, h.2⟩
      · exact h
    · exact h

theorem roomy_fulfill {c : Config} {s : State} (now : Nat) (h : Roomy c s) : Roomy c (fulfill c now s) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨Nat.le_min.mpr ⟨?_, h₂⟩, h₂⟩
  generalize s.incBytes / s.cwnd = increase
  split <;> omega

theorem roomy_proportionalIncrease {c : Config} {s : State} (n d : Nat) (h : Roomy c s) :
    Roomy c (proportionalIncrease c n d s) := by
  obtain ⟨h₁, h₂⟩ := h
  have fast : Roomy c (fastIncrease c n d s) := by
    unfold fastIncrease
    split
    · dsimp only
      split
      · exact ⟨by simp only; omega, h₂⟩
      · exact ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂⟩
  unfold proportionalIncrease
  dsimp only
  split <;> exact fast

theorem roomy_multiplicativeDecrease {c : Config} {s : State} (now : Nat) (h : Roomy c s) :
    Roomy c (multiplicativeDecrease c now s) := by
  unfold multiplicativeDecrease
  dsimp only
  split
  · exact ⟨Nat.le_max_right _ _, h.2⟩
  · exact h

theorem roomy_onAck {c : Config} {s : State} (now : Nat) (a : Ack) (h : Roomy c s) : Roomy c (onAck c now a s) := by
  unfold onAck
  dsimp only
  split
  · exact h
  · rename_i rtt _
    generalize hq : quickAdapt c now false a.marked _ _ = q
    have hr : Roomy c q.2 := by
      rw [← hq]
      apply roomy_quickAdapt
      change Roomy c (updateBaseRtt c rtt _)
      apply roomy_updateBaseRtt
      exact h
    split
    · exact hr
    · have react : ∀ x : State, Roomy c x →
          Roomy c (if c.adjustPeriodNs ≤ now - x.lastAdjustNs ∨ c.adjustBytes < x.receivedBytes then fulfill c now x
            else x) := by
        intro x hx
        split
        · exact roomy_fulfill now hx
        · exact hx
      apply react
      split
      · exact hr
      · exact roomy_proportionalIncrease _ _ hr
      · exact roomy_multiplicativeDecrease now hr
      · exact hr

theorem roomy_onNack {c : Config} {s : State} (now : Nat) (n : Nack) (h : Roomy c s) : Roomy c (onNack c now n s) := by
  unfold onNack
  dsimp only
  generalize hq : quickAdapt c now true true 0 _ = q
  have hr : Roomy c q.2 := by
    rw [← hq]
    apply roomy_quickAdapt
    split
    · exact h
    · change Roomy c (updateBaseRtt c _ _)
      apply roomy_updateBaseRtt
      exact h
  split
  · exact hr
  · exact ⟨Nat.le_max_right _ _, hr.2⟩

theorem roomy_onInferredLoss {c : Config} {s : State} (bytes : Nat) (h : Roomy c s) :
    Roomy c (onInferredLoss c bytes s) :=
  ⟨Nat.le_max_right _ _, h.2⟩

/-- So a sender with nothing on its way can always send. -/
theorem canSend_of_roomy {c : Config} {s : State} (h : Roomy c s) (idle : s.inflight ≤ 0) : canSend c s = true := by
  have := h.1
  simp only [canSend, decide_eq_true_eq]
  omega

/-- Several losses at once are one loss of all their bytes, so their order does not matter. -/
theorem losses_eq_sum (c : Config) (sizes : List Nat) (s : State) (h : Roomy c s) :
    sizes.foldl (fun q bytes => onInferredLoss c bytes q) s = onInferredLoss c sizes.sum s := by
  induction sizes generalizing s with
  | nil =>
    have := h.1
    simp [onInferredLoss, lessOne, Nat.max_eq_left this]
  | cons b rest ih =>
    rw [List.foldl_cons, ih _ (roomy_onInferredLoss b h)]
    simp only [onInferredLoss, lessOne, List.sum_cons, State.mk.injEq, and_true, true_and]
    refine ⟨by omega, by push_cast; omega, by omega⟩

end NsccSpec
