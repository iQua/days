import Proof.Spray.Spec
import Proof.Swift.Spec

/-!
# Protective Load Balancing, PLB (R29)

A Swift sender counts, round by round, how many of its acknowledged packets saw a long delay. After enough congested rounds in
a row it draws a new flow label. The switches hash the label when they choose among equal-cost links, so from then on its
packets take another path. This file is written from the sources below. No Rust of Days exists for it yet.

## Normative source

Open Compute Project, *Falcon Networking Transport Protocol Specification*, version 1.2.0 (8 November 2026). Page numbers are
those printed at the foot of the page.

* **§10.4 (pp. 96-97), text and `ComputePlb`:** a congested ACK, a round, a congested round, the count of congested rounds in a
  row, the move, and what each of them resets. `congestedAck`, `roundEnds`, `roundCongested`, `computePlb`.
* **§10.5.3, Table 19 (pp. 98-99):** the three parameters. `Config`.
* **§10.5.6, Table 22 (p. 100):** the three state variables. `State`.
* **§10.5.5, Table 21 (p. 100) and §10.6.2.1, Table 24 (p. 107):** `num_packets_acked`. `ackEvent`.
* **§10.5.7, Table 23 (p. 101), `randomize_path`, and §10.6.2.2, Table 25 (p. 109), `flow_label`:** the result of a move is a new
  20-bit flow label. `labelOf`.
* **§10.3.1 (pp. 90-92):** the smoothed delay, the delay target and the windows that `ComputePlb` reads. They are those of
  `Proof/Swift/Spec.lean`.
* **§10.6.2.1 (p. 104) and Table 24 (p. 105):** the events ACK, NACK and retransmission. `runsPlb`, `onTimeout`.
* **§6.4 (p. 16):** switches hash the flow label, and PLB moves a flow by changing it. `Pair.dataRank`.
* **§9.1.4.1 (p. 74) and §9.1.5 (p. 76):** a retransmitted packet may have another label than the first copy. `onFrame`.
* **§9.1.6 (p. 77):** an ACK has the flow label of the packet that it answers. `feedbackLabel`.

## Other sources

They fill what Falcon leaves open, and points 6 to 8 below list where they have other rules.

* **The PLB paper:** M. A. Qureshi et al., *PLB: Congestion Signals are Simple and Effective for Network Load Balancing*, ACM
  SIGCOMM 2022, Algorithm 1 (p. 209), Algorithm 2 (p. 210), §3.4 (pp. 210-211).
* **Linux v6.12**, `net/ipv4/tcp_plb.c`.
* **Isekai**, the Falcon simulator of the authors of Falcon, https://github.com/falcon-transport/isekai at commit
  `ab3a0282dbfba6edcdf80786efdcef006ddaa6c8`, `isekai/host/falcon/rue/algorithm/swift.h` (`ComputePlb`, lines 1140-1176) and
  `swift.cc` (lines 327-330). It settles points 2, 3, 4 and 11 where the text of Falcon is short.

## Differences from the source

1. **One path for each connection.** Falcon can give a connection up to four paths, each with its own label whose two lowest
   bits name the path (§9.1.1, p. 69), its own window and its own PLB state. A Swift pair of Days has one path, so it has one
   PLB state and all 20 bits of its label are free.
2. **When the rule runs.** §10.4 says "at every ACK event" and prints no call. Here it runs once for each feedback packet to
   which Swift applies its rule for the network window, after that rule, at the same nanosecond. A label that it changes holds
   for each packet that the card takes from then on. Falcon may skip events when its rate engine is busy (§10.6.1, pp. 102-104)
   and its result returns through a queue; Days has neither.
3. **Which feedback is an ACK event.** Falcon reports a missing packet in the bitmap of an extended ACK, which is an ACK event
   (Table 24: `eack`). In Days a Go-back-N NACK (`SwiftNack`) reports it, so the rule runs for it, once, with the values of the
   ACK rule. `SwiftResourceNack` is the NACK of Falcon. It is no ACK event, so it leaves the PLB state as it is. The packets
   that it acknowledges are in no round: Table 24 sets the counter back to zero "when any RUE event is generated". (Table 21
   says "since last Ack". Isekai does as Table 24 says, and its `ComputePlb` starts with "Do not do PLB on NACK".)
   Swift drops feedback behind the first unacknowledged byte (§9.2.3, p. 84), and the feedback that completes the flow changes no
   window; the rule runs for neither.
4. **Which delay target.** `ComputePlb` reads `delay_target`, which §10.3.1 computes from the network window before the ACK
   changes it. The text does not say whether it is computed again. Here it is the same value (as in Isekai). It matters only
   with flow scaling. The smoothed delay is the one that includes this ACK, as in §10.3.1.
5. **Exact integers.** Falcon compares fractions and gives no number format. The multiplier and the threshold are Q16.16, and
   each comparison is multiplied out, so nothing is rounded. The windows are those of `SwiftSpec`, with their fractions. The
   counters do not saturate; Falcon's hardware packs the state in 24 bits (Table 24) and `num_packets_acked` in 10.
6. **A timeout does not move the flow.** In Falcon a retransmission is another event than an ACK, §10.3.2 has no output for
   the path, and a packet is sent again on its path. So the PLB state stays as it is, and no move follows. The paper
   (Algorithm 2, `RTO_retransmit`) and Linux draw a new label at each timeout and set the count of rounds to zero.
7. **No pause.** Because of its rule for timeouts, the paper stops PLB after a timeout for one to two times the expected
   recovery time (p. 211), and Linux does so too (`pause_until`). Falcon has no pause.
8. **One threshold.** The paper moves after `M = 3` congested rounds if nothing is in flight and after `N = 12` in any case.
   Linux has the same two. Falcon has only `plb_attempt_threshold`, which is `N`.
9. **The new label.** Falcon says only that the path is randomized. Here the label after the `n`-th move is a hash of the seed
   of the scenario, the flow and `n`, and `n = 0` gives the label at the start. The source leaves the first label open; Isekai
   draws it by the same generator as the later ones. As in the source, a new label can equal the old one or lead to the same
   path, and it counts as a move all the same.
10. **The hash of a switch** is that of `SpraySpec` in its `ecmp` mode, on its fabrics and with equal weights. It is not the hash
   of a real switch, and there is no WCMP.
11. **Default values.** Falcon gives none. `Config.default` has those of Isekai: 1.01, 0.5 and 5. The paper has `K = 0.5` too.
12. **Zero is refused** for each parameter, and so is a congestion threshold above one. With zero every round is congested or
   every round moves the flow; above one no round is congested.
13. **The label of a NACK.** §9.1.6 gives the rule for an ACK, and §9.1.7 says nothing about a NACK. Here a NACK has the label of
   the packet that it answers too, as in Isekai (`gen1/ack_coalescing_engine.cc`, lines 239-241).

## What follows from the rules

* **Go-back-N takes a move for a loss.** Packets with the new label can overtake packets with the old one. The receiver then
  answers with a NACK, and the sender cuts its window and sends again from the gap. Falcon tolerates some reordering before it
  retransmits (§9.1.4); Go-back-N tolerates none. The specification adds nothing to hide this.
* **Feedback for the old path still counts after a move.** Falcon does not tie an ACK to a label, and the smoothed delay is
  kept. The next move comes at the earliest `attemptThreshold` full rounds later.
* **Feedback takes the label too**, so a move changes both directions. The delay of Swift contains both.

## Units and ranges

Times are in nanoseconds, below `2^56` as in `SwiftSpec`. Windows, multiplier and threshold are Q16.16. Packets are counted as
Swift counts them. In a run a round has fewer than `2^17` packets, because a window has at most `2^16` and one feedback packet
acknowledges at most `2^16`. The products of `congestedAck` need up to 96 bits; `congestedAck_iff` gives a form that compares
the delay with one number that is constant without flow scaling. Each move needs at least one new acknowledged packet
(`acked_pos_of_roundEnds`), so the number of moves stays below the number of packets of the flow.
-/

namespace PlbSpec

open SpraySpec (Fabric hashWords flowKey dirForward)
open RailSpec (Node links)

/-! ## Parameters (§10.5.3, Table 19) -/

def Q16 : Nat := SwiftSpec.Q16

def maxU32 : Nat := 2 ^ 32 - 1

structure Config where
  /-- `plb_target_delay_multiplier`, Q16.16. -/
  targetMultiplierQ16 : Nat
  /-- `plb_congestion_threshold`, a fraction of the packets of a round, Q16.16. -/
  congestionThresholdQ16 : Nat
  /-- `plb_attempt_threshold`, in rounds. -/
  attemptThreshold : Nat
  deriving DecidableEq, Repr

/-- 1.01 (nearest Q16.16 value), 0.5 and 5 (point 11). -/
def Config.default : Config :=
  { targetMultiplierQ16 := 66191, congestionThresholdQ16 := 32768, attemptThreshold := 5 }

/-- Point 12. The upper bounds of the first and the last are the 32 bits of the field. -/
def Config.valid (c : Config) : Bool :=
  1 ≤ c.targetMultiplierQ16 && c.targetMultiplierQ16 ≤ maxU32 &&
    1 ≤ c.congestionThresholdQ16 && c.congestionThresholdQ16 ≤ Q16 &&
    1 ≤ c.attemptThreshold && c.attemptThreshold ≤ maxU32

/-! ## State (§10.5.6, Table 22) -/

structure State where
  /-- `plb_packets_acknowledged`: acknowledged packets of this round. -/
  acked : Nat
  /-- `plb_packets_congestion_acknowledged`: those of them that saw congestion. -/
  congested : Nat
  /-- `plb_reroute_attempted`: congested rounds in a row. -/
  congestedRounds : Nat
  /-- How often the flow has moved. It gives the present label (`labelOf`). -/
  moves : Nat
  deriving DecidableEq, Repr

/-- The start of a flow: no packet, no round, and its first label. -/
def State.init : State := { acked := 0, congested := 0, congestedRounds := 0, moves := 0 }

def State.valid (c : Config) (s : State) : Bool :=
  s.congested ≤ s.acked && s.congestedRounds < c.attemptThreshold

/-! ## The decision at an ACK (§10.4) -/

/-- What `ComputePlb` reads at one ACK event. -/
structure AckEvent where
  /-- `num_packets_acked`: packets that this feedback acknowledges for the first time. -/
  numAcked : Nat
  /-- `smoothed_delay`, with the sample of this ACK. -/
  smoothedDelayNs : Nat
  /-- `delay_target`, for the window before this ACK. -/
  delayTargetNs : Nat
  /-- `old_window_size`: "the minimum of fcwnd and ncwnd before Swift adjusts them at the current ACK event", Q16.16. -/
  oldWindowQ16 : Nat
  deriving DecidableEq, Repr

/-- `smoothed_delay > delay_target * plb_target_delay_multiplier`. Equality is no congestion. -/
def congestedAck (c : Config) (e : AckEvent) : Bool :=
  e.smoothedDelayNs * Q16 > e.delayTargetNs * c.targetMultiplierQ16

/-- `new_packets_acknowledged >= old_window_size`: a window of packets stands for one RTT. -/
def roundEnds (acked oldWindowQ16 : Nat) : Bool :=
  acked * Q16 ≥ oldWindowQ16

/-- Not `congested_frac < plb_congestion_threshold`: at equality the round is congested ("no less than"). -/
def roundCongested (c : Config) (acked congested : Nat) : Bool :=
  !(congested * Q16 < acked * c.congestionThresholdQ16)

/-- **`ComputePlb`** (p. 97), line by line. The second part of the result is `reroute`. -/
def computePlb (c : Config) (s : State) (e : AckEvent) : State × Bool :=
  let acked := s.acked + e.numAcked
  let congested := if congestedAck c e then s.congested + e.numAcked else s.congested
  if roundEnds acked e.oldWindowQ16 then
    if roundCongested c acked congested then
      if s.congestedRounds + 1 ≥ c.attemptThreshold then
        ({ acked := 0, congested := 0, congestedRounds := 0, moves := s.moves + 1 }, true)
      else
        ({ s with acked := 0, congested := 0, congestedRounds := s.congestedRounds + 1 }, false)
    else
      ({ s with acked := 0, congested := 0, congestedRounds := 0 }, false)
  else
    ({ s with acked := acked, congested := congested }, false)

/-! ## The sender: Swift with PLB beside it

PLB reads Swift and changes nothing in it. -/

structure Sender where
  swift : SwiftSpec.SenderState
  plb : State
  deriving DecidableEq, Repr

def initialSender (c : SwiftSpec.SenderConfig) (startNs stopTimeNs : Nat) (gated : Bool) : Sender :=
  { swift := SwiftSpec.initialSender c startNs stopTimeNs gated, plb := State.init }

/-- Whether a feedback packet that Swift accepts is an ACK event (point 3): no NACK for the receive buffer, not behind the first
unacknowledged byte, and the flow does not end with it. -/
def runsPlb (c : SwiftSpec.SenderConfig) (before : SwiftSpec.SenderState) (h : SwiftSpec.FeedbackHeader) : Bool :=
  h.kind != .resourceNack && before.sndUna ≤ h.acknowledgment && h.acknowledgment < c.totalBytes

/-- The delay target that Swift compares with at the same feedback packet (§10.3.4 `FabricDelayTarget`, point 4). -/
def delayTarget (c : SwiftSpec.SenderConfig) (before : SwiftSpec.SenderState) : Nat :=
  SwiftSpec.fabricDelayTarget c.baseTargetNs c.hopNs c.forwardHops c.flowScaleNs before.fcwndQ16 c.minCwndQ16 c.maxCwndQ16

/-- The ACK event, from the sender before and after Swift's step. -/
def ackEvent (c : SwiftSpec.SenderConfig) (before after : SwiftSpec.SenderState) : AckEvent :=
  { numAcked := SwiftSpec.packetsForBytes (after.sndUna - before.sndUna) c.mtuBytes
    smoothedDelayNs := after.smoothedDelayNs
    delayTargetNs := delayTarget c before
    oldWindowQ16 := SwiftSpec.effectiveCwndQ16 before }

structure FeedbackResult where
  sender : Sender
  swift : SwiftSpec.FeedbackStepResult
  /-- Whether the flow has a new label. -/
  moved : Bool
  deriving DecidableEq, Repr

/-- A feedback packet at `nowNs`: Swift's step, then PLB. -/
def onFeedback (c : SwiftSpec.SenderConfig) (p : Config) (s : Sender) (stopTimeNs nowNs : Nat)
    (h : SwiftSpec.FeedbackHeader) : Except SwiftSpec.Refusal FeedbackResult :=
  (SwiftSpec.onFeedback c s.swift stopTimeNs nowNs h).map fun r =>
    let (plb, moved) :=
      if runsPlb c s.swift h then computePlb p s.plb (ackEvent c s.swift r.state) else (s.plb, false)
    { sender := { swift := r.state, plb := plb }, swift := r, moved := moved }

/-- A retransmission timeout: Swift's step. PLB does not see it (point 6). -/
def onTimeout (c : SwiftSpec.SenderConfig) (s : Sender) (stopTimeNs nowNs : Nat) : Except SwiftSpec.Refusal Sender :=
  (SwiftSpec.onTimeout c s.swift stopTimeNs nowNs).map fun swift => { s with swift := swift }

/-- A tick of the sender: Swift's step. -/
def onTick (c : SwiftSpec.SenderConfig) (s : Sender) (stopTimeNs nowNs : Nat) : Sender :=
  { s with swift := SwiftSpec.onTick c s.swift stopTimeNs nowNs }

/-! ## The label (Table 23, Table 25) -/

/-- An IPv6 flow label has 20 bits (Table 25, `flow_label`). -/
def labelCount : Nat := 2 ^ 20

/-- Tag of the labels of PLB (`"PLB_LABL"`), distinct from the tags of `SpraySpec`. -/
def tagLabel : Nat := 0x504c425f4c41424c

/-- Direction word of feedback in `flowKey`. `SpraySpec.dirForward` is `0`. -/
def dirFeedback : Nat := 1

/-- What fixes the paths of a flow, apart from its label. -/
structure Pair where
  /-- Seed of the scenario. -/
  seed : Nat
  /-- The flow's own seed, as `SpraySpec.flowKey` takes it. -/
  semanticSeed : Nat
  srcHost : Nat
  dstHost : Nat
  srcSw : Nat
  dstSw : Nat
  deriving DecidableEq, Repr

/-- The key of the data packets, for the label and for the switches. -/
def Pair.dataKey (p : Pair) : Nat := flowKey p.seed p.semanticSeed dirForward p.srcHost p.dstHost

/-- The key of the feedback for the switches: source and destination are exchanged in its header. -/
def Pair.feedbackKey (p : Pair) : Nat := flowKey p.seed p.semanticSeed dirFeedback p.dstHost p.srcHost

/-- **The label after `moves` moves** (point 9). -/
def labelOf (seed key moves : Nat) : Nat :=
  hashWords seed tagLabel [key, moves] % labelCount

/-- The label that the next packet of the flow gets. -/
def Pair.label (p : Pair) (s : State) : Nat := labelOf p.seed p.dataKey s.moves

/-- **The card has chosen the sender** at `nowNs`. The packet gets the present label, also when it is sent again (§9.1.4.1:
"the remaining bits of the flow-label can be changed"). It keeps this label on its whole way. -/
def onFrame (c : SwiftSpec.SenderConfig) (p : Pair) (s : Sender) (stopTimeNs nowNs endNs : Nat) :
    Except SwiftSpec.Refusal (Sender × SwiftSpec.Emission × Option Nat × Nat) :=
  (SwiftSpec.onFrame c s.swift stopTimeNs nowNs endNs).map fun (swift, emitted, timer) =>
    ({ s with swift := swift }, emitted, timer, p.label s.plb)

/-- **The label of a reply** is that of the data packet that it answers: the one that makes the receiver send it, whose time
`T1` it returns (§9.1.6, p. 77, and point 13 for a NACK). -/
def feedbackLabel (dataLabel : Nat) : Nat := dataLabel

/-! ## The path of a label (§6.4)

Each switch with several equal-cost links hashes the key and the label (`SpraySpec.Fabric.ecmpRank`). -/

/-- Rank of the path of a data packet with this label. -/
def Pair.dataRank (f : Fabric) (p : Pair) (label : Nat) : Option Nat :=
  f.ecmpRank p.seed p.dataKey p.srcSw p.dstSw label

/-- Links of a data packet with this label. -/
def Pair.dataLinks (f : Fabric) (p : Pair) (label : Nat) : Option (List (Node × Node)) :=
  f.ecmpRouteLinks p.seed p.dataKey p.srcHost p.dstHost p.srcSw p.dstSw label

/-- Rank of the path of feedback with this label, from the receiver to the sender. -/
def Pair.feedbackRank (f : Fabric) (p : Pair) (label : Nat) : Option Nat :=
  f.ecmpRank p.seed p.feedbackKey p.dstSw p.srcSw label

/-- Links of feedback with this label. -/
def Pair.feedbackLinks (f : Fabric) (p : Pair) (label : Nat) : Option (List (Node × Node)) :=
  f.ecmpRouteLinks p.seed p.feedbackKey p.dstHost p.srcHost p.dstSw p.srcSw label

/-! ## Which flows can have PLB -/

/-- The transport of a flow that asks for PLB. -/
inductive Transport where
  /-- RoCE queue pair with Swift, which runs over Go-back-N. -/
  | swift
  | other
  deriving DecidableEq, Repr

inductive Refusal where
  | invalidConfig
  | notSwift
  /-- The switches are no fabric of `SpraySpec`, or a host is not attached to a leaf. -/
  | unsupportedFabric
  deriving DecidableEq, Repr

/-- Admission of one flow with PLB. The validity of `f` itself is `SpraySpec.Fabric.valid`, checked once for the scenario. -/
def accept (c : Config) (transport : Transport) (f : Option Fabric) (p : Pair) : Except Refusal Unit :=
  if !c.valid then .error .invalidConfig
  else if transport ≠ .swift then .error .notSwift
  else
    match f with
    | none => .error .unsupportedFabric
    | some f => if f.isLeaf p.srcSw && f.isLeaf p.dstSw then .ok () else .error .unsupportedFabric

/-! ## Facts -/

theorem init_valid {c : Config} (hc : c.valid = true) : State.init.valid c = true := by
  simp [Config.valid] at hc
  exact Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hc.1.2⟩

/-- The state stays valid. -/
theorem computePlb_valid {c : Config} {s : State} {e : AckEvent} (hc : c.valid = true) (hs : s.valid c = true) :
    (computePlb c s e).1.valid c = true := by
  simp [Config.valid] at hc
  simp [State.valid] at hs ⊢
  unfold computePlb
  dsimp only
  repeat' split
  all_goals simp
  all_goals omega

/-- A round that ends has at least one packet, since a window is never zero. So `congested_frac` never divides by zero, and an
ACK without new packets cannot end an empty round. -/
theorem acked_pos_of_roundEnds {acked window : Nat} (hw : 1 ≤ window) (h : roundEnds acked window = true) : 1 ≤ acked := by
  simp [roundEnds] at h
  rcases Nat.eq_zero_or_pos acked with h0 | h0
  · subst h0; omega
  · exact h0

/-- A round that goes on has fewer packets than the window. -/
theorem acked_lt_window {c : Config} {s : State} {e : AckEvent}
    (h : roundEnds (s.acked + e.numAcked) e.oldWindowQ16 = false) :
    (computePlb c s e).1.acked * Q16 < e.oldWindowQ16 := by
  unfold computePlb
  simp only [h]
  simp [roundEnds] at h
  simpa using h

/-- `moves` counts the moves. -/
theorem moves_eq (c : Config) (s : State) (e : AckEvent) :
    (computePlb c s e).1.moves = s.moves + if (computePlb c s e).2 then 1 else 0 := by
  unfold computePlb
  dsimp only
  repeat' split
  all_goals simp_all

/-- The same test with one division: the delay is an integer, so the floor loses nothing. -/
theorem congestedAck_iff (c : Config) (e : AckEvent) :
    congestedAck c e = true ↔ e.delayTargetNs * c.targetMultiplierQ16 / Q16 < e.smoothedDelayNs := by
  have hQ : 0 < Q16 := by decide
  simp only [congestedAck, decide_eq_true_eq, gt_iff_lt]
  exact (Nat.div_lt_iff_lt_mul hQ).symm

theorem labelOf_lt (seed key moves : Nat) : labelOf seed key moves < labelCount :=
  Nat.mod_lt _ (by decide)

end PlbSpec
