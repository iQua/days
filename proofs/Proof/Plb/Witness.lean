import Proof.Plb.Feedback
import Proof.Plb.Path
import Proof.Spray.Premises
import Proof.Swift.Witness

/-!
# A live PLB move in a Swift flow

The two cuts bracket the ACK and its same-time frame. The old and fresh
packets both appear in the later checkpoint. The receiver answers the old
one after the move. Queue visits give the two paths independently of the
label computation.
-/

namespace PlbProof.Witness

open Aeneas.Std Result RustTime
open SwiftProof.Witness (SenderRow AckStepRow toRustSender toRustAckHeader u32 u64
  toSenderConfig toSenderState toFeedbackHeader checkAckStep)
open SprayProof (FabricCapture FabricWired fabricOf)

/-- The fields of the source outside the Swift state in the shared ACK capture. -/
structure Source where
  flow : Nat
  rng : Nat
  token : Nat
  payload : Nat
  arrivals : Nat
  outstanding : Nat
  unacknowledged : Nat
  deriving DecidableEq, Repr

structure Packet where
  sentNs : Nat
  replyNs : Nat
  label : Nat
  checkpoint : Nat
  echo : Nat
  dataPath : List Nat
  replyPath : List Nat
  deriving DecidableEq, Repr

structure Capture where
  fabric : FabricCapture
  pair : PlbSpec.Pair
  srcSlot : Nat
  dstSlot : Nat
  dataKey : Nat
  feedbackKey : Nat
  config : PlbSpec.Config
  before : PlbSpec.State
  after : PlbSpec.State
  sourceBefore : Source
  sourceAfter : Source
  feedback : AckStepRow
  old : Packet
  fresh : Packet
  deriving DecidableEq, Repr

def Source.sender (s : Source) (r : SenderRow) : image.SwiftGenerator :=
  { toRustSender r with pacing_timer_payload := u64 s.token }

def Source.generator (s : Source) (r : SenderRow) : image.FlowGeneratorState :=
  let status : image.GeneratorStatus := match r.next_status with
    | 0 => .Scheduled
    | 1 => .Blocked
    | 2 => .Finished
    | _ => .Stopped
  { flow := u64 s.flow, packets_emitted := u64 r.packets_emitted, bytes_emitted := u64 r.bytes_emitted
    next_emission := { status, departure_time_ns := u64 r.next_departure_ns, payload := u64 s.payload }
    rng_state := u64 s.rng
    feedback := { arrivals := u64 s.arrivals, outstanding_bytes := u64 s.outstanding,
                  unacknowledged_bytes := u64 s.unacknowledged }
    kind := .Swift (s.sender r) }

def Capture.rustPair (c : Capture) : plb.PlbPair :=
  { seed := u64 c.pair.seed, data_key := u64 c.dataKey, feedback_key := u64 c.feedbackKey
    src_slot := u32 c.srcSlot, dst_slot := u32 c.dstSlot }

def Capture.rustConfig (c : Capture) : plb.PlbConfig :=
  { target_multiplier_q16 := u32 c.config.targetMultiplierQ16
    congestion_threshold_q16 := u32 c.config.congestionThresholdQ16
    attempt_threshold := u32 c.config.attemptThreshold }

def Capture.rustBefore (c : Capture) : plb.PlbState :=
  { acked := u32 c.before.acked, congested := u32 c.before.congested
    congested_rounds := u32 c.before.congestedRounds, moves := u64 c.before.moves }

def Capture.topology (c : Capture) : SpraySpec.Fabric :=
  let f := c.fabric.rust
  fabricOf f.kind f.param_a.val f.param_b.val

/-- Check the combined feedback and emission using the two PLB specification steps. -/
def Capture.move (c : Capture) : Bool :=
  let a := c.feedback
  let cfg := toSenderConfig a.before
  let before := toSenderState a.before
  let header := toFeedbackHeader a.kind a.header
  match PlbSpec.onFeedback cfg c.config { swift := before, plb := c.before } a.stop_ns a.now_ns header with
  | .error _ => false
  | .ok r =>
    r.moved && decide (r.sender.plb = c.after) &&
      decide (PlbSpec.ackEvent cfg before r.sender.swift =
        PlbSpec.ackEvent cfg before (toSenderState a.after)) &&
      match PlbSpec.onFrame cfg c.pair r.sender a.stop_ns a.now_ns a.end_ns with
      | .error _ => false
      | .ok (next, _, _, label) =>
        decide (next = { swift := toSenderState a.after, plb := c.after }) && decide (label = c.fresh.label)

structure Traced (c : Capture) (s : PlbSpec.State) (p : Packet) : Prop where
  label : p.label = c.pair.label s
  live : p.checkpoint = p.label
  echo : p.echo = PlbSpec.feedbackLabel p.label
  data : c.topology.ecmpSwitchPath c.pair.seed c.dataKey c.pair.srcSw c.pair.dstSw p.label = some p.dataPath
  reply : c.topology.ecmpSwitchPath c.pair.seed c.feedbackKey c.pair.dstSw c.pair.srcSw p.echo = some p.replyPath

/-- The extracted table builder supplies a matching table. On that table the
extracted event and counter functions realize this same move. -/
def RustMove (c : Capture) : Prop :=
  let a := c.feedback
  let q := c.sourceBefore.sender a.before
  let q' := c.sourceAfter.sender a.after
  ∃ table e next,
    RustSwift.swift.build_scale_table q.min_cwnd_q16 (u64 (q.max_cwnd_packets.val * SwiftSpec.Q16))
      q.flow_scale_ns = ok table ∧
    SwiftProof.ScaleTableMatches q table ∧
    swift.plb_event q q' table .Ack (toRustAckHeader a.header) = ok (some e) ∧
    eventOf e = PlbSpec.ackEvent (toSenderConfig a.before) (toSenderState a.before) (toSenderState a.after) ∧
    plb.compute_plb c.rustConfig c.rustBefore e = ok (next, true) ∧ stateOf next = c.after

structure Realized (c : Capture) : Prop where
  wired : FabricWired c.fabric.rust c.fabric.ends
  keys : PairMatch c.fabric.rust id c.rustPair c.pair
  valid : c.config.valid = true
  admitted : PlbSpec.accept c.config .swift (some c.topology) c.pair = .ok ()
  stands : SwiftProof.Stands (c.sourceBefore.generator c.feedback.before) (c.sourceBefore.sender c.feedback.before)
  ack : c.feedback.kind = 0 ∧ c.feedback.frame_count = 1 ∧ checkAckStep c.feedback = true
  moved : c.move = true
  extracted : RustMove c
  overlap : c.old.sentNs < c.feedback.now_ns ∧ c.feedback.now_ns = c.fresh.sentNs ∧
    c.fresh.sentNs < c.old.replyNs ∧ c.old.replyNs < c.fresh.replyNs
  changed : c.old.label ≠ c.fresh.label ∧ c.old.dataPath = c.fresh.dataPath ∧ c.old.replyPath ≠ c.fresh.replyPath
  old : Traced c c.before c.old
  fresh : Traced c c.after c.fresh

private def sender : SenderRow :=
  { ai_q16 := 65536, base_target_ns := 1000, beta_q16 := 52429, bytes_emitted := 5000, ema_q16 := 65536,
    fabric_marker_ns := 12384, fcwnd_q16 := 131072, flow_scale_ns := 0, forward_hops := 6, has_sample := true,
    has_sent := true, hop_ns := 0, in_retransmit := false, inter_packet_gap_ns := 0, last_send_ns := 14384,
    max_cut_q16 := 32768, max_cwnd_packets := 1000, min_cwnd_q16 := 65536, min_rto_ns := 200000,
    mtu_bytes := 1000, ncwnd_direction := 0, ncwnd_q16 := 327680, next_departure_ns := 0, next_psn := 5000,
    next_status := 1, nic_marker_ns := 12384, pacer_armed := false, packets_emitted := 5, retransmit_count := 0,
    rto_deadline_ns := 214384, rto_ns := 200000, rx_target := 16, smoothed_delay_ns := 12384,
    smoothed_rtt_ns := 12384, snd_una := 3000, total_bytes := 32000 }

/-- The exact Scalar capture from the first move of the shipped example. -/
def captured : Capture where
  fabric := {
    rail := false
    paramA := 8
    paramB := 2
    hostSwitch := [0, 1, 2, 3, 4, 5, 6, 7]
    hostUplink := [0, 1, 2, 3, 4, 5, 6, 7]
    hostDownlink := [8, 11, 14, 17, 20, 23, 26, 29]
    linkA := [9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31]
    linkB := [32, 33, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61]
    linkC := [34, 35, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 58, 59, 62, 63]
    linkD := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]
    endpoints := [[0, 0, 1, 0], [0, 1, 1, 1], [0, 2, 1, 2], [0, 3, 1, 3], [0, 4, 1, 4], [0, 5, 1, 5],
      [0, 6, 1, 6], [0, 7, 1, 7], [1, 0, 0, 0], [1, 0, 1, 8], [1, 0, 1, 9], [1, 1, 0, 1],
      [1, 1, 1, 8], [1, 1, 1, 9], [1, 2, 0, 2], [1, 2, 1, 10], [1, 2, 1, 11], [1, 3, 0, 3],
      [1, 3, 1, 10], [1, 3, 1, 11], [1, 4, 0, 4], [1, 4, 1, 12], [1, 4, 1, 13], [1, 5, 0, 5],
      [1, 5, 1, 12], [1, 5, 1, 13], [1, 6, 0, 6], [1, 6, 1, 14], [1, 6, 1, 15], [1, 7, 0, 7],
      [1, 7, 1, 14], [1, 7, 1, 15], [1, 8, 1, 0], [1, 8, 1, 1], [1, 8, 1, 16], [1, 8, 1, 17],
      [1, 9, 1, 0], [1, 9, 1, 1], [1, 9, 1, 18], [1, 9, 1, 19], [1, 10, 1, 2], [1, 10, 1, 3],
      [1, 10, 1, 16], [1, 10, 1, 17], [1, 11, 1, 2], [1, 11, 1, 3], [1, 11, 1, 18], [1, 11, 1, 19],
      [1, 12, 1, 4], [1, 12, 1, 5], [1, 12, 1, 16], [1, 12, 1, 17], [1, 13, 1, 4], [1, 13, 1, 5],
      [1, 13, 1, 18], [1, 13, 1, 19], [1, 14, 1, 6], [1, 14, 1, 7], [1, 14, 1, 16], [1, 14, 1, 17],
      [1, 15, 1, 6], [1, 15, 1, 7], [1, 15, 1, 18], [1, 15, 1, 19], [1, 16, 1, 8], [1, 16, 1, 10],
      [1, 16, 1, 12], [1, 16, 1, 14], [1, 17, 1, 8], [1, 17, 1, 10], [1, 17, 1, 12], [1, 17, 1, 14],
      [1, 18, 1, 9], [1, 18, 1, 11], [1, 18, 1, 13], [1, 18, 1, 15], [1, 19, 1, 9], [1, 19, 1, 11],
      [1, 19, 1, 13], [1, 19, 1, 15]]
  }
  pair := { seed := 42, semanticSeed := 16528080693362219860, srcHost := 0, dstHost := 5, srcSw := 0, dstSw := 5 }
  srcSlot := 0
  dstSlot := 5
  dataKey := 17906974844200736758
  feedbackKey := 7811533959425713183
  config := { targetMultiplierQ16 := 66191, congestionThresholdQ16 := 32768, attemptThreshold := 2 }
  before := { acked := 1, congested := 1, congestedRounds := 1, moves := 0 }
  after := { acked := 0, congested := 0, congestedRounds := 0, moves := 1 }
  sourceBefore := {
    flow := 0, rng := 16528080693362219860, token := 0, payload := 0
    arrivals := 3, outstanding := 2000, unacknowledged := 2000 }
  sourceAfter := {
    flow := 0, rng := 16528080693362219860, token := 0, payload := 0
    arrivals := 4, outstanding := 2000, unacknowledged := 2000 }
  feedback := {
    now_ns := 15384, end_ns := 16384, stop_ns := 1000000, kind := 0, frame_count := 1
    rec_fcwnd_after_q16 := 131072, rec_ncwnd_after_q16 := 327680
    rec_smoothed_rtt_ns := 12384, rec_smoothed_delay_ns := 12384, rec_inter_packet_gap_ns := 0
    header := { acknowledgment := 4000, t1_ns := 3000, meta_word := 2305843009213693952 }
    before := sender
    after := { sender with
      bytes_emitted := 6000, last_send_ns := 15384, next_psn := 6000, packets_emitted := 6,
      rto_deadline_ns := 215384, snd_una := 4000 }
  }
  old := {
    sentNs := 14384, replyNs := 26768, label := 50276, checkpoint := 50276, echo := 50276
    dataPath := [0, 8, 17, 12, 5], replyPath := [5, 12, 16, 8, 0] }
  fresh := {
    sentNs := 15384, replyNs := 27768, label := 824046, checkpoint := 824046, echo := 824046
    dataPath := [0, 8, 17, 12, 5], replyPath := [5, 12, 17, 8, 0] }

private theorem stands : SwiftProof.Stands (captured.sourceBefore.generator captured.feedback.before)
    (captured.sourceBefore.sender captured.feedback.before) := by
  exact {
    kind := rfl
    bounds := by constructor <;> decide
    sent := by decide
    kept := { status := rfl, fits := show LeanGuard.Days.Turn.Need.rest ≠ .send by decide }
    outstanding := by decide
    unacknowledged := rfl }

private theorem ack : checkAckStep captured.feedback = true := by decide +kernel
private theorem moved : captured.move = true := by decide +kernel

private theorem extracted : RustMove captured := by
  let a := captured.feedback
  let g := captured.sourceBefore.generator a.before
  let g' := captured.sourceAfter.generator a.after
  let q := captured.sourceBefore.sender a.before
  let q' := captured.sourceAfter.sender a.after
  let header := toRustAckHeader a.header
  obtain ⟨table, built, right⟩ := SwiftProof.build_scale_table_refines q.min_cwnd_q16
    (u64 (q.max_cwnd_packets.val * SwiftSpec.Q16)) q.flow_scale_ns (by decide) (by decide)
  have width : (u64 (q.max_cwnd_packets.val * SwiftSpec.Q16)).val =
      q.max_cwnd_packets.val * SwiftSpec.Q16 := by decide +kernel
  rw [width] at right
  have matchesTable : SwiftProof.ScaleTableMatches q table := right
  obtain ⟨event, computed, view⟩ :=
    SwiftProof.plb_event_refines g g' q q' table .Ack header stands.bounds matchesTable (by decide)
  have active : PlbSpec.runsPlb (SwiftProof.senderConfigOf q) (SwiftProof.senderOf g q)
      (SwiftProof.feedbackHeaderOf .Ack header) = true := by decide +kernel
  rw [ite_eq_left active] at view
  cases event with
  | none => cases view
  | some e =>
    have sample : eventOf e = PlbSpec.ackEvent (toSenderConfig a.before) (toSenderState a.before)
        (toSenderState a.after) := Option.some.inj view
    have window : e.old_window_q16.val ≤ 2 ^ 48 := by
      change (eventOf e).oldWindowQ16 ≤ _
      rw [sample]
      decide +kernel
    obtain ⟨⟨next, reroute⟩, updated, spec⟩ :=
      compute_plb_refines captured.rustConfig captured.rustBefore e (by decide) window (by decide)
    rw [sample] at spec
    have expected : PlbSpec.computePlb (configOf captured.rustConfig) (stateOf captured.rustBefore)
        (PlbSpec.ackEvent (toSenderConfig a.before) (toSenderState a.before) (toSenderState a.after)) =
        (captured.after, true) := by decide +kernel
    obtain ⟨value, rfl⟩ := Prod.mk.inj (spec.trans expected)
    exact ⟨table, e, next, built, matchesTable, computed, sample, updated, value⟩

theorem applies : Realized captured where
  wired := (FabricCapture.wired (c := captured.fabric) (by decide +kernel)).1
  keys := {
    seed := rfl, data_key := by decide +kernel
    feedback_key := by decide +kernel
    src_host := rfl, dst_host := rfl
    src_slot := by decide +kernel
    dst_slot := by decide +kernel
    src_sw := rfl, dst_sw := rfl }
  valid := by decide +kernel
  admitted := by rfl
  stands := stands
  ack := ⟨rfl, rfl, ack⟩
  moved := moved
  extracted := extracted
  overlap := by decide +kernel
  changed := by decide +kernel
  old := by constructor <;> decide +kernel
  fresh := by constructor <;> decide +kernel

theorem witnessed {c : Capture} (h : c = captured) : Realized c := h.symm ▸ applies

end PlbProof.Witness
