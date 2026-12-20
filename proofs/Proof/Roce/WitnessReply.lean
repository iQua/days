import Proof.Roce.WitnessData
import Proof.Roce.WitnessTick

/-! At these two cumulative ACKs the host retracts an installed deadline.
The earlier one overtakes a live rewind. It arms the controller without
adding a second pacing tick. The tail ACK freezes the controller. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std Result RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState senderView)

def Replied (p q : Pair) (e : Event) (x : PacketDescriptor) (h : RoceAckHeader)
    (diagnostic : Dcqcn.Counts) (old : Nat) : Prop :=
  let now := e.key.time_ns
  let d := q.r.controller
  let n := q.g.feedback.arrivals
  linked p x ∧ x.kind = .RoceAck h ∧ x.id = e.payload ∧
  controlAt p.g p.r h now = (state d, diagnostic) ∧
  intended p.g p.r h false now stop d = ⟨senderState q.g q.r, none, none⟩ ∧
  RoceSpec.replace (senderConfig p.r) (senderState p.g p.r) h.acknowledgment.val now.val false =
    ⟨some old, none⟩ ∧
  qp.note_feedback p.g e.target = ok (.Ok (), note p.g n) ∧
  ∃ before a c y j b,
    pfc.host.snapshot true (note p.g n) p.r = ok (some before) ∧
    senderView before = senderState p.g p.r ∧
    qp.feedback (note p.g n) p.r e.target e x h false stop true =
      ok (.Ok (changes p.g p.r h.acknowledgment false now none,
        record e.target e x true p.r h d y, p.r.snd_una), j, b) ∧
    delta (changes p.g p.r h.acknowledgment false now none) = ⟨some old, none⟩ ∧
    Acted (note p.g n) p.r h now a c d y ∧ counts y = diagnostic ∧
    Reacted (note p.g n) (controlled p.r c) h false now stop d j b none ∧
    j.feedback.arrivals = n ∧ responseView j b = senderState q.g q.r ∧
    Response e (some (false, h)) p.g j p.r b (clockAnswer p.g p.r h false now stop)

theorem replied {p q : Pair} {e : Event} {x : PacketDescriptor} {h : RoceAckHeader}
    {diagnostic : Dcqcn.Counts} {old : Nat} (entry : Good p)
    (input : linked p x) (ack : x.kind = .RoceAck h) (payload : x.id = e.payload)
    (room : p.g.feedback.arrivals.val < maxU64)
    (count : q.g.feedback.arrivals.val = p.g.feedback.arrivals.val + 1)
    (fits : feedbackFits p.g p.r h false e.key.time_ns)
    (fixed : q.r.controller.config = p.r.controller.config)
    (reaction : controlAt p.g p.r h e.key.time_ns = (state q.r.controller, diagnostic))
    (view : intended p.g p.r h false e.key.time_ns stop q.r.controller =
      ⟨senderState q.g q.r, none, none⟩)
    (remove : RoceSpec.replace (senderConfig p.r) (senderState p.g p.r)
      h.acknowledgment.val e.key.time_ns.val false = ⟨some old, none⟩) :
    Replied p q e x h diagnostic old := by
  have bound := (admitted_ack entry.peer (.inl ack) input).1
  have order := entry.state.order.1.trans entry.state.order.2.1
  obtain ⟨n, before, a, c, d, y, j, b, k, noted, inc, snap, initial, run, act, react,
      final, response⟩ :=
    host_feedback_refines p.g p.r x h false e stop true entry.ready entry.state.floor_ok
      entry.maximum order bound room fits
  have hn : n = q.g.feedback.arrivals := by
    rw [UScalar.eq_equiv]
    exact inc.trans count.symm
  subst hn
  have updated : (state d, counts y) = (state q.r.controller, diagnostic) :=
    act.view.trans reaction
  have hd := same_controller ((act.fixed.trans act.prior.config).trans fixed.symm)
    (congrArg Prod.fst updated)
  subst d
  have post : intended (note p.g q.g.feedback.arrivals) (controlled p.r c) h false
      e.key.time_ns stop q.r.controller = ⟨senderState q.g q.r, none, none⟩ := by
    rw [intended, same_config p.r c act.prior.config]
    exact view
  have noneDue := react.timer
  rw [post] at noneDue
  have noTick : k = none := by
    cases k
    · rfl
    · contradiction
  subst k
  exact ⟨input, ack, payload, reaction, view, remove, noted, before, a, c, y, j, b,
    snap, initial, run, (changes_refine _ _ _ _ _ _ fits.1).trans remove, act,
    congrArg Prod.snd updated, react, final, react.view.trans (congrArg SenderResult.state post),
    response⟩

set_option maxRecDepth 4096 in
theorem first_reply : Replied received acknowledged reply1 ack1 firstAck firstCounts 60000 := by
  refine replied (checkpoints _ (by simp [states])) ?_ rfl rfl (by decide) rfl ?_ ?_ ?_ ?_ ?_
  · exact ⟨_, _, rfl, rfl, rfl⟩
  · unfold feedbackFits ackFits deadlineFits freshAck gridFits canRestart
    decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem last_reply : Replied lastReceived complete reply2 ack2 lastAck finalCounts 80000 := by
  refine replied (checkpoints _ (by simp [states])) ?_ rfl rfl (by decide) rfl ?_ ?_ ?_ ?_ ?_
  · exact ⟨_, _, rfl, rfl, rfl⟩
  · unfold feedbackFits ackFits deadlineFits freshAck gridFits canRestart
    decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

end RoceProof.Witness
