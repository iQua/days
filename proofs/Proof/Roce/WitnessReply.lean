import Proof.Roce.WitnessData

/-! At these two cumulative ACKs the host retracts an installed deadline.
The earlier one overtakes a live rewind. It arms the controller without
adding a second pacing tick. The tail ACK freezes the controller. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std Result RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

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
  ∃ a c j r t u b k,
    Prior p.r now a c ∧
    BeforeEcho (note p.g n) (controlled p.r c) x h false now stop j r t ∧
    retest j r t d (feed p.r h) now stop = ok (k, u, b) ∧
    Reacted (note p.g n) (controlled p.r c) h false now stop d u b k ∧
    Response e (some (false, h)) p.g u p.r b (clockAnswer p.g p.r h false now stop)

theorem replied {p q : Pair} {e : Event} {x : PacketDescriptor} {h : RoceAckHeader}
    {diagnostic : Dcqcn.Counts} {old : Nat} (entry : Good p)
    (input : linked p x) (ack : x.kind = .RoceAck h) (payload : x.id = e.payload)
    (room : p.g.feedback.arrivals.val < maxU64)
    (count : q.g.feedback.arrivals.val = p.g.feedback.arrivals.val + 1)
    (fits : feedbackFits p.g p.r h false e.key.time_ns)
    (fixed : q.r.controller.config = p.r.controller.config)
    (echo : frontier p.r h < p.r.pacer.total_bytes.val →
      p.r.controller.armed = false ∧ EchoUpdate p.r q.r.controller (feed p.r h))
    (reaction : controlAt p.g p.r h e.key.time_ns = (state q.r.controller, diagnostic))
    (view : intended p.g p.r h false e.key.time_ns stop q.r.controller =
      ⟨senderState q.g q.r, none, none⟩)
    (remove : RoceSpec.replace (senderConfig p.r) (senderState p.g p.r)
      h.acknowledgment.val e.key.time_ns.val false = ⟨some old, none⟩) :
    Replied p q e x h diagnostic old := by
  have bound := (admitted_ack entry.peer (.inl ack) input).1
  have counter := note_refines p.g e.target
  rw [ite_eq_left room] at counter
  obtain ⟨n, countStep, inc⟩ := counter
  have hn : n = q.g.feedback.arrivals := by
    rw [UScalar.eq_equiv]; exact inc.trans count.symm
  subst n
  obtain ⟨a, c, prefixRun⟩ := prior_refines p.r e.key.time_ns entry.ready
  have cfg' := same_config p.r c prefixRun.config
  have live : frontier p.r h < p.r.pacer.total_bytes.val →
      EchoUpdate (controlled p.r c) q.r.controller (feed p.r h) := by
    intro incomplete
    obtain ⟨off, update⟩ := echo incomplete
    rw [(prefixRun.off (.inr off)).1]
    exact update
  obtain ⟨j, r, t, u, b, k, first, second, result⟩ :=
    feedback_stages (note p.g q.g.feedback.arrivals) (controlled p.r c) x h false e.key.time_ns
      stop q.r.controller entry.state.floor_ok (variable_transfer cfg' entry.maximum)
      bound fits (fixed.trans prefixRun.config.symm) live
  have order := entry.state.order.1.trans entry.state.order.2.1
  exact ⟨input, ack, payload, reaction, view, remove, countStep, a, c, j, r, t, u, b, k,
    prefixRun, first, second, result, feedback_response result prefixRun.config entry.maximum
      order bound⟩

set_option maxRecDepth 4096 in
theorem first_reply : Replied received acknowledged reply1 ack1 firstAck firstCounts 60000 := by
  refine replied (checkpoints _ (by simp [states])) ?_ rfl rfl (by decide) rfl ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨_, _, rfl, rfl, rfl⟩
  · unfold feedbackFits ackFits deadlineFits freshAck gridFits canRestart
    decide +kernel
  · rfl
  · exact fun _ => ⟨rfl, rfl, rfl, by intro h; contradiction, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem last_reply : Replied lastReceived complete reply2 ack2 lastAck finalCounts 80000 := by
  refine replied (checkpoints _ (by simp [states])) ?_ rfl rfl (by decide) rfl ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨_, _, rfl, rfl, rfl⟩
  · unfold feedbackFits ackFits deadlineFits freshAck gridFits canRestart
    decide +kernel
  · rfl
  · intro h
    exact False.elim ((by decide : ¬ frontier lastReceived.r lastAck <
      lastReceived.r.pacer.total_bytes.val) h)
  · decide +kernel
  · decide +kernel
  · decide +kernel

end RoceProof.Witness
