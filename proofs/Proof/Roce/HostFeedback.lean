import Proof.Roce.Execute

/-! Source feedback from arrival counting to the M10 response interface.
The tick, diagnostic, cancellation and stage signals all come from this
one transition. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

open PfcControl.Grid (senderView)

theorem host_feedback_refines (steps : ControllerSteps) (g : FlowGeneratorState)
    (r : RoceGenerator) (p : PacketDescriptor) (h : RoceAckHeader) (nack : Bool)
    (parent : Event) (stop : U64) (full : Bool)
    (ready : Ready r) (floor : floorOk g r) (maximum : variableOk r)
    (order : r.snd_una.val ≤ g.bytes_emitted.val)
    (bound : h.acknowledgment.val ≤ g.bytes_emitted.val)
    (room : g.feedback.arrivals.val < LeanGuard.Days.Roce.maxU64)
    (fits : feedbackFits g r h nack parent.key.time_ns) :
    ∃ n before x c d y j a t,
      qp.note_feedback g parent.target = ok (.Ok (), note g n) ∧
      n.val = g.feedback.arrivals.val + 1 ∧
      pfc.host.snapshot full (note g n) r = ok (if full then some before else none) ∧
      senderView before = senderState g r ∧
      qp.feedback (note g n) r parent.target parent p h nack stop full =
        ok (.Ok (changes g r h.acknowledgment nack parent.key.time_ns t,
          record parent.target parent p full r h d y, r.snd_una), j, a) ∧
      Acted (note g n) r h parent.key.time_ns x c d y ∧
      Reacted (note g n) (controlled r c) h nack parent.key.time_ns stop d j a t ∧
      j.feedback.arrivals = n ∧
      Response parent (some (nack, h)) g j r a (clockAnswer g r h nack parent.key.time_ns stop) := by
  have hc := note_refines g parent.target
  rw [ite_eq_left room] at hc
  obtain ⟨n, count, vn⟩ := hc
  obtain ⟨before, snapshot, view⟩ := PfcControl.HostRole.snapshot_refines full (note g n) r
  obtain ⟨x, c, d, y, act⟩ :=
    action_refines steps (note g n) r h parent.key.time_ns ready
  have vm : variableOk (controlled r c) :=
    variable_transfer (same_config r c act.prior.config) maximum
  obtain ⟨mid, s, tick, j, a, t, first, second, react⟩ := feedback_stages (note g n)
    (controlled r c) p h nack parent.key.time_ns stop d floor vm bound fits act.fixed act.update
  have call := execute_feedback parent.target full first second react.control act
  exact ⟨n, before, x, c, d, y, j, a, t, count, vn, snapshot, view, call, act, react,
    by rw [react.frame]; rfl, feedback_response react act.prior.config maximum order bound⟩

/-- The completion signal is a crossing. This works even on an imported
reply at the final byte, independently of the packet's ACK/NACK bit. -/
theorem stage_crossing {g j : FlowGeneratorState} {r a : RoceGenerator} {h : RoceAckHeader}
    {nack : Bool} {now stop : U64} {d : DcqcnController} {t : Option U64}
    (step : Reacted g r h nack now stop d j a t)
    (upper : h.acknowledgment.val ≤ r.pacer.total_bytes.val) :
    (r.snd_una < a.pacer.total_bytes ∧ a.snd_una ≥ a.pacer.total_bytes) ↔
      r.snd_una.val < r.pacer.total_bytes.val ∧ h.acknowledgment.val = r.pacer.total_bytes.val := by
  simp only [total_same step.config, UScalar.lt_equiv, ge_iff_le, UScalar.le_equiv, step.una, frontier]
  omega

end RoceProof
