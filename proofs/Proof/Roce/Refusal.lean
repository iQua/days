import Proof.Roce.HostFeedback

/-! A deadline or an actually queried grid point can exceed the
machine range. Such a response cannot install any children. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderState)

theorem acknowledge_error (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64)
    (coherent : r.pacer_armed = true → r.window_parked = false)
    (period : 0 < r.pacer.pacing_interval_ns.val) (flow : p.flow = g.flow)
    (bound : h.acknowledgment.val ≤ g.bytes_emitted.val)
    (bad : ¬feedbackFits g r h nack now) :
    ∃ a, qp.acknowledge g r p h.acknowledgment nack now stop =
      ok (.Err (.GeneratorTimeOverflow g.flow), g, a) := by
  by_cases valid : ackFits g r h.acknowledgment nack now
  · have err := not_and.mp bad valid
    obtain ⟨live, err⟩ := not_imp.mp err
    obtain ⟨clear, err⟩ := not_imp.mp err
    obtain ⟨start, late⟩ := not_imp.mp err
    have over := not_and.mp late (fun _ => period)
    let a := updated g r h.acknowledgment nack now
    have restart := pacer_grid_overflow g a now stop true start (.inr clear)
      (fun _ => period) (Nat.lt_of_not_ge over)
    have fail : reaction g r h.acknowledgment nack now stop =
        ok (.Err (.GeneratorTimeOverflow g.flow), g, {a with window_parked := false}) := by
      rw [reaction, ite_eq_left ((fresh_at g r h nack).mpr live)]
      exact restart
    exact ⟨_, acknowledge_refines g r p _ nack now stop coherent bound valid fail⟩
  · obtain ⟨live, late⟩ := not_imp.mp valid
    rw [acknowledge_cases, ite_eq_right (Nat.not_lt.mpr bound),
      ite_eq_left ((fresh_at g r h nack).mpr live),
      renew_overflow g r p h.acknowledgment nack now stop live late, flow]
    exact ⟨_, rfl⟩

theorem feedback_error (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (h : RoceAckHeader) (nack : Bool) (parent : Event) (stop : U64) (full : Bool)
    (ready : Ready r) (floor : floorOk g r)
    (period : 0 < r.pacer.pacing_interval_ns.val) (flow : p.flow = g.flow)
    (bound : h.acknowledgment.val ≤ g.bytes_emitted.val)
    (bad : ¬feedbackFits g r h nack parent.key.time_ns) :
    ∃ a, qp.feedback g r parent.target parent p h nack stop full =
      ok (.Err (.GeneratorTimeOverflow g.flow), g, a) := by
  obtain ⟨x, c, prior⟩ := prior_refines r parent.key.time_ns ready
  obtain ⟨a, run⟩ := acknowledge_error g (controlled r c) p h nack parent.key.time_ns stop
    floor.coherent period flow bound bad
  have call := prior.run
  unfold PrefixCall PfcControl.HostRole.frozen at call
  unfold controlled at run
  refine ⟨a, ?_⟩
  rcases call with ⟨mat, _⟩ | mat <;>
    simp only [qp.feedback, ge_iff_le, UScalar.le_equiv, mat, uncurry, bind_ok,
      DcqcnProof.default_eq, run, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok, core.convert.FromSame.from]

end RoceProof
