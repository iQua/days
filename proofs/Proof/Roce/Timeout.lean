import Proof.Roce.Resume

namespace RoceProof

open PfcControl.Grid (senderConfig status senderState checked_word)

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- Input to the two extracted helpers after scalar.rs:5865–5869 rewinds
    the PSN and installs a fresh deadline. The assignments are inline. -/
def rewind (r : RoceGenerator) (deadline : U64) : RoceGenerator :=
  {r with next_psn := r.snd_una, rto_deadline_ns := deadline}

theorem rewind_view (g : FlowGeneratorState) (r : RoceGenerator) (now deadline : U64)
    (hd : U64.checked_add now r.rto_ns = some deadline) :
    senderState g (rewind r deadline) =
      withDeadline (senderConfig r)
        {senderState g r with nextPsn := (senderState g r).sndUna}
        (some (now.val + (senderConfig r).rtoNs)) := by
  have h := UScalar.tryMkOpt_eq .U64 (now.val + r.rto_ns.val)
  have hx : U64.checked_add now r.rto_ns = UScalar.tryMkOpt .U64 (now.val + r.rto_ns.val) :=
    checked_word _
  rw [← hx, hd] at h
  by_cases hl : r.snd_una.val < g.bytes_emitted.val <;>
    simp [rewind, senderState, senderConfig, withDeadline, h.1, hl] <;> rfl

private theorem rewind_domain (r : RoceGenerator) (deadline : U64) :
    armedDomain (rewind r deadline) := by
  intro _ _ _ _
  simp [rewind, maxU64]

/-- Conditional on that inline rewind, the actual restart and settlement calls
    at scalar.rs:5870–5871 agree with the timeout transition. -/
theorem timeout_tail_refines (g : FlowGeneratorState) (r : RoceGenerator) (now stop deadline : U64)
    (hd : U64.checked_add now r.rto_ns = some deadline) (h : gridFits (rewind r deadline) now)
    (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    let expected := onTimeout (senderConfig r) r.controller.current_rate_bps.val now.val
      (decide (gridTick r now ≤ stop.val)) (senderState g r)
    ∃ tick g' r' t, scalar.restart_roce_pacer g (rewind r deadline) now stop false =
      ok (.Ok tick, g', r') ∧
      scalar.settle_roce_sender g' r' g'.next_emission.status = ok t ∧
      senderState t r' = expected.state ∧ expected.emission = none ∧
      tick.map UScalar.val = expected.stopQuery.filter (· ≤ stop.val) ∧
      r'.window_parked = false ∧
      t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      t.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
  have tail := resume_refines g (rewind r deadline) now stop h (rewind_domain _ _) ho
  dsimp only at tail
  rw [rewind_view g r now deadline hd] at tail
  exact tail

end RoceProof
