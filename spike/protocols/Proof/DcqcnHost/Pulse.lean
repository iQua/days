import Proof.DcqcnHost.Dispatch
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost RustDcqcnHost.dcqcn
open LeanGuard.Days.RoceEventLog
open private DcqcnHostProof.input from Proof.DcqcnHost.Dispatch
open private DcqcnHostProof.valid_alpha from Proof.DcqcnHost.Composition

/-- Even at word boundaries an inert fixed-rate controller has no rate
    instant. Scalar's unconditional due check can therefore be omitted. -/
theorem fixed_silent (rate : U64) :
    ∃ s, DcqcnController.fixed_rate rate = ok s ∧
      ∀ frozen b, scalar.dcqcn_materialize s frozen b = ok (none, s) := by
  simp only [DcqcnController.fixed_rate, DcqcnController.pristine, alpha_one_eq, bind_ok]
  refine ⟨_, rfl, fun frozen b => (skipped_iff _ _ _).mpr (.inr ?_)⟩
  exact u64_le b

def advanceOnly (x : SenderEvent) (s : DcqcnController) (frozen : Bool) :
    Result (Option DcqcnTransitionRecord × DcqcnController) := do
  let result ← scalar.dcqcn_materialize s frozen x.bound
  match result.1 with
  | none => ok (none, result.2)
  | some p => do
    let row ← scalar.dcqcn_record x.key x.node x.flow .Advance x.bound p.2 false p.1 result.2
    ok (some row, result.2)

/-- A timer or resume can only materialize rate instants. Every nonempty
    result passes Scalar's change filter and produces a live advance row. -/
theorem passive_dispatch (w : SenderRow) (x : SenderEvent) (s : DcqcnController)
    (p : Option LeanGuard.Days.Dcqcn.State) (a : AtSender w x p) (h : tracks p s)
    (enabled : w.config.congestionControl ≠ .none) (ack : w.kind ≠ .ack)
    (nack : w.kind ≠ .nack) :
    dispatch w x s = advanceOnly x s (complete w) := by
  have quiet : echo w = false := by simp [echo, ack, nack]
  have continuing : freezes w = false := by
    simp [freezes, complete, a.passive ack nack]
  cases c : complete w with
  | true => simp [dispatch, advanceOnly, enabled, c, scalar.dcqcn_materialize]
  | false =>
    obtain ⟨cfg, state⟩ := (image_accepted_iff _).mp (tracks_invariants _ _ h).1
    have run := materialize_host s false x.bound
      (fun _ _ => ⟨cfg, DcqcnHostProof.valid_alpha state⟩)
    split at run
    · simp [dispatch, advanceOnly, enabled, c, quiet, continuing, hostCall, operation,
        DcqcnHostProof.input, hostMaterialize, run, applied_rate_change_refines, counts, zeroAdvance]
    · obtain ⟨z, t, step, _, _, changed, _, _⟩ := run
      simp [dispatch, advanceOnly, enabled, c, quiet, continuing, hostCall, operation,
        DcqcnHostProof.input, hostMaterialize, step, changed]

end DcqcnHostProof
