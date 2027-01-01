import Proof.Adaptive.Locate
import Proof.Dispatch.Choices

/-! # The switch-arrival arm

The dispatcher consults the router before admission. An error from the
router returns without running the queue handler or changing the children.
Neither call sends an HPCC record. -/

namespace DispatchProof.Routing

open Aeneas Aeneas.Std Result RustTime

def arrive (H S T : Bool) (x : scalar.TransitionState) (n : image.NodeDescriptor) (a : event.Event)
    (children : alloc.vec.Vec event.Event) :
    Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event) := do
  if S then
    let (r, y) ← scalar.adaptive.TransitionState.adaptive_choice x n a.payload
    match r with
    | .Ok _ => scalar.switch.TransitionState.switch_remote_arrival H S T y n a children
    | .Err e => ok (.Err e, y, children)
  else
    scalar.switch.TransitionState.switch_remote_arrival H S T x n a children

theorem selected (H S T x n a children out) :
    scalar.TransitionState.dispatch_selected H S T x n .SwitchRemoteArrival a children out =
      (do let (r, y, cs) ← arrive H S T x n a children; ok (r, y, cs, out)) := by
  cases S with
  | false =>
    simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch,
      arrive, Bool.false_eq_true, ite_false, bind_ok]
  | true =>
    simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch,
      arrive, ite_true, bind_ok]
    symm
    let m := scalar.adaptive.TransitionState.adaptive_choice x n a.payload
    refine (bind_assoc_eq m _ _).trans (congrArg (Bind.bind m) (funext fun pair => ?_))
    obtain ⟨r, y⟩ := pair
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    first | rfl | (congr 1; funext ⟨_, _, _⟩; rfl)

theorem ordinary {x : scalar.TransitionState} (off : adaptive x.image = false) (H S T n a children) :
    arrive H S T x n a children = scalar.switch.TransitionState.switch_remote_arrival H S T x n a children := by
  have fixed : ∀ plan, x.image.spray = some plan → plan.config.mode ≠ .Adaptive :=
    fun plan has mode => Bool.noConfusion (off.symm.trans (adaptive_iff.mpr ⟨plan, has, mode⟩))
  cases S <;> simp only [arrive, Bool.false_eq_true, ite_false, ite_true,
    AdaptiveProof.without_policy (x := x) n a.payload fixed, bind_ok, uncurry_apply_pair]

end DispatchProof.Routing
