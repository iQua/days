import Proof.Round.Adaptive.First

/-! # Serial and worker dispatch after the adaptive routing decision -/

open Aeneas Aeneas.Std Result RustTime

namespace DispatchProof.Accept.Adaptive.Whole

/-- Dispatch splits at the return of the choice. Both pieces are evaluated
    on their actual inputs. This boundary also occurs in the worker. -/
theorem receiving {trim : Bool} {x w y : scalar.TransitionState} {n : image.NodeDescriptor}
    {a : event.Event} {out : alloc.vec.Vec event.Event}
    (choice : scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w))
    (enqueue : scalar.switch.TransitionState.switch_remote_arrival false true trim w n a
      (alloc.vec.Vec.new _) = ok (.Ok (), y, out)) :
    scalar.TransitionState.dispatch_selected false true trim x n .SwitchRemoteArrival a (alloc.vec.Vec.new _) none =
      ok (.Ok (), y, out, none) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok, ↓reduceIte,
    choice, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, enqueue]

theorem dispatch {x w y : scalar.TransitionState} {n : image.NodeDescriptor}
    {a : event.Event} {old out : alloc.vec.Vec event.Event}
    (choice : scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w))
    (enqueue : scalar.switch.TransitionState.switch_remote_arrival false true false w n a
      (alloc.vec.Vec.new _) = ok (.Ok (), y, out)) :
    scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into
      (HPCC := false) (SPRAY := true) (SWIFT := false) (TRIM_OR_DEPARTURE := false)
      x n .SwitchRemoteArrival a old = ok (.Ok (), y, out) := by
  have clear : alloc.vec.Vec.clear alloc.alloc.Global old = ok (alloc.vec.Vec.new _) := rfl
  simp only [scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into,
    clear, bind_ok, Bool.false_eq_true, ite_false, receiving choice enqueue, Std.uncurry_apply_pair]

end DispatchProof.Accept.Adaptive.Whole
