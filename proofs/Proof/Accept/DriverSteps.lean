import Proof.Accept.Concrete

/-! # Joining the calls of a driver with timer retirement -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small

namespace DispatchProof.Accept

/-- The timer loop acts on the slice of exactly the requests that the host returned. -/
theorem retire {marks : Mark} {q mid : Pending} (requests : Timers)
    (run : scalar.retire_timers search.ops q requests.deref = ok (.Ok (), mid)) :
    Retirements (containers marks) q requests.val mid := by
  simpa [alloc.vec.Vec.deref] using DispatchProof.retired (containers marks) q mid requests.deref run

open Lean in
/-- Take the event names in order. The log mentions each actual step,
    including the state and child vector used by the driver. The proof
    takes any continuation after the last event. Each invocation checks
    the guard, dispatch and queue operations for this stretch of the run. -/
macro "driver_steps " group:ident swift:term:max horizon:term:max " from " a:ident " through " bs:ident+ : command => do
  let compiled := mkIdent `compiled
  let ref (b : Ident) (part : Name) := mkIdent (b.getId ++ part)
  let mut visits : Array (TSyntax `term) := #[]
  let mut prev := a
  for b in bs do
    visits := visits.push (← `(⟨$(ref prev `out), $(ref b `rest), $(ref b `after), $(ref b `event), $(ref b `children)⟩))
    prev := b
  let mut calls ← `(continuation)
  for b in bs.reverse do
    calls ← `(Ran.advance $(ref b `time_eq) (by decide) $(ref b `popped_eq) $(ref b `target_eq)
      $(ref b `shown_eq) $(ref b `taken_eq)
      (by first | exact .nil _ | exact retire $(ref b `requests) $(ref b `cleared_eq))
      $(ref b `out_eq)
      (by simp [records, $(ref b `rest):ident, $(ref b `children):ident, vec_lit]) $calls)
  let log := ref group `log
  let ran := ref group `ran
  `(noncomputable def $log : List (Visit L L State) := [$visits,*]
    theorem $ran {marks : Mark} {last : Pending} {final : State} {tail : List (Visit L L State)}
        (continuation : Ran (TRIM := true) $swift $compiled $horizon marks
          $(ref prev `out) $(ref prev `state) $(ref prev `children) $(ref prev `requests) tail last final) :
        Ran (TRIM := true) $swift $compiled $horizon marks
          $(ref a `out) $(ref a `state) $(ref a `children) $(ref a `requests) ($log ++ tail) last final :=
      $calls)

end DispatchProof.Accept
