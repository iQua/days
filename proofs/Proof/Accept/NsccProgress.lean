import Proof.Accept.NsccServe

/-! # Checking the events of the NSCC example in order -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The second original packet uses bit one of the ring. -/
theorem second_bit : (1#u64 <<< UScalar.cast .U32 (1#u64 &&& 63#u64) : Result U64) = ok 2#u64 := rfl

attribute [scoped simp] first_mtu second_mtu first_bit second_bit EventProof.key DaysExecutor.EventKey.mk.injEq
attribute [scoped simp] Aeneas.Std.Array.to_slice_mut Aeneas.Std.Array.to_slice Aeneas.Std.Array.empty Aeneas.Std.Array.from_slice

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
macro "nscc_steps " group:ident " from " a:ident " through " bs:ident+ : command => do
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
        (continuation : Ran (TRIM := true) false compiled 10001#u64 marks
          $(ref prev `out) $(ref prev `state) $(ref prev `children) $(ref prev `requests) tail last final) :
        Ran (TRIM := true) false compiled 10001#u64 marks
          $(ref a `out) $(ref a `state) $(ref a `children) $(ref a `requests) ($log ++ tail) last final :=
      $calls)

nscc_steps sending from start through one two three four

end DispatchProof.Accept.Nscc
