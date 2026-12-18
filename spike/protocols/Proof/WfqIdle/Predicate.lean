import Proof.WfqIdle.Funs
import Proof.Wfq.Result

namespace WfqIdleProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model
open WfqProof

abbrev idleTest :=
  RustWfqIdle.scalar.wfq_enqueue.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool

abbrev testAll :=
  RustWfq.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all idleTest

def idleFlag (s : WfqSchedulerState) := (clockState s).activePackets.all (· = 0)

def arrival (s : WfqSchedulerState) (time rate : U64) : Rat :=
  if idleFlag s then 0 else advanceTime s time rate

theorem idle_predicate (x : U64) :
    idleTest.call_mut () x = ok (decide (x.val = 0), ()) ∧
    idleTest.FnOnceInst.call_once () x = ok (decide (x.val = 0)) := by
  simp [
    RustWfqIdle.scalar.wfq_enqueue.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U64Bool.call_once,
    RustWfqIdle.scalar.wfq_enqueue.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64Bool.call_mut,
    UScalar.eq_equiv]

/-- The two unmodified closures from scalar.rs:8701 and 8774 agree
    as both mutable and once-callable predicates. -/
theorem identical_predicates : idleTest = zeroTest := by
  rfl

theorem enqueue_all (s : WfqSchedulerState) :
    ∃ rest, testAll ⟨s.active_packets.deref, 0⟩ () = ok (idleFlag s, rest) := by
  unfold testAll
  rw [identical_predicates]
  exact all_zero s.active_packets

theorem enqueue_idle_iff (s : WfqSchedulerState) :
    idleFlag s = true ↔ ∀ n ∈ s.active_packets.val, n.val = 0 := by
  simp [idleFlag, clockState]

/-- The actual extracted helper returns in each clock branch.
    The wfq_enqueue caller itself is outside the extraction. -/
theorem clock_components (s : WfqSchedulerState) (time rate node : U64)
    (monotone : s.last_updated_ns.val ≤ time.val)
    (progress : idleFlag s = false → Progress s time rate) :
    ∃ rest, testAll ⟨s.active_packets.deref, 0⟩ () = ok (idleFlag s, rest) ∧
      if idleFlag s then zero_rational = ok (arrival s time rate)
      else wfq_advance_virtual_time s time rate node =
        ok (.Ok (), {s with virtual_time := arrival s time rate}) := by
  obtain ⟨rest, run⟩ := enqueue_all s
  refine ⟨rest, run, ?_⟩
  cases h : idleFlag s with
  | true => simp [arrival, h, zero_value]
  | false => simpa [arrival, h] using advance_refines s time rate node monotone (progress h)

end WfqIdleProof
