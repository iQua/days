import Proof.Round.SackShort.Load

/-! # Two serial events of a TCP SACK sender

The first event admits two segments, the second starts transmitting
one of them. The next event at 1000 ns is beyond the stop at 499 ns. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SackShort

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step one false false trimming ← start
driver_step two false false trimming ← one
evaluation rest := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage two.out using [two.out, heap, timers, Lists.storage, drain_lit]

/-- Each visit records the event, the resulting state and its children. -/
noncomputable def log : List (Visit L L State) :=
  [⟨start.out, one.rest, one.after, one.event, one.children⟩, ⟨one.out, two.rest, two.after, two.event, two.children⟩]

/-- **The driver takes two steps and stops**, because the next event is at 1000 ns, after the stop. -/
theorem ran (marks : Mark) : Ran false compiled 500#u64 marks (TRIM := true) start.out start.state (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log two.out two.state :=
  .step one.time_eq (by decide) one.popped_eq one.target_eq one.shown_eq one.taken_eq rfl one.out_eq (by simp [records, one.rest, one.children, vec_lit])
    (.step two.time_eq (by decide) two.popped_eq two.target_eq two.shown_eq two.taken_eq rfl two.out_eq (by simp [records, two.rest, two.children, vec_lit])
      (.stop rest_eq (by decide)))

end DispatchProof.Accept.SackShort
