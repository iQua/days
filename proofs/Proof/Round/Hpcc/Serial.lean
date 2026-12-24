import Proof.Round.Hpcc.Four

/-! # The run of the serial engine with HPCC

Seven steps, up to the stop at 1499 ns. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation rest := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage seven.out using [seven.out, heap, timers, Lists.storage, drain_lit]

/-- The log of the driver: the state after each step, the event, and the events that it added. -/
noncomputable def log : List (Visit L L State) :=
  [⟨start.out, one.rest, one.after, one.event, one.children⟩,
    ⟨one.out, two.rest, two.after, two.event, two.children⟩,
    ⟨two.out, three.rest, three.after, three.event, three.children⟩,
    ⟨three.out, four.rest, four.after, four.event, four.children⟩,
    ⟨four.out, five.rest, five.after, five.event, five.children⟩,
    ⟨five.out, six.rest, six.after, six.event, six.children⟩,
    ⟨six.out, seven.rest, seven.after, seven.event, seven.children⟩]

/-- **The driver takes seven steps and stops**, because the next event is at 2032 ns, after the stop. -/
theorem ran (marks : Mark) : Ran (HPCC := true) false compiled 1500#u64 marks start.out start.state (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log seven.out seven.state :=
  .step one.time_eq (by decide) one.popped_eq one.target_eq one.shown_eq one.taken_eq rfl one.out_eq (by simp [records, one.rest, one.children, vec_lit]) (
  .step two.time_eq (by decide) two.popped_eq two.target_eq two.shown_eq two.taken_eq rfl two.out_eq (by simp [records, two.rest, two.children, vec_lit]) (
  .step three.time_eq (by decide) three.popped_eq three.target_eq three.shown_eq three.taken_eq rfl three.out_eq (by simp [records, three.rest, three.children, vec_lit]) (
  .step four.time_eq (by decide) four.popped_eq four.target_eq four.shown_eq four.taken_eq rfl four.out_eq (by simp [records, four.rest, four.children, vec_lit]) (
  .step five.time_eq (by decide) five.popped_eq five.target_eq five.shown_eq five.taken_eq rfl five.out_eq (by simp [records, five.rest, five.children, vec_lit]) (
  .step six.time_eq (by decide) six.popped_eq six.target_eq six.shown_eq six.taken_eq rfl six.out_eq (by simp [records, six.rest, six.children, vec_lit]) (
  .step seven.time_eq (by decide) seven.popped_eq seven.target_eq seven.shown_eq seven.taken_eq rfl seven.out_eq (by simp [records, seven.rest, seven.children, vec_lit]) (
  .stop rest_eq (by decide))))))))

end DispatchProof.Accept.Hpcc.Whole
