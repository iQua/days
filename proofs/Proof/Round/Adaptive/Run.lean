import Proof.Round.Adaptive.Ten

/-! # Two choices by the same leaf in one serial run

The host sends two packets to leaf 2. The leaf considers the second arrival
at 200 ns, while the first packet is still in service. The two transmissions
go to different spines. The next event at 250 ns is past the stop. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation rest := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage ten.out using [ten.out, heap, timers, Lists.storage, drain_lit]

/-- The log of the driver: the state after each step, the event, and the events that it added. -/
noncomputable def log : List (Visit L L State) :=
  [⟨start.out, one.rest, one.after, one.event, one.children⟩,
   ⟨one.out, two.rest, two.after, two.event, two.children⟩,
   ⟨two.out, three.rest, three.after, three.event, three.children⟩,
   ⟨three.out, four.rest, four.after, four.event, four.children⟩,
   ⟨four.out, five.rest, five.after, five.event, five.children⟩,
   ⟨five.out, six.rest, six.after, six.event, six.children⟩,
   ⟨six.out, seven.rest, seven.after, seven.event, seven.children⟩,
   ⟨seven.out, eight.rest, eight.after, eight.event, eight.children⟩,
   ⟨eight.out, nine.rest, nine.after, nine.event, nine.children⟩,
   ⟨nine.out, ten.rest, ten.after, ten.event, ten.children⟩]

/-- All ten dispatches and the first time outside the run. -/
theorem ran (marks : Mark) :
    Ran false compiled 201#u64 marks (SPRAY := true) (TRIM := false)
      start.out start.state (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log ten.out ten.state := by
  unfold log
  refine .step one.time_eq (by decide) one.popped_eq one.target_eq one.shown_eq one.taken_eq rfl one.out_eq (by simp [records, one.rest, one.children, vec_lit]) ?_
  refine .step two.time_eq (by decide) two.popped_eq two.target_eq two.shown_eq two.taken_eq rfl two.out_eq (by simp [records, two.rest, two.children, vec_lit]) ?_
  refine .step three.time_eq (by decide) three.popped_eq three.target_eq three.shown_eq three.taken_eq rfl three.out_eq (by simp [records, three.rest, three.children, vec_lit]) ?_
  refine .step four.time_eq (by decide) four.popped_eq four.target_eq four.shown_eq four.taken_eq rfl four.out_eq (by simp [records, four.rest, four.children, vec_lit]) ?_
  refine .step five.time_eq (by decide) five.popped_eq five.target_eq five.shown_eq five.taken_eq rfl five.out_eq (by simp [records, five.rest, five.children, vec_lit]) ?_
  refine .step six.time_eq (by decide) six.popped_eq six.target_eq six.shown_eq six.taken_eq rfl six.out_eq (by simp [records, six.rest, six.children, vec_lit]) ?_
  refine .step seven.time_eq (by decide) seven.popped_eq seven.target_eq seven.shown_eq seven.taken_eq rfl seven.out_eq (by simp [records, seven.rest, seven.children, vec_lit]) ?_
  refine .step eight.time_eq (by decide) eight.popped_eq eight.target_eq eight.shown_eq eight.taken_eq rfl eight.out_eq (by simp [records, eight.rest, eight.children, vec_lit]) ?_
  refine .step nine.time_eq (by decide) nine.popped_eq nine.target_eq nine.shown_eq nine.taken_eq rfl nine.out_eq (by simp [records, nine.rest, nine.children, vec_lit]) ?_
  refine .step ten.time_eq (by decide) ten.popped_eq ten.target_eq ten.shown_eq ten.taken_eq rfl ten.out_eq (by simp [records, ten.rest, ten.children, vec_lit]) ?_
  exact .stop (t := some 250#u64) rest_eq (by decide)

/-- Both ranks are present on the same leaf before the first completion. -/
theorem chosen :
    drawnFor eight.state 0#u64 = some 1#u32 ∧ drawnFor eight.state 6#u64 = some 0#u32 := by
  simp only [eight.state, drawnFor, Option.bind_some, choiceAt, StoreProof.storeMap]
  rw [vec_lit _ rfl]
  exact ⟨rfl, rfl⟩

/-- The switch remembers port 2 after exactly two comparisons. -/
theorem remembered :
    ∃ s, ten.state.spray = some s ∧ s.switches.val[0]? = some ⟨some 2#u32, 2#u64⟩ := by
  refine ⟨_, rfl, ?_⟩
  rw [vec_lit _ rfl]
  rfl

end DispatchProof.Accept.Adaptive.Whole
