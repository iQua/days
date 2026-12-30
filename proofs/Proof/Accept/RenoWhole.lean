import Proof.Accept.RenoShort

/-! # A run to the stop of the image, and its rounds

The image is `Reno` with its stop at 499 ns in place of 100000 ns ([RenoShort.lean](Images/RenoShort.lean)). So the two steps of
[RenoRun.lean](RenoRun.lean) are the whole run, and the horizon of the caller (500 ns) is after the stop. `reno_rounds` meets every premise of `accepted_rounds_exist`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation start.state := started compiled using [started]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)
driver_step one false false ← start
driver_step two false false ← one
evaluation rest := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage two.out using [two.out, heap, timers, Lists.storage, drain_lit]

/-- The log of the driver: the state after each step, the event, and the events that it added. -/
noncomputable def log : List (Visit L L State) :=
  [⟨start.out, one.rest, one.after, one.event, one.children⟩, ⟨one.out, two.rest, two.after, two.event, two.children⟩]

/-- **The driver takes two steps and stops**, because the next event is at 1000 ns, after the stop. -/
theorem ran (marks : Mark) : Ran false compiled 500#u64 marks start.out start.state (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log two.out two.state :=
  .step one.time_eq (by decide) one.popped_eq one.target_eq one.shown_eq one.taken_eq rfl one.out_eq (by simp [records, one.rest, one.children, vec_lit])
    (.step two.time_eq (by decide) two.popped_eq two.target_eq two.shown_eq two.taken_eq rfl two.out_eq (by simp [records, two.rest, two.children, vec_lit])
      (.stop rest_eq (by decide)))

/-- **A run that meets every premise of `accepted_rounds_exist`**: it goes to the stop of its image. So it has rounds from its first state
    to the stop, and they end in its result. -/
theorem reno_rounds :
    let r := (launch false compiled 500#u64 start.state log).setting
    let step := graph (pinned (Dispatched (bodies r)) origin)
    ∃ before frames after,
      Execution (containers (marking compiled start.state log)) (driver false compiled 500#u64) r.image (pinned (Dispatched (bodies r)) origin) r.shape
        start.out before start.state () two.out two.state log frames after ∧ frames.length = 2 ∧
      (∃ drained finish, HorizonRound r.image step (barrier before) drained finish ∧ drained ≠ []) ∧
      ∃ finish, HorizonRounds r.image step (barrier before) finish ∧ StoppedThroughInclusiveStop r.image finish ∧
        SameMachineResult r.image after finish.machine := by
  obtain ⟨start', lawful, before, frames, after, _, run, _⟩ := checks.launched accepts start.state_eq start.out_eq ran
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  obtain ⟨each, all⟩ := accepted_rounds_exist accepts start' (checks.driven accepts) (fun cut is => by cases is; decide) lawful run
  obtain ⟨drained, finish, round, some⟩ := each [] frames before rfl (.refl _)
  have two : frames.length = 2 := by simpa [log] using (congrArg List.length run.batches).symm
  refine ⟨before, frames, after, run, two, ⟨drained, finish, round, some ?_⟩, all⟩
  have serial := run.serial.1.1
  match frames, two with
  | f :: _, _ =>
    cases serial with
    | step first _ => exact ⟨f.parent, first.1.1, first.1.2.1.1⟩

end DispatchProof.Accept.Reno.Whole
