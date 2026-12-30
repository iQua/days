import Proof.Accept.Concrete
import Proof.Accept.RunOnSpec
import Proof.Accept.Reno

/-! # A run of the image Reno

The driver takes the two steps before 500 ns: the sender admits its first two segments and arms its timer, and then the
port of the host starts to send the first one. `reno_run` meets every premise of `accepted_run` and `accepted_on_spec`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The notes of the validator. -/
def written : Notes where
  possible := [((4#u64, 1#u64), 1#u64), ((3#u64, 4#u64), 1#u64), ((0#u64, 3#u64), 1#u64), ((2#u64, 0#u64), 40#u64),
    ((5#u64, 2#u64), 40#u64), ((1#u64, 5#u64), 40#u64), ((4#u64, 1#u64), 1000#u64), ((3#u64, 4#u64), 1000#u64), ((0#u64, 3#u64), 1000#u64)]
  required := [(4#u64, 1#u64), (3#u64, 4#u64), (0#u64, 3#u64), (2#u64, 0#u64), (5#u64, 2#u64), (1#u64, 5#u64), (4#u64, 1#u64),
    (3#u64, 4#u64), (0#u64, 3#u64)]

notes_are written
table_checks
image_tables

/-! ## The start and the two steps -/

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

/-- **The driver takes two steps and stops**, because the next event is at 1000 ns. -/
theorem ran (marks : Mark) : Ran false compiled 500#u64 marks start.out start.state (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log two.out two.state :=
  .step one.time_eq (by decide) one.popped_eq one.target_eq one.shown_eq one.taken_eq rfl one.out_eq (by simp [records, one.rest, one.children, vec_lit])
    (.step two.time_eq (by decide) two.popped_eq two.target_eq two.shown_eq two.taken_eq rfl two.out_eq (by simp [records, two.rest, two.children, vec_lit])
      (.stop rest_eq (by decide)))

theorem accepts : Accepted false false false false compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl)

/-- **A run that meets every premise of `accepted_run` and of `accepted_on_spec`.** It has two steps, one for each event, and both theorems
    hold for it. -/
theorem reno_run :
    let r := (launch false compiled 500#u64 start.state log).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state log)) (driver false compiled 500#u64) r.image (pinned (Dispatched (bodies r)) origin) r.shape
        start.out before start.state () two.out two.state log frames after ∧ frames.length = 2 ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger two.state) (observe after) ∧
      ∀ f ∈ frames, OnSpec.Numbered (OnSpec.OnSpec r) f := by
  obtain ⟨start', before, frames, after, init, run, sees⟩ := checks.realized accepts start.state_eq start.out_eq ran
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  exact ⟨before, frames, after, run, by simpa [log] using (congrArg List.length run.batches).symm, sees,
    accepted_on_spec accepts start' (checks.driven accepts) init run⟩

end DispatchProof.Accept.Reno
