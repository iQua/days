import Proof.Accept.Nscc
import Proof.Accept.NsccRoutes
import Proof.Accept.NsccServe
import Proof.Accept.RunNscc

/-! # An accepted run with the NSCC pair on the wire -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation rest := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage four.out using [four.out, heap, timers, Lists.storage, drain_lit]

/-- Both timers at phase 1 precede both starts of service at phase 2. -/
noncomputable def log : List (Visit L L State) :=
  [⟨start.out, one.rest, one.after, one.event, one.children⟩, ⟨one.out, two.rest, two.after, two.event, two.children⟩,
   ⟨two.out, three.rest, three.after, three.event, three.children⟩, ⟨three.out, four.rest, four.after, four.event, four.children⟩]

theorem ran (marks : Mark) : Ran (TRIM := true) false compiled 1#u64 marks start.out start.state
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log four.out four.state :=
  .step one.time_eq (by decide) one.popped_eq one.target_eq one.shown_eq one.taken_eq rfl one.out_eq
    (by simp [records, one.rest, one.children, vec_lit])
  (.step two.time_eq (by decide) two.popped_eq two.target_eq two.shown_eq two.taken_eq rfl two.out_eq
    (by simp [records, two.rest, two.children, vec_lit])
  (.step three.time_eq (by decide) three.popped_eq three.target_eq three.shown_eq three.taken_eq rfl three.out_eq
    (by simp [records, three.rest, three.children, vec_lit])
  (.step four.time_eq (by decide) four.popped_eq four.target_eq four.shown_eq four.taken_eq rfl four.out_eq
    (by simp [records, four.rest, four.children, vec_lit])
  (.stop rest_eq (by decide)))))

/-- Host 1 sent the first packet of the NSCC flow. -/
theorem sent : ∃ t, four.state.hosts = .Table t ∧ ∃ h, t.states.val[1]? = some h ∧
    ∃ g, h.generators.val[0]? = some g ∧ g.flow = source.generator.flow ∧
      g.packets_emitted.val = 1 ∧ g.bytes_emitted.val = 4000 ∧ h.in_service.isSome = true := by
  refine ⟨_, rfl, ?_⟩
  simp [vec_lit]
  rfl

/-- The checks of the compiled image suffice at every horizon, including
    the stop of the image. The only input is the driver's actual calls. -/
theorem on_spec {horizon : U64} {log : List (Visit L L State)} {last : Pending} {final : State}
    (steps : ∀ marks, Ran (TRIM := true) false compiled horizon marks start.out start.state
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log last final) :
    let r := (launch (TRIM := true) false compiled horizon start.state log).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state log)) (driver (TRIM := true) false compiled horizon)
        r.image (pinned (Dispatched (bodies r)) origin) r.shape
        start.out before start.state () last final log frames after ∧ frames.length = log.length ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) ∧
      ∃ s n, source.Found s n ∧ OnSpec.Nscc.Whole r false (source.pair s n) before (source.first s n) frames after := by
  obtain ⟨start', before, frames, after, init, run, sees⟩ :=
    checks.realized image_accepted start.state_eq start.out_eq steps
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  exact ⟨before, frames, after, run, by simpa using (congrArg List.length run.batches).symm, sees,
    accepted_nscc_on_spec image_accepted start' (checks.driven image_accepted) (checks.agree image_accepted)
      rfl init run source fresh⟩

/-- The checks give a single history for every step of this run. Both
    sources have ticked and started transmission. -/
theorem nscc_run :
    let r := (launch (TRIM := true) false compiled 1#u64 start.state log).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state log)) (driver (TRIM := true) false compiled 1#u64)
        r.image (pinned (Dispatched (bodies r)) origin) r.shape
        start.out before start.state () four.out four.state log frames after ∧ frames.length = 4 ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger four.state) (observe after) ∧
      ∃ s n, source.Found s n ∧ OnSpec.Nscc.Whole r false (source.pair s n) before (source.first s n) frames after :=
  on_spec ran

end DispatchProof.Accept.Nscc
