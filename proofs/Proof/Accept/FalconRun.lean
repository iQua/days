import Proof.Accept.Falcon
import Proof.Accept.FalconRoutes
import Proof.Accept.FalconLaunch
import Proof.Accept.RunFalcon

/-! # The Falcon theorem for every execution of the fixture -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The checks of the compiled image suffice at every horizon, including
    the stop of the image. The only input is the driver's actual calls. -/
theorem on_spec {horizon : U64} {log : List (Visit L L State)} {last : Pending} {final : State}
    (steps : ∀ marks, Ran (TRIM := true) true compiled horizon marks start.out start.state
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log last final) :
    let r := (launch (TRIM := true) true compiled horizon start.state log).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state log)) (driver (TRIM := true) true compiled horizon)
        r.image (pinned (Dispatched (ranBodies true r)) origin) r.shape
        start.out before start.state () last final log frames after ∧ frames.length = log.length ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) ∧
      ∃ z : source.Ends, ∃ k, OnSpec.Falcon.Whole r (z.pair k) before z.first frames after := by
  obtain ⟨start', before, frames, after, init, run, sees⟩ :=
    checks.realized image_accepted start.state_eq start.out_eq steps
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  exact ⟨before, frames, after, run, by simpa using (congrArg List.length run.batches).symm, sees,
    accepted_falcon_on_spec image_accepted start' (checks.driven image_accepted) (checks.agree image_accepted)
      rfl init run source fresh⟩

end DispatchProof.Accept.Falcon
