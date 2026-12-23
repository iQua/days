import Proof.Horizon.Accepted
import Proof.Accept.RenoWhole

/-! # A run that meets the premises of `accepted_coordinated`

The run of [RenoWhole.lean](../Accept/RenoWhole.lean): one Reno flow over one switch, up to the stop of its image at 499 ns. The least channel delay is 1 ns. -/

namespace HorizonProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly
open DispatchProof.Accept.Reno.Whole

/-- **The coordinator of the accepted Reno run.** A loop with right replies exists, and each such loop ends in the result of the two steps of the
    serial run. -/
theorem reno_coordinated :
    let r := (launch false Reno.Whole.compiled 500#u64 start.state log).setting
    let step := graph (pinned (Dispatched (bodies r)) origin)
    ∃ before frames after,
      Execution (containers (marking Reno.Whole.compiled start.state log)) (driver false Reno.Whole.compiled 500#u64) r.image (pinned (Dispatched (bodies r)) origin) r.shape
        start.out before start.state () two.out two.state log frames after ∧ frames.length = 2 ∧
      (∀ finish, Coordinated r.image step (some 1#u64) 500#u128 (barrier before) finish → SameMachineResult r.image after finish.machine) ∧
      ∃ finish, Coordinated r.image step (some 1#u64) 500#u128 (barrier before) finish := by
  obtain ⟨start', lawful, before, frames, after, init, run, _⟩ := checks.launched accepts start.state_eq start.out_eq ran
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  refine ⟨before, frames, after, run, by simpa [log] using (congrArg List.length run.batches).symm, ?_⟩
  exact accepted_coordinated accepts start' (checks.driven accepts) (fun cut is => by cases is; decide) init lawful run (delay := some 1#u64) (stop := 500#u128)
    (by rw [channels_is]; rfl) (by rw [stop_is]; rfl)

end HorizonProof
