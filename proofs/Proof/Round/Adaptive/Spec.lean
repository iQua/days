import Proof.Round.Adaptive.Checks
import Proof.Round.Adaptive.Run
import Proof.Round.Accepted
import Proof.Accept.RunAdaptive

/-! # The adaptive run meets the whole-run theorems

Leaf 2 has three queues. Its two uplinks lead to spines 4 and 5. Both
messages are children of steps of this execution, at different ports. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem new_state : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
  have run := start.state_eq
  unfold Accept.started at run
  obtain ⟨r, new, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact new

/-- Read the two sends directly from the log of the driver. -/
def BothUplinks (l : List (Visit L L State)) : Prop :=
  let sent := fun i : Nat => l[i]?.bind fun v =>
    v.children.val[1]?.map fun e => (v.parent.target, e.kind, e.payload, e.target, e.key.time_ns)
  sent 6 = some (2#u64, .RemoteArrival, 0#u64, 5#u64, 300#u64) ∧
  sent 9 = some (2#u64, .RemoteArrival, 6#u64, 4#u64, 350#u64)

theorem both_uplinks : BothUplinks log := by
  simp only [BothUplinks, log, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
    seven.children, ten.children]
  constructor <;> rw [vec_lit _ rfl] <;> rfl

/-- The same ten visits witness the serial run and every clause of the
    adaptive specification. The initial plan has no pending ranks. -/
theorem adaptive_run :
    let r := (launch false compiled 201#u64 start.state log (SPRAY := true)).setting
    ∃ before frames after, InitialMachine r.image before ∧
      Execution (containers (marking compiled start.state log)) (driver false compiled 201#u64 (SPRAY := true))
        r.image (pinned (Dispatched (ranBodies false r)) origin) r.shape
        start.out before start.state () ten.out ten.state log frames after ∧
      frames.length = 10 ∧ BothUplinks log ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger ten.state) (observe after) ∧
      OnSpec.Adaptive.Whole r plan false frames ten.state
        (fun p => ∀ row ∈ plan.packet_choices.val, row.payload ≠ p) ∧
      OnSpec.Adaptive.Whole r plan false frames ten.state (fun _ => True) := by
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  have start' := new_starts new_state
  have startup := RoundProof.started_up (HPCC := false) (SPRAY := true) (SWIFT := false)
    (horizon := 201#u64) (log := log) start' start.out_eq
  obtain ⟨calls, storage⟩ := ran (marking compiled start.state log)
  obtain ⟨before, init, _, frames, after, run, sees⟩ :=
    accepted_run accepts start' (checks.driven accepts) (checks.agree accepts) rfl
      (checks.fallback (HPCC := false) (SPRAY := true) (TRIM := false) (SWIFT := false)
        (horizon := 201#u64) (x := start.state) (log := log)) startup calls storage
  exact ⟨before, frames, after, init, run, by simpa [log] using (congrArg List.length run.batches).symm,
    both_uplinks, sees,
    accepted_adaptive_on_spec accepts new_state (checks.driven accepts) (checks.agree accepts) rfl init run planned rfl,
    accepted_adaptive_with_history accepts new_state (checks.driven accepts) (checks.agree accepts) rfl init run
      planned rfl (.empty rfl)⟩

end DispatchProof.Accept.Adaptive.Whole
