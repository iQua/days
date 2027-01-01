import Proof.Round.Adaptive.Assemble
import Proof.Round.Adaptive.Finish
import Proof.Round.Adaptive.Spec
import Proof.Round.Adaptive.Threads

/-! # Both engines return the same result on the two-uplink run

The same ten calls as in `adaptive_run` supply the serial execution.
A worker and a coordinator complete two rounds. Their result still has
both packet ranks and the memory of the second decision. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (okay_is six dealt_one locates starts_one pushes)

namespace DispatchProof.Accept.Adaptive.Whole

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Both finishes succeed and their full results agree, with the two
    uplink choices still in the packet table at the stop time. -/
theorem adaptive_same : BothUplinks log ∧
    ∃ r r' s, scalar.TransitionState.finish ten.state ⟨lit waiting⟩ = ok r ∧
      cpu.end.assemble_result heap timers compiled done₁.2.1.lps .Summary = ok (.Ok r') ∧
      r = r' ∧ r.spray = some s ∧ s.packet_choices.val = [rank₀, rank₆] ∧
      s.switches.val = [⟨some 2#u32, 2#u64⟩, cold, cold, cold] := by
  have both : cpu.end.assemble_result heap timers compiled done₁.2.1.lps .Summary = ok (.Ok result₂) := by
    rw [same_lps]
    exact assembles
  obtain ⟨s, choice⟩ := final_choices
  refine ⟨both_uplinks, result₁, result₂, s, finishes, both, ?_, choice⟩
  obtain ⟨moves, memory⟩ := ran (marking compiled start.state [])
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  have load : fel.ScalarFutureEvents.load heap timers Lists.copy allocate compiled.initial_events.deref () = ok (.Ok start.out) :=
    (started_up (HPCC := false) (SPRAY := true) (SWIFT := false) (horizon := 201#u64)
      (log := log) (new_starts new_state) start.out_eq).load
  exact EndCode.same_result (c := Accept.containers (marking compiled start.state [])) (sides := sides compiled)
    (horizon := some 201#u64) accepts new_state load moves.replay (moves.storage memory)
    (checks.agree accepts) (checks.driven accepts).tabled (fun _ => rfl) (okay_is shares_eq) slots_are
    (dealt_one six) locates (starts_one six) (fun _ => gives) (fun _ => okay_is lps_eq)
    (fun t cut => by cases cut; decide) (delay := some 101#u64) (stop := 201#u128)
    (by rw [channels_is]; rfl) rfl (by scalar_tac)
    (h := fun _ => heard) (workers := fun _ => took₄.2.1) (k := led)
    pushes ThreadCase.hears ThreadCase.leading thread₀ thread₁ delivered
    EndCode.events_sorts drained₁ finishes both

end DispatchProof.Accept.Adaptive.Whole
