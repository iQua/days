import Proof.Round.RenoRounds
import Proof.Round.Setup.RenoLps
import Proof.Round.Setup.Workers

/-! # The loader and the workers of a concrete run

`reno_loaded` is a case for `loaded_multicore`: the accepted Reno image, the six processes that the shipped loader builds from it, and the round of [RenoRounds.lean](../RenoRounds.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (seated)
open SetupProof (pinOf Owned)

namespace DispatchProof.Accept.Reno.Whole

/-- The states in the processes are those that `new_local` returned in [RenoStart.lean](../RenoStart.lean). -/
theorem loaded_states : ∀ lp ∈ lps.val, locals lp.node = lp.transitions := by
  intro lp mem
  rw [show lps.val = _ from vec_lit _ rfl] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The loader pins nothing. -/
theorem loaded_pins : pinOf lps.val = none' := by
  funext n q
  refine propext ⟨?_, False.elim⟩
  rintro ⟨lp, mem, _, id, inside, _⟩
  rw [show lps.val = _ from vec_lit _ rfl] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases inside

/-- The image has no pacing timer. -/
theorem owned : Owned compiled := by
  intro e mem kind
  rw [events_is, vec_val] at mem
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem; cases kind

/-- **A case for `loaded_multicore`**: all its premises hold for this run, beginning with the call of the loader. After the round the workers together have the last state of the serial engine. -/
theorem reno_loaded :
    let r := (launch false compiled 500#u64 start.state log).setting
    ∃ w after, Rounds r.c.marks false compiled.nodes.val (pinOf lps.val) (some 1#u64) 500#u128
        (seated r.c.marks (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project r.c.marks))) locals) w ∧
      RoundProof.Point r two.out two.state two.state after [] ∧ Whole r.c.marks (Left r) (pinOf lps.val) (start.state, locals) two.state after.pending [] w := by
  intro r
  have new : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
    have run := start.state_eq
    unfold Accept.started at run
    obtain ⟨r, new, same⟩ := Start.bound run
    cases r with
    | Err => simp at same
    | Ok => cases Start.same same; exact new
  obtain ⟨w, rounds⟩ := one_round r.c.marks
  obtain ⟨calls, memory⟩ := ran (marking compiled start.state log)
  let _ : Ord FelProof.Live.Lists.L := ⟨fun _ _ => .eq⟩
  rw [← loaded_pins] at rounds
  obtain ⟨after, point, whole⟩ := SetupProof.loaded_multicore accepts owned checks.packets checks.placed new (checks.driven accepts) (checks.agree accepts) rfl
    (checks.fallback (HPCC := false) (SWIFT := false) (horizon := 500#u64) (x := start.state) (log := log)) (started_up (HPCC := false) (SWIFT := false) (horizon := 500#u64) (log := log) started start.out_eq)
    calls memory (fun _ => rfl) loader_runs loaded_states (fun on => by rw [spray_is] at on; cases on) (fun t cut => by cases cut; decide) (delay := some 1#u64) (stop := 500#u128) (by rw [channels_is]; rfl) rfl
    rounds
  exact ⟨w, after, rounds, point, whole⟩

end DispatchProof.Accept.Reno.Whole
