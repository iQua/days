import Proof.Round.End.CaseResults
import Proof.Round.End.Same
import Proof.Round.Setup.RenoCase

/-! # A run that meets all premises of `same_result`

`reno_same` is the accepted Reno image with one worker. Lean evaluated the loader ([RenoShares.lean](../Setup/RenoShares.lean), [RenoLps.lean](../Setup/RenoLps.lean)), the worker ([CaseRun.lean](CaseRun.lean)), the coordinator
([CaseLead.lean](CaseLead.lean)), and both results ([CaseResults.lean](CaseResults.lean)). This file adds the placement, and joins them. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

/-! ## The threads and the channels -/

/-- What the worker and the coordinator received, sent and said. -/
noncomputable def heard₀ : Worker.History L L := ⟨comes, took₂.2.2.out, [.Ready 0#usize (some 0#u64), .Round reply₀, .Finished report₀]⟩
noncomputable def led : Coordinator.History L L := ⟨done₁.2.2.told, replies⟩

theorem opens_run : cpu.rounds.open_worker heap timers ops 0#usize 1#usize lps = ok (.Ok began) := by
  have run := began_eq
  unfold opening at run
  obtain ⟨r, run, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact run

theorem thread₀ {marks} (w : Fin (1#usize : Usize).val) : Worker.Thread (Accept.containers marks) solo false false wires (·.out) (·.said) (·.heard) 1#usize (number w) lps heard₀ took₂.2.1 := by
  rw [sole w]
  exact ⟨false, began, least.2, some 0#u64, ⟨comes, [], [], []⟩, took₂.2.2, by
    intro lp mem
    rw [← loaded_states lp mem, show (locals lp.node).image = compiled by unfold locals; split <;> rfl]
    exact worker_ports accepts, opens_run, least_eq, rfl, rfl, rfl, works, rfl⟩

theorem thread₁ : Coordinator.Thread desk (·.told) (·.took) 1#usize (some 1#u64) 500#u128 led done₁.2.1 :=
  ⟨leads, ⟨replies, [], []⟩, done₁.2.2, lit_val _ rfl, lit_val _ rfl, lit_val _ rfl, rfl, lit_val _ rfl, rfl, rfl, leads_run, rfl⟩

/-- The channels deliver what the threads sent. -/
theorem delivered : Delivered 1#usize (fun _ => heard₀) led where
  commands w := by rw [sole w]; exact ⟨[], rfl⟩
  batches w := by rw [sole w]; exact ⟨[(⟨0, by decide⟩, batch)], rfl, fun v => by rw [sole v]; exact ⟨[], rfl⟩⟩
  replies := ⟨replies.map fun a => (⟨0, by decide⟩, a), rfl, fun v => by rw [sole v]; exact ⟨[], rfl⟩⟩

theorem lit_is {A : Type} (s : alloc.vec.Vec A) : (⟨lit s.val⟩ : alloc.vec.Vec A) = s := by
  refine (alloc.vec.Vec.eq_iff _ _).mpr ?_
  show (lit s.val).val = s.val
  rw [lit, dite_eq_left s.property, Slice.from_val]
/-- The coordinator has the LPs of the worker. -/
theorem same_lps : done₁.2.1.lps = took₂.2.1.lps := lit_is _

/-! ## The placement -/

/-- `locate` returns the placement. -/
theorem locates : cpu.start.locate SetupProof.dealing (alloc.vec.Vec.deref ⟨lit [six]⟩) 6#usize false = ok (.Ok solo) := by
  have large : core.num.Usize.MAX ≠ 0#usize := by intro eq; have := congrArg UScalar.val eq; simp [core.num.Usize.MAX] at this; scalar_tac
  have returns (b : Bool) : (pure b : Result Bool) = ok b := rfl
  evaluate [SetupProof.dealing, PairUsizeNodeId.Insts.Days_executorCpuStartPlaced.node, six, solo, SetupProof.unplaced, core.slice.Slice.contains, large, returns]

theorem pushes {marks} : RoundProof.Pushes (Accept.containers marks) := fun _ _ _ run => by
  cases Completion.same run; exact ⟨.refl _, fun _ order => order, fun _ => rfl⟩

/-! ## The theorem -/

/-- **All premises of `same_result` have a case.** The loader, the threads, `finish` and `assemble_result` all return `Ok` for the Reno image, and the two results are equal. -/
theorem reno_same : ∃ r r', scalar.TransitionState.finish two.state ⟨lit waiting⟩ = ok r ∧ cpu.end.assemble_result heap timers compiled done₁.2.1.lps .Summary = ok (.Ok r') ∧ r = r' := by
  have new : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
    have run := start.state_eq
    unfold Accept.started at run
    obtain ⟨r, new, same⟩ := Start.bound run
    cases r with
    | Err => simp at same
    | Ok => cases Start.same same; exact new
  have both : cpu.end.assemble_result heap timers compiled done₁.2.1.lps .Summary = ok (.Ok result₂) := by rw [same_lps]; exact assembles
  -- the theorem takes any marks, so these are the ones of the empty log
  obtain ⟨moves, memory⟩ := ran (marking compiled start.state [])
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  refine ⟨result₁, result₂, finishes, both, ?_⟩
  have load : fel.ScalarFutureEvents.load heap timers Lists.copy allocate compiled.initial_events.deref () = ok (.Ok start.out) := (started_up (HPCC := false) (SPRAY := false) (SWIFT := false) (horizon := 500#u64) (log := log) (new_starts new) start.out_eq).load
  -- `drive` returns `Ok`, since its calls do
  exact EndCode.same_result (c := Accept.containers (marking compiled start.state [])) (sides := sides compiled) (horizon := some 500#u64) accepts new load moves.replay (moves.storage memory)
    (checks.agree accepts) (checks.driven accepts).tabled (fun _ => rfl) (okay_is shares_eq) slots_are
    (dealt_one six) locates (starts_one six) (fun _ => gives) (fun _ => okay_is lps_eq)
    (fun t cut => by cases cut; decide) (delay := some 1#u64) (stop := 500#u128) (by rw [channels_is]; rfl) rfl (by scalar_tac)
    (h := fun _ => heard₀) (workers := fun _ => took₂.2.1) (k := led) pushes ThreadCase.hears ThreadCase.leading thread₀ thread₁ delivered
    EndCode.events_sorts drained₁ finishes both

end DispatchProof.Accept.Reno.Whole
