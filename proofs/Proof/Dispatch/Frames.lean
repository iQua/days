import Proof.Dispatch.Production

/-! # The steps of a finished run

`Loop.called` says that each step of a run is a call of the body. `Loop.always` is the induction over
the run: a fact about one LP that holds at the start, and that each step keeps, holds at each step. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof FelProof.Live RustTime
open Aeneas.Std.Result EventProof

variable {H M A : Type} {S : StateFamily} {c : Containers H M A} {image : SimulationImage S} {body : Body S}

/-- **What each step keeps holds in the whole run.** `P` is about the state of one LP. -/
theorem Loop.always {cut : Option Nat} {q last : Queue H M} {before after : MachineState S} {frames : List (Frame S)}
    (loop : Loop c image body cut q before frames last after) (P : ∀ n : NodeDescriptor, RoleState S n.kind → Prop)
    (start : ∀ n ∈ image.nodes, P n (before.localState n))
    (step : ∀ f ∈ frames, P f.node f.input → P f.node f.result.nextState) :
    (∀ f ∈ frames, P f.node f.input) ∧ ∀ n ∈ image.nodes, P n (after.localState n) := by
  induction loop with
  | stop => exact ⟨fun f mem => absurd mem List.not_mem_nil, start⟩
  | @next s before a popped b f mid out frames last after dispatch retire insert rest ih =>
    have here : P f.node f.input := by rw [dispatch.call.input]; exact start _ dispatch.call.member
    have next := step f List.mem_cons_self here
    obtain ⟨all, final⟩ := ih (fun n mem => by
      by_cases same : n = f.node
      · subst same; simpa [commit, materializeScalarResult] using next
      · simpa [commit, materializeScalarResult, same] using start n mem)
      fun g mem => step g (List.mem_cons_of_mem _ mem)
    exact ⟨fun g mem => by rcases List.mem_cons.mp mem with rfl | mem; exacts [here, all g mem], final⟩

/-- Each frame of the run is a call of the body. -/
theorem Loop.called {cut : Option Nat} {q last : Queue H M} {before after : MachineState S} {frames : List (Frame S)}
    (loop : Loop c image body cut q before frames last after) :
    ∀ f ∈ frames, f.node ∈ image.nodes ∧ ∃ h a mark seq rows req, f.parent = wire a mark ∧ handler h = (f.node.kind, kind a.kind) ∧
      body h f.node a mark f.input seq rows req f.result := by
  induction loop with
  | stop => exact fun f mem => absurd mem List.not_mem_nil
  | next dispatch _ _ _ ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have ⟨member, parent, _, _, returned, _⟩ := dispatch.call
      exact ⟨member, _, _, _, _, _, _, parent, by rw [(handler_iff ..).mp returned.selected, role_round_trip], returned.called⟩
    · exact ih g mem

/-- **No step of the run is after the stop.** -/
theorem Run.within {step : TransitionRelation S} {cut : Option Nat} {before after : MachineState S} {frames : List (Frame S)}
    (run : Run image step cut before frames after) : ∀ f ∈ frames, f.parent.key.timeNs ≤ image.stopTimeNs := by
  have all : ∀ {eligible : DaysExecutor.Event → Prop} {b e a}, CanonicalSerialExecution image step eligible b e a → ∀ x ∈ e, eligible x := by
    intro eligible b e a exec
    induction exec with
    | refl => exact fun _ mem => absurd mem List.not_mem_nil
    | step first _ ih =>
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      exacts [first.1.2.1, ih x mem]
  exact fun f mem => (all run.1.1 f.parent (List.mem_map_of_mem mem)).1

end DispatchProof
