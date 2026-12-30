import Proof.Dispatch.Assembly

/-! # Both ends of each call

A history follows the actual frames of the supplied execution. Match its loop
with the driver's calls, in order. Determinism identifies the frame, and the
timer request and the emitted batch identify the next queue. This recovers
the decoded Rust state *after* each call as well as before it. In particular
the receiver of a child event reads the words present after service. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

/-- A relation across consecutive cuts of the given list of frames. -/
inductive Through {S : StateFamily} (R : MachineState S → Frame S → MachineState S → Prop) :
    MachineState S → List (Frame S) → MachineState S → Prop
  | done (s) : Through R s [] s
  | next {s t f fs u} (head : R s f t) (tail : Through R t fs u) : Through R s (f :: fs) u

variable {H M A X Y : Type} {S : StateFamily}
    {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q last : Queue H M} {x final : X} {y : Y} {old : Children} {ts : Timers}
    {log : List (Visit H M X)} {frames : List (Frame S)}

/-- The state and queue on both sides of a real dispatch. -/
structure Across (image : SimulationImage S) (body : Body S) (v : View S X) (cut : Option Nat)
    (s : MachineState S) (f : Frame S) (t : MachineState S) : Prop where
  step : Step image (graph body) cut s f t
  valid : MachineWellFormed image s
  source : ∃ x, Synced image v x s
  result : ∃ y, Synced image v y t
  here : t.localState f.node = f.result.nextState
  away : ∀ n, n ≠ f.node → t.localState n = s.localState n

private theorem request_unique {r r' : Option scalar.SupersededTimer} {e : DaysExecutor.Event} {t : Option ArmedTimer}
    (h : Request r e t) (h' : Request r' e t) : r = r' := by
  cases t <;> cases r <;> cases r' <;> try first | rfl | contradiction
  rename_i a b
  cases a; cases b
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  dsimp only at h1 h2 h3 h1' h2' h3'
  rw [UScalar.eq_of_val_eq (h1.symm.trans h1'), UScalar.eq_of_val_eq (h2.symm.trans h2'), UScalar.eq_of_val_eq (h3.symm.trans h3')]

private theorem called_unique {a : Raw} {b b' : Reply} {f g : Frame S}
    (ids : UniqueNodeIds image) (det : TransitionDeterministic (graph body))
    (one : Called image body c.marks before a b f) (two : Called image body c.marks before a b' g) :
    f = g ∧ b.last.val = b'.last.val ∧ b.request = b'.request ∧ b.output.val = b'.output.val := by
  have node := List.inj_on_of_nodup_map ids one.member two.member (one.returned.target.trans two.returned.target.symm)
  have parent := one.parent.trans two.parent.symm
  obtain ⟨n, e, input, res⟩ := f
  obtain ⟨n', e', input', res'⟩ := g
  dsimp only at node parent
  subst n' e'
  have l := one.transition
  have r := two.transition
  have state := one.input.trans two.input.symm
  dsimp only at l r state
  obtain rfl := det _ _ _ _ _ l r
  subst input'
  exact ⟨rfl, one.output.2.trans two.output.2.symm, request_unique one.returned.request two.returned.request,
    List.map_injective_iff.mpr (fun _ _ => project_injective) (one.output.1.trans two.output.1.symm)⟩

/-- The two sequences already start at the same queue. No storage or
    intermediate-state premise is needed to keep them together. -/
theorem Loop.through (binding : Binding c d image body v) (det : TransitionDeterministic (graph body))
    (loop : Loop c image body d.cut q before frames last after) (start : Represents c image q before)
    (calls : Calls c d q x y old ts log last final) (sync : Synced image v x before) :
    Through (Across image body v d.cut) before frames after := by
  induction loop generalizing x y old ts log final with
  | stop => exact .done _
  | @next s before a popped b f mid out frames last after dispatch retire insert rest ih =>
    cases calls with
    | done guard =>
      rw [binding.stop] at guard
      obtain ⟨_, read, value⟩ := guard
      obtain ⟨_, read', value'⟩ := dispatch.check
      cases ok_injective (read.symm.trans read')
      cases value.symm.trans value'
    | @step _ _ _ _ _ a' popped' _ _ _ _ _ _ _ mid' out' _ _ _ guard pop target invoke _ take cancel publish tail =>
      have eq := ok_injective (dispatch.pop.symm.trans pop)
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨step, model⟩ := iteration binding.protocol.laws start dispatch retire insert
      obtain ⟨_, live, _⟩ := selected c start.model start.size dispatch.check dispatch.pop
      obtain ⟨b', f', call, output, timers, valid, _⟩ :=
        bind_handler binding.protocol binding.slots binding.nodes binding.handlers sync start.machine live target invoke take
      obtain ⟨rfl, cursor, request, children⟩ := called_unique binding.protocol.laws.ids det dispatch.call call
      have removed := cancel.one timers
      rw [← request] at removed
      cases retire.unique removed
      rw [← output, ← children] at publish
      cases insert.unique publish
      have same : commit image before b f = commit image before b' f := by unfold commit; rw [cursor]
      rw [← same] at valid
      exact .next ⟨step, start.machine, ⟨_, sync⟩, ⟨_, valid⟩,
        by simp [commit, materializeScalarResult], fun n ne => by simp [commit, materializeScalarResult, ne]⟩
        (ih model tail valid)

namespace Assembly

open Model Completion SwitchArm HostArm

/-- Each of the nine shipped arm proofs gives its binding and determinism.
    This is the same binding as in `assembled`. -/
theorem through {r : Setting H M A Y} (m : Machine r) {choice : Choice Rows}
    {arms : model.TransitionHandler → Body Rows} (each : ∀ h, Proves m choice h (arms h))
    {q last : Queue H M} {y : Y} {final : Rust} {before after : MachineState Rows} {frames : List (Frame Rows)}
    (run : Execution r.c r.d r.image (pinned (Dispatched arms) origin) r.shape q before r.x₀ y last final r.log frames after) :
    Through (Across r.image (pinned (Dispatched arms) origin) r.shape r.d.cut) before frames after := by
  have arm : ∀ h, Arm m.buffer r.image (arms h) r.c.marks h := fun h => by
    rw [m.marks]
    exact ⟨(each h).protocol, (each h).handles (Stage.inRun m.reuse m.nodes m.stop (each h).protocol m.owned
      m.distinct (sent_ready (each h).lawful) m.marks m.mode h)⟩
  have binding := Arms.binding_decoded m.buffer arm m.nodes m.stop m.static (valid_decoded m.ids)
  have laws : Lawful r.image choice (Dispatched arms) := .dispatched fun h => (each h).lawful
  exact run.loop.through binding (graph_deterministic (Functional.pinned laws.determinate)) run.start run.calls run.began

end Assembly
end DispatchProof
