import Proof.Dispatch.Lawful
import Proof.Dispatch.FeedbackArrival
import Proof.Dcqcn.Feedback

/-! # What the scheduling theorems and the specification take from an arrival

`Answers.lawful` is the part of the results that this body owes. The state and the event
fix the step of each kind: `plain_once`, `feedback_once` and `cnp_once`. `cnp_spec` says that
the reaction to a CNP is the one of the DCQCN specification. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model

/-- **What an arrival at a host owes the results**, if the protocol is a function. -/
theorem Model.Answers.lawful {R : NodeKind → Type} {image : SimulationImage (family R)} {replies : Replies R}
    {choice : Choice (family R)}
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer →
      replies k input a plan' timer' → plan = plan' ∧ timer = timer') :
    Lawful image choice (Answers image replies) where
  determinate := Answers.determinate (replies := replies) once
  keys := by
    rintro h n a mark input seq rows req r ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩
    rw [call.result]
    simp [ObservationRecordsUseEventKey, answered, queued]
  channels := by
    rintro h n a mark input seq rows req r ⟨⟨_, _, _, _, _, _, plan, _, call⟩, _⟩ c mem away
    rw [call.result] at mem
    replace mem : c ∈ emits a seq.val plan.ops := mem
    rw [← call.wires] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    refine absurd ?_ away
    change row.event.target.val = n.id
    rw [((call.joins.children row inside).here (by simp [call.remote])).1, call.owner]
  starts := by
    rintro h n a mark input seq rows req r ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩
    refine ⟨fun h => absurd (call.remote.symm.trans h) (by simp),
      fun h => absurd (call.remote.symm.trans h) (by simp), fun _ _ => ?_, fun _ => carried_none fun c mem is => ?_⟩
    · rw [call.result, call.read]; rfl
    · rw [call.result] at mem
      replace mem : c ∈ emits a seq.val _ := mem
      rw [← call.wires] at mem
      obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
      exact call.joins.lane row inside is

namespace HostArm

open Completion SwitchArm

/-- **The state and the event fix the step of plain data.** -/
theorem plain_once {HPCC : Bool} {sent : Sent}
    {k input a plan plan' timer timer'} (one : plainReplies HPCC sent k input a plan timer)
    (two : plainReplies HPCC sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨flow, count, _, _, _, more, rfl, rfl⟩ := one
  obtain ⟨flow', count', _, _, _, more', rfl, rfl⟩ := two
  obtain rfl : count = count' := UScalar.eq_of_val_eq (more.trans more'.symm)
  exact ⟨rfl, rfl⟩

/-- **The state and the event fix the step of plain feedback.** -/
theorem feedback_once {HPCC : Bool} {sent : Sent}
    {k input a plan plan' timer timer'} (one : feedbackReplies HPCC sent k input a plan timer)
    (two : feedbackReplies HPCC sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, i, count, rest, how, came, _, index, does, rfl, rfl⟩ := one
  obtain ⟨p', i', count', rest', how', came', _, index', does', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl := Option.some.inj (index.symm.trans index')
  rcases does with ⟨position, g, first, gen, more, rfl, rfl⟩ | ⟨first, more, rfl, rfl⟩ <;>
    rcases does' with ⟨position', g', first', gen', more', rfl, rfl⟩ | ⟨first', more', rfl, rfl⟩
  · obtain rfl : position = position' := by simpa using first.symm.trans first'
    obtain rfl := Option.some.inj (gen.symm.trans gen')
    obtain rfl : count = count' := UScalar.eq_of_val_eq (more.trans more'.symm)
    exact ⟨rfl, rfl⟩
  · exact absurd (first.symm.trans first') (by simp)
  · exact absurd (first.symm.trans first') (by simp)
  · obtain rfl : count = count' := UScalar.eq_of_val_eq (more.trans more'.symm)
    exact ⟨rfl, rfl⟩

/-- **The state and the event fix the step of a CNP.** -/
theorem cnp_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : cnpReplies sent k input a plan timer)
    (two : cnpReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨_, p, i, position, g, out, _, came, _, index, first, gen, react, rfl, rfl⟩ := one
  obtain ⟨_, p', i', position', g', out', _, came', _, index', first', gen', react', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl : position = position' := by simpa using first.symm.trans first'
  obtain rfl := Option.some.inj (gen.symm.trans gen')
  obtain ⟨-, rfl⟩ : _ ∧ out = out' := by simpa using react.symm.trans react'
  exact ⟨rfl, rfl⟩

/-- **The reaction to a CNP is the one of the DCQCN specification**, for an admitted source. -/
theorem cnp_spec {a : Raw} {node : event.NodeId} {flow : event.FlowId} {g g' : image.FlowGeneratorState}
    {d : image.DcqcnGenerator} {stop : U64} {trace : Option dcqcn.DcqcnTransitionRecord}
    (admitted : DcqcnProof.Admitted g d stop) (react : scalar.dcqcn.feedback a node flow g = ok (.Ok trace, g')) :
    DcqcnProof.FeedbackRefines a node flow g d (.Ok trace) g' := by
  obtain ⟨_, _, run, refines⟩ := DcqcnProof.feedback_refines a node flow g d admitted
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using react.symm.trans run
  exact refines

end HostArm

end DispatchProof
