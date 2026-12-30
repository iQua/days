import Proof.Dispatch.Recorded

/-! # Two effects of a stage start

The first tick and the pacer are independent of the optional NSCC table. The table
itself must still be threaded through the releases. Only the controller of the flow
that starts can be reset, and it starts its clock at the release time. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime Completion

variable {g g' : image.FlowGeneratorState} {node : event.NodeId} {now : U64}
  {sel sel' : Option roce_selective.HostSelectiveRoceState} {child : Option scalar.ChildEmission}

/-- The projection used by the event, token and scheduling proofs. -/
def startTick (g : image.FlowGeneratorState) (node : event.NodeId) (now : U64) :
    Result (Option scalar.ChildEmission × image.FlowGeneratorState) := do
  let (child, next, _) ← scalar.stage.start_roce g none node now
  ok (child, next)

theorem startTick_none (run : startTick g node now = ok (child, g')) :
    scalar.stage.start_roce g none node now = ok (child, g', none) := by
  unfold startTick scalar.stage.start_roce at run
  unfold scalar.stage.start_roce
  cases kind : g.kind <;> simp only [kind, scalar.selective.find_sender_mut, bind_ok, uncurry] at run ⊢ <;>
    cases same run <;> rfl

/-- The selective table after starting a stage. For senders other than RoCE this is the identity. -/
def StartsTable (g : image.FlowGeneratorState) (node : event.NodeId) (now : U64)
    (sel sel' : Option roce_selective.HostSelectiveRoceState) : Prop :=
  ∃ child g', scalar.stage.start_roce g sel node now = ok (child, g', sel')

theorem StartsTable.once {other} (h : StartsTable g node now sel sel') (k : StartsTable g node now sel other) :
    sel' = other := by
  obtain ⟨_, _, a⟩ := h
  obtain ⟨_, _, b⟩ := k
  cases same (a.symm.trans b); rfl

theorem StartsTable.plain (sel : Option roce_selective.HostSelectiveRoceState) (node : event.NodeId) (now : U64)
    (plain : ∀ r, g.kind ≠ .Roce r) : StartsTable g node now sel sel := by
  unfold StartsTable scalar.stage.start_roce
  cases k : g.kind <;> first | exact ⟨_, _, rfl⟩ | exact absurd k (plain _)

theorem start_tick (run : scalar.stage.start_roce g sel node now = ok (child, g', sel')) :
    startTick g node now = ok (child, g') := by
  unfold startTick
  unfold scalar.stage.start_roce at run ⊢
  cases kind : g.kind <;> rw [kind] at run <;> simp only [scalar.selective.find_sender_mut, bind_ok, uncurry]
  case Roce =>
    obtain ⟨⟨o, put⟩, _, run⟩ := bound run
    rcases o with _ | ⟨_, _ | _⟩ <;> dsimp only [uncurry] at run
    · cases same run; rfl
    · cases same run; rfl
    · obtain ⟨_, _, run⟩ := bound run
      cases same run; rfl
  all_goals cases same run; rfl

/-- The table after one or several starts, projected onto the recovery rows. -/
structure SameRecovery (sel sel' : Option roce_selective.HostSelectiveRoceState) : Prop where
  records : recorded sel' = recorded sel
  record : ∀ f, recordFor sel' f = recordFor sel f
  receivers : sel'.map (·.receivers) = sel.map (·.receivers)
  received : ∀ f, receivedFor sel' f = receivedFor sel f

theorem SameRecovery.refl (sel) : SameRecovery sel sel := ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩

theorem SameRecovery.trans {sel''} (h : SameRecovery sel sel') (k : SameRecovery sel' sel'') :
    SameRecovery sel sel'' :=
  ⟨k.records.trans h.records, fun f => (k.record f).trans (h.record f), k.receivers.trans h.receivers,
    fun f => (k.received f).trans (h.received f)⟩

theorem StartsTable.keeps (step : StartsTable g node now sel sel') :
    SameRecovery sel sel' ∧ (∀ f, f ≠ g.flow → controlFor sel' f = controlFor sel f) ∧
      (controlFor sel' g.flow).isSome = (controlFor sel g.flow).isSome := by
  have unchanged : sel' = sel → SameRecovery sel sel' ∧
      (∀ f, f ≠ g.flow → controlFor sel' f = controlFor sel f) ∧
      (controlFor sel' g.flow).isSome = (controlFor sel g.flow).isSome := by
    rintro rfl
    exact ⟨.refl _, fun _ _ => rfl, rfl⟩
  obtain ⟨child, g', run⟩ := step
  unfold scalar.stage.start_roce at run
  cases kind : g.kind <;> rw [kind] at run
  case Roce =>
    obtain ⟨⟨o, put⟩, found, run⟩ := bound run
    have keeps : ∀ {s c c'}, scalar.selective.find_sender_mut sel g.flow = ok (some (s, c), put) →
        sel' = put (some (s, c')) → c'.isSome = c.isSome →
        SameRecovery sel sel' ∧ (∀ f, f ≠ g.flow → controlFor sel' f = controlFor sel f) ∧
          (controlFor sel' g.flow).isSome = (controlFor sel g.flow).isSome := by
      rintro s c c' lookup rfl shape
      have wrote := found_before lookup rfl shape
      refine ⟨⟨wrote.records, fun f => ?_, wrote.receivers, wrote.received⟩, wrote.controls, ?_⟩
      · by_cases eq : f = g.flow
        · subst f; exact wrote.record.trans (recordFor_some lookup).symm
        · exact wrote.others _ eq
      · rw [wrote.control, controlFor_some lookup, shape]
    rcases o with _ | ⟨s, _ | c⟩ <;> dsimp only [uncurry] at run
    · cases same run; exact unchanged (absent_unchanged found)
    · cases same run; exact keeps found rfl rfl
    · obtain ⟨state, _, run⟩ := bound run
      cases same run; exact keeps found rfl rfl
  all_goals cases same run; exact unchanged rfl

end DispatchProof.HostArm
