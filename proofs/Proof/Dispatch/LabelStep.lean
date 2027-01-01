import Proof.Dispatch.Choices

/-! # The PLB step of a labelled flow

After Swift feedback the sender of a flow with PLB may move the label of the flow (`plb_ack`). `label_step` says what this call does to the sprayer: it
writes the PLB state of one flow. No packet gets or loses its choice, and no flow counts a draw. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime
open StoreProof

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => cases e; simp at h
  | div => simp at h

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- Two sprayers with the same packets and the same list of old choices hold the same choices. -/
private theorem same_choices {x : scalar.TransitionState} {rt : scalar.SprayRuntime} {flows : scalar.SprayFlowStore} (has : x.spray = some rt) (p : U64) :
    (some { rt with flows := flows } : Option scalar.SprayRuntime).map (choiceAt · p) = x.spray.map (choiceAt · p) := by
  rw [has]; rfl

/-- **`plb_ack` writes the PLB state of one flow**, and nothing else. -/
theorem label_step {x y : scalar.TransitionState} {flow : event.FlowId} {ack : plb.AckEvent}
    (planned : x.spray.isSome = true → x.image.spray.isSome = true)
    (run : scalar.TransitionState.plb_ack x flow ack = ok (.Ok (), y)) :
    (∃ choices, y = { x with spray := choices }) ∧ KeepsPaths x y := by
  unfold scalar.TransitionState.plb_ack at run
  cases has : x.spray with
  | none => simp [has] at run
  | some rt =>
  obtain ⟨plan, is⟩ := Option.isSome_iff_exists.mp (planned (by rw [has]; rfl))
  simp only [has] at run
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  simp only [uncurry] at run
  -- Each case writes one entry back, with the aim and the ordinal that it had.
  have finish : ∀ (f : spray.SprayFlowState) (c : spray.SprayEpochCache), o = some (f, c) → ∀ f' : spray.SprayFlowState, aim f' = aim f →
      f'.send_ordinal = f.send_ordinal → KeepsPaths x { x with spray := some { rt with flows := back (some (f', c)) } } := by
    intro f c eq f' aims ordinal
    have table : Choosing x → Choosing { x with spray := some { rt with flows := back (some (f', c)) } } := fun before => by
      refine ⟨fun rt' eq' => by cases eq'; exact before.table rt has, ?_, Remembers.kept before.memory rfl (by rw [has]; rfl)⟩
      obtain ⟨flows, caches, dense, size, _, cached⟩ := before.steered plan rt is has
      rw [dense] at lent
      obtain ⟨none', _⟩ | ⟨g, d, some', atF, atC, put⟩ := flow_borrowed size lent
      · rw [none'] at eq; cases eq
      · obtain ⟨rfl, rfl⟩ : f = g ∧ c = d := by simpa using eq.symm.trans some'
        exact before.steered.wrote is has dense rfl rfl (put f' c) atF atC aims fun m permutes => cached _ f c m atF atC permutes
    refine ⟨table, fun before d _ _ => path_congr (x := x) (y := { x with spray := some { rt with flows := back (some (f', c)) } }) rfl before (table before) (same_choices has d.id), by rw [has]; rfl, fun _ p drawn => .inl ?_,
      fun before => (Undrawing.borrowed before.steered is has lent).2 f c eq f' ordinal c, fun _ p now => .inl ?_⟩
    · unfold drawnFor at drawn ⊢; rw [has]; exact drawn
    · obtain ⟨_, eq', was⟩ := now
      cases eq'
      exact ⟨rt, has, was⟩
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨f, c⟩ := p
  cases label : f.plb with
  | none =>
    simp only [label] at run
    cases same run
    exact ⟨⟨_, rfl⟩, finish f c rfl f rfl rfl⟩
  | some labelled =>
    simp only [label] at run
    obtain ⟨⟨state, moved⟩, _, run⟩ := bound run
    cases same run
    exact ⟨⟨_, rfl⟩, finish f c rfl _ (by simp [aim, usesPaths, labelInputs, label]) rfl⟩

/-- The same step seen from a state that agrees on the image, the sprayer and the packets. -/
theorem label_kept {x z w y : scalar.TransitionState} {flow : event.FlowId} {ack : plb.AckEvent} (first : KeepsPaths x z)
    (planned : w.spray.isSome = true → w.image.spray.isSome = true)
    (net : w.image = z.image) (spray : w.spray = z.spray) (packets : w.packets = z.packets)
    (run : scalar.TransitionState.plb_ack w flow ack = ok (.Ok (), y)) : KeepsPaths x { z with spray := y.spray } := by
  obtain ⟨⟨choices, rfl⟩, keeps⟩ := label_step planned run
  exact (first.trans (keeps.around net spray (y := { z with spray := choices }) net.symm rfl packets.symm) fun _ now _ => now).weaken
    fun _ who => who.elim id id

end DispatchProof.Completion
