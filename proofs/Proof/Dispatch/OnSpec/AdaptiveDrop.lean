import Proof.Dispatch.OnSpec.AdaptiveSpec

/-! # A drop retires a packet without undoing the choice -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime AdaptiveProof
open StoreProof (returned)

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

private theorem retire {x y : State} {id} (run : x.drop_spray_choice id = ok y) :
    y.spray.map (·.switches) = x.spray.map (·.switches) := by
  unfold scalar.TransitionState.drop_spray_choice at run
  obtain ⟨full, _, run⟩ := returned run
  cases mode : x.spray with
  | none =>
    simp only [mode] at run
    cases same run
    rw [mode]
  | some rt =>
    simp only [mode] at run
    obtain ⟨⟨old, table⟩, _, run⟩ := returned run
    cases old with
    | none => cases same run; rfl
    | some entry =>
      cases full with
      | false => cases same run; rfl
      | true =>
        obtain ⟨_, _, run⟩ := returned run
        cases same run
        rfl

private theorem terminal {x y : State} {id r} (run : x.mark_terminal_mode true id = ok (r, y)) :
    y.spray.map (·.switches) = x.spray.map (·.switches) := by
  unfold scalar.TransitionState.mark_terminal_mode at run
  obtain ⟨⟨_, marked⟩, mark, run⟩ := returned run
  unfold scalar.TransitionState.mark_terminal at mark
  obtain ⟨⟨_, _⟩, _, mark⟩ := returned mark
  cases same mark
  obtain ⟨answer, _, run⟩ := returned run
  cases answer with
  | Break =>
    obtain ⟨_, _, run⟩ := returned run
    cases same run
    rfl
  | Continue =>
    obtain ⟨o, _, run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨_, step, run⟩ := returned run
      cases same run
      have kept := retire step
      exact kept
    | some _ => cases same run; rfl

theorem drop_keeps_decision : DropClaim := by
  intro PORTS x y slot q pkt run
  unfold scalar.switch.TransitionState.drop_arrival at run
  cases PORTS with
  | false => exact terminal run
  | true =>
  rw [ite_eq_left rfl] at run
  obtain ⟨flag, _, run⟩ := returned run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  split at run
  case isFalse => exact terminal run
  obtain ⟨⟨ss, put⟩, _, run⟩ := returned run
  obtain ⟨⟨port, replace⟩, _, run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · have kept := terminal run; exact kept
  split at run <;> try (have kept := terminal run; exact kept)
  -- A SACK port retires its option record first.
  obtain ⟨⟨o, table⟩, _, run⟩ := returned run
  obtain ⟨_, _, run⟩ := returned run
  obtain ⟨answer, _, run⟩ := returned run
  cases answer with
  | Continue => have kept := terminal run; exact kept
  | Break =>
    obtain ⟨_, _, run⟩ := returned run
    cases same run
    rfl

end DispatchProof.OnSpec.Adaptive
