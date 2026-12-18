import Aeneas

namespace Protocols

open Aeneas Aeneas.Std Result

/-- Read an Aeneas weakest-precondition proof as an equation for the actual return. -/
theorem success {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis => simp at h
  | div => simp at h

end Protocols
