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

/-- Any two word-sized natural numbers have a double-word product. -/
theorem mul_fits {x y : Nat} (hx : x ≤ U64.max) (hy : y ≤ U64.max) :
    x * y ≤ U128.max :=
  (Nat.mul_le_mul hx hy).trans (by rw [U64.max_eq, U128.max_eq]; decide)

theorem wide_product (a b : U64) :
    ∃ p, core.convert.num.FromU128U64.from a * core.convert.num.FromU128U64.from b = ok p ∧ p.val = a.val * b.val := by
  have h : (core.convert.num.FromU128U64.from a).val * (core.convert.num.FromU128U64.from b).val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
    apply mul_fits <;> rw [U64.max_eq] <;> apply U64.le_max
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec h)
  rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq] at pv
  exact ⟨p, hp, pv⟩

end Protocols
