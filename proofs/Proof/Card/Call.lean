import Aeneas

/-! How to read a call of a translated Rust function that has returned. -/

namespace CardProof

open Aeneas Aeneas.Std Result

/-- A sequence of two calls has returned, so both have. -/
theorem ran {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : Aeneas.Std.bind m f = ok r) :
    ∃ x, m = ok x ∧ f x = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis => simp at h
  | div => simp at h

theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- A subtraction that has not failed. -/
theorem less {x y z : U64} (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have h' := UScalar.sub_equiv x y
  simp [h] at h'
  omega

/-- An addition that has not failed. -/
theorem more {x y z : U64} (h : x + y = ok z) : z.val = x.val + y.val := by
  have h' := UScalar.add_equiv x y
  simp [h] at h'
  exact h'.2.1

/-- The `?` of Rust, on a result that is an error or a value. -/
theorem passed {α β E : Type} {x : core.result.Result α E}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β} {r : β}
    (h : Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch x) f = ok r) :
    (∃ v, x = .Ok v ∧ f (.Continue v) = ok r) ∨ ∃ e, x = .Err e ∧ f (.Break (.Err e)) = ok r := by
  cases x with
  | Ok v => exact .inl ⟨v, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩
  | Err e => exact .inr ⟨e, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using h⟩

/-- `pass h as v` is for a call that has returned without an error and that goes on with `?`: the value is `v`. -/
macro "pass " h:ident " as " v:ident : tactic => `(tactic|
  (have both := CardProof.passed $h
   clear $h
   rcases both with ⟨$v, equal, $h⟩ | ⟨e, equal, $h⟩
   rotate_left
   · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident
   try subst equal
   try dsimp only at $h:ident))

theorem checked_add_spec {x y z : U64} (h : U64.checked_add x y = some z) : z.val = x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  rw [h] at this
  exact this.2.1

/-- `x.checked_add(y).ok_or(e)?` -/
theorem added {β E : Type} {x y : U64} {e : E}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) U64 → Result β} {r : β}
    (h : Aeneas.Std.bind (lift (U64.checked_add x y)) (fun o => Aeneas.Std.bind (core.option.Option.ok_or o e)
      (fun q => Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch q) f)) = ok r) :
    (∃ v, v.val = x.val + y.val ∧ f (.Continue v) = ok r) ∨ f (.Break (.Err e)) = ok r := by
  cases sum : U64.checked_add x y with
  | none => exact .inr (by simpa [lift, sum, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] using h)
  | some v =>
    exact .inl ⟨v, checked_add_spec sum,
      by simpa [lift, sum, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] using h⟩

/-- `sum h as v eq` is for a call that has returned without an error and that goes on with a checked sum: the value is `v`. -/
macro "sum " h:ident " as " v:ident eq:ident : tactic => `(tactic|
  (have both := CardProof.added $h
   clear $h
   rcases both with ⟨$v, $eq, $h⟩ | $h
   rotate_left
   · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident
   try dsimp only at $h:ident))

end CardProof
