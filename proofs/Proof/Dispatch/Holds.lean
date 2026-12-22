import Proof.Dispatch.Completion

/-! # Facts from the success of a shipped call

`Holds run P` says that whatever the call returns satisfies `P`. The rules take a
call apart at its binds, and `unwind` applies them all. A loop goes by
`fixpoint_induct`, with `Holds.call` for its admissibility. -/

namespace DispatchProof.Sizes

open Aeneas Aeneas.Std Result RustTime

/-- Whatever a call returns satisfies `P`. -/
def Holds {α : Type} (run : Result α) (P : α → Prop) : Prop := ∀ a, run = ok a → P a

section Admissible
unseal Result
private theorem returns {β : Type} (P : β → Prop) :
    Lean.Order.admissible fun m : Result β => Holds m P := by
  intro c chain ih b eq
  exact ih _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem chain eq) b rfl
end Admissible

section Rules

variable {α β γ : Type} {P : β → Prop}

theorem Holds.pure {b : β} (h : P b) : Holds (ok b) P := fun _ eq => Completion.same eq ▸ h

theorem Holds.fail {e : Error} : Holds (fail e : Result β) P := fun _ eq => by simp at eq

theorem Holds.bind {m : Result α} {f : α → Result β} (h : ∀ a, m = ok a → Holds (f a) P) :
    Holds (m >>= f) P := fun _ eq => by
  obtain ⟨a, one, two⟩ := Completion.bound eq
  exact h a one _ two

theorem Holds.pair {f : α → γ → Result β} {x : α × γ} (h : Holds (f x.1 x.2) P) :
    Holds (uncurry f x) P := h

/-- A refused call returns an error. -/
theorem Holds.back {T E F : Type} {from' : core.convert.From F E} {r : core.result.Result Never E}
    {f : core.result.Result T F → Result β} (h : ∀ e, Holds (f (.Err e)) P) :
    Holds (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T from' r >>= f) P :=
  Holds.bind fun a eq => by
    cases r with
    | Ok x => cases x
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eq
      obtain ⟨v, _, eq⟩ := Completion.bound eq
      exact Completion.same eq ▸ h v

theorem Holds.back' {T E F : Type} {from' : core.convert.From F E} {r : core.result.Result Never E}
    {P : core.result.Result T F → Prop} (h : ∀ e, P (.Err e)) :
    Holds (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T from' r) P := by
  intro a eq
  cases r with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at eq
    obtain ⟨v, _, eq⟩ := Completion.bound eq
    exact Completion.same eq ▸ h v

theorem Holds.call {δ : Type} (x : δ) : Lean.Order.admissible fun f : δ → Result β => Holds (f x) P :=
  Lean.Order.admissible_apply (fun _ m => Holds m P) x (returns P)

end Rules

/-- Follow every path of a call to what it returns. -/
macro "unwind" : tactic => `(tactic| repeat' first
  | refine Holds.back fun _ => ?_
  | refine Holds.back' fun _ => ?_
  | refine Holds.bind fun _ _ => ?_
  | refine Holds.pair ?_
  | exact Holds.fail
  | refine Holds.pure ?_
  | split)

end DispatchProof.Sizes
