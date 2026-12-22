import Proof.Dispatch.Sizes

/-! # Two calls of the same function, with and without a trace

`Partnered m m' P` says that each result of `m` has a partner among the results of `m'`. The
tactic `alike` walks through two calls that differ only in the word `full` (the request for a
trace) and leaves one goal for each pair of results. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime

/-- **Each result of `m` has a partner in `m'`.** -/
def Partnered {α β : Type} (m : Result α) (m' : Result β) (P : α → β → Prop) : Prop :=
  ∀ v, m = ok v → ∃ v', m' = ok v' ∧ P v v'

namespace Partnered
variable {α β γ δ : Type} {P : α → β → Prop}

theorem pure {v : α} {v' : β} (h : P v v') : Partnered (ok v) (ok v') P := fun _ eq =>
  ⟨v', rfl, Completion.same eq ▸ h⟩

theorem fail {e : Error} {m' : Result β} : Partnered (fail e : Result α) m' P := fun _ eq => by simp at eq

/-- Both calls take the same step. -/
theorem same {m : Result γ} {k : γ → Result α} {k' : γ → Result β} (h : ∀ v, m = ok v → Partnered (k v) (k' v) P) :
    Partnered (m >>= k) (m >>= k') P := fun _ eq => by
  obtain ⟨a, one, two⟩ := Completion.bound eq
  obtain ⟨v', run, h⟩ := h a one _ two
  exact ⟨v', by rw [one, bind_tc_ok]; exact run, h⟩

/-- The steps differ, and `Q` says what they have in common. -/
theorem bind {Q : γ → δ → Prop} {m : Result γ} {m' : Result δ} {k : γ → Result α} {k' : δ → Result β}
    (first : Partnered m m' Q) (h : ∀ v v', Q v v' → Partnered (k v) (k' v') P) : Partnered (m >>= k) (m' >>= k') P := fun _ eq => by
  obtain ⟨a, one, two⟩ := Completion.bound eq
  obtain ⟨a', one', q⟩ := first a one
  obtain ⟨v', run, h⟩ := h a a' q _ two
  exact ⟨v', by rw [one', bind_tc_ok]; exact run, h⟩

/-- Only the first call takes this step. -/
theorem skip {m : Result γ} {k : γ → Result α} {m' : Result β} (h : ∀ v, m = ok v → Partnered (k v) m' P) :
    Partnered (m >>= k) m' P := fun _ eq => by
  obtain ⟨a, one, two⟩ := Completion.bound eq
  exact h a one _ two

/-- Only the first call takes this step, which makes a record `c` and returns the values `a` and
    `b` that the second call has already. -/
theorem noted {ε : Type} {m : Result (γ × δ × ε)} {k : γ × δ × ε → Result α} {m' : Result β} {a : γ} {b : δ}
    (first : Sizes.Holds m fun v => v.1 = a ∧ v.2.1 = b) (h : ∀ c, Partnered (k (a, b, c)) m' P) :
    Partnered (m >>= k) m' P := skip fun v eq => by
  obtain ⟨x, y, c⟩ := v
  obtain ⟨rfl, rfl⟩ := first _ eq
  exact h c

theorem noted' {m : Result (γ × δ)} {k : γ × δ → Result α} {m' : Result β} {a : γ}
    (first : Sizes.Holds m fun v => v.1 = a) (h : ∀ c, Partnered (k (a, c)) m' P) : Partnered (m >>= k) m' P :=
  skip fun v eq => by
    obtain ⟨x, c⟩ := v
    obtain rfl := first _ eq
    exact h c

theorem pair {f : γ → δ → Result α} {f' : γ → δ → Result β} {x : γ × δ} (h : Partnered (f x.1 x.2) (f' x.1 x.2) P) :
    Partnered (uncurry f x) (uncurry f' x) P := h

theorem pair' {f : γ → δ → Result α} {x : γ × δ} {m' : Result β} (h : Partnered (f x.1 x.2) m' P) :
    Partnered (uncurry f x) m' P := h

theorem choice {c : Prop} [Decidable c] {m n : Result α} {m' n' : Result β} (yes : c → Partnered m m' P)
    (no : ¬c → Partnered n n' P) : Partnered (if c then m else n) (if c then m' else n') P := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact yes h
  · rw [ite_eq_right h, ite_eq_right h]; exact no h

/-- The second call asks for no trace. -/
theorem silent {c : Prop} [Decidable c] {m n : Result α} {m' n' : Result β} (yes : c → Partnered m n' P)
    (no : ¬c → Partnered n n' P) : Partnered (if c then m else n) (if (false : Bool) = true then m' else n') P := by
  have off : (if (false : Bool) = true then m' else n') = n' := rfl
  rw [off]
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

/-- A refused step returns an error in both calls. -/
theorem back {T E F : Type} {from' : core.convert.From F E} {r : core.result.Result Never E}
    {k : core.result.Result T F → Result α} {k' : core.result.Result T F → Result β}
    (h : ∀ e, Partnered (k (.Err e)) (k' (.Err e)) P) :
    Partnered (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T from' r >>= k)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T from' r >>= k') P := by
  refine same fun v eq => ?_
  have err := Sizes.Holds.back' (T := T) (from' := from') (r := r) (P := fun v => ∃ e, v = .Err e) (fun e => ⟨e, rfl⟩) v eq
  obtain ⟨e, rfl⟩ := err
  exact h e

end Partnered

/-- Walks through two calls that differ only in the request for a trace. -/
macro "alike" : tactic => `(tactic| repeat' first
  | refine Partnered.pure ?_
  | exact Partnered.fail
  | refine Partnered.back fun _ => ?_
  | refine Partnered.same fun _ _ => ?_
  | refine Partnered.pair ?_
  | refine Partnered.choice (fun _ => ?_) (fun _ => ?_)
  | refine Partnered.silent (fun _ => ?_) (fun _ => ?_)
  | refine Partnered.skip fun _ _ => ?_
  | refine Partnered.pair' ?_
  | split)

end DispatchProof.HostArm
