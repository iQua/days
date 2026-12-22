import Proof.Dispatch.Started

/-! # A loop of the validator over a table

A loop that extracts returns `Ok` only if its body accepted each entry of the table, in order.
`Runs step l a b` says it for the states that the body passes on. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result

/-- `step` accepted each entry of a list in order, from the state `a` to the state `b`. -/
inductive Runs {X S : Type} (step : X → S → S → Prop) : List X → S → S → Prop
  | nil (s : S) : Runs step [] s s
  | cons {x : X} {xs : List X} {s t u : S} (here : step x s t) (rest : Runs step xs t u) : Runs step (x :: xs) s u

/-- One entry of an accepted table, with the runs before and after it. -/
theorem Runs.each {X S : Type} {step : X → S → S → Prop} {l : List X} {a b : S} (runs : Runs step l a b) :
    ∀ x ∈ l, ∃ s t before after, Runs step before a s ∧ step x s t ∧ Runs step after t b := by
  induction runs with
  | nil => simp
  | cons here rest ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, _, [], _, .nil _, here, rest⟩
    · obtain ⟨s, t, before, after, one, two, three⟩ := ih x mem
      exact ⟨s, t, _ :: before, after, .cons here one, two, three⟩

/-- What holds from each state to the next holds from the first to the last. -/
theorem Runs.along {X S : Type} {step : X → S → S → Prop} {l : List X} {a b : S} (runs : Runs step l a b)
    {later : S → S → Prop} (refl : ∀ s, later s s) (trans : ∀ {s t u}, later s t → later t u → later s u)
    (each : ∀ x s t, step x s t → later s t) : later a b := by
  induction runs with
  | nil => exact refl _
  | cons here _ ih => exact trans (each _ _ _ here) ih

theorem Runs.imp {X S : Type} {step step' : X → S → S → Prop} {l : List X} {a b : S} (runs : Runs step l a b)
    (each : ∀ x s t, step x s t → step' x s t) : Runs step' l a b := by
  induction runs with
  | nil => exact .nil _
  | cons here _ ih => exact .cons (each _ _ _ here) ih

/-- **Loops inside loops.** What each entry adds to a list, in order. -/
theorem Runs.flat {X Y S : Type} {step : X → S → S → Prop} {l : List X} {a b : S} (runs : Runs step l a b)
    {P : List Y → S → S → Prop} (nil : ∀ s, P [] s s) (append : ∀ {xs ys s t u}, P xs s t → P ys t u → P (xs ++ ys) s u)
    (f : X → List Y) (each : ∀ x s t, x ∈ l → step x s t → P (f x) s t) : P (l.flatMap f) a b := by
  induction runs with
  | nil => exact nil _
  | cons here _ ih =>
    rw [List.flatMap_cons]
    exact append (each _ _ _ (by simp) here) (ih fun x s t mem => each x s t (by simp [mem]))

/-- **A loop that returns `Ok` accepted each entry.** `turn` is one turn of the loop: it ended, or
    it accepted the entry at `i` and went on. -/
theorem runs {X S R : Type} {step : X → S → S → Prop} {l : List X} {loop : S → Usize → Result (core.result.Result Unit R × S)} {b : S}
    (turn : ∀ s i, loop s i = ok (.Ok (), b) → (l.length ≤ i.val ∧ s = b) ∨
      ∃ x t j, l[i.val]? = some x ∧ step x s t ∧ i + 1#usize = ok j ∧ loop t j = ok (.Ok (), b)) :
    ∀ {s : S} {i : Usize}, loop s i = ok (.Ok (), b) → Runs step (l.drop i.val) s b := by
  suffices ∀ (n : Nat) {s : S} {i : Usize}, l.length - i.val = n → loop s i = ok (.Ok (), b) → Runs step (l.drop i.val) s b from by
    intro s i run; exact this _ rfl run
  intro n
  induction n with
  | zero =>
    intro s i gap run
    rcases turn s i run with ⟨past, rfl⟩ | ⟨x, t, j, at', _⟩
    · rw [List.drop_eq_nil_of_le past]; exact .nil _
    · have := (List.getElem?_eq_some_iff.mp at').1; omega
  | succ n ih =>
    intro s i gap run
    rcases turn s i run with ⟨past, rfl⟩ | ⟨x, t, j, at', here, add, run⟩
    · omega
    · have value := next add
      rw [drop_at at', ← value]
      exact .cons here (ih (by omega) run)

/-- An index below the length of a slice. -/
theorem below {α : Type} {s : Slice α} {i : Usize} : i < Slice.len s ↔ i.val < s.val.length := by
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]

theorem below_vec {α : Type} {v : alloc.vec.Vec α} {i : Usize} : i < alloc.vec.Vec.len v ↔ i.val < v.val.length := by
  simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]

end DispatchProof.Start
