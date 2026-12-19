module

public import Mathlib.Data.Nat.Find
public import Proof.Shortest.Bounds
import all Proof.Shortest.Spec

public section

namespace ShortestSpec

variable {g : Graph} {s t goal cost : Nat}

private theorem Walk.extend {u v : Nat} {path : List Nat}
    (walk : Walk g s u path) (edge : g.Edge u v) (valid : v < g.size) :
    Walk g s v (path ++ [v]) := by
  induction walk with
  | single start => exact .step start edge (.single valid)
  | step start link _ ih => exact .step start link (ih edge)

/-- Cap the cost at the requested lower bound. Every vertex has the cap
as a candidate, even when no walk from the source reaches it. -/
theorem labels_of_lower_bound
    (lower : ∀ path, Walk g s t path → goal ≤ (path.length - 1) * cost)
    (hs : s < g.size) (bounded : ∀ a b, g.Edge a b → a < g.size ∧ b < g.size) :
    ∃ label, Labels g s t goal cost label ∧ ∀ v, label v ≤ goal := by
  classical
  let candidate (v n : Nat) := n = goal ∨
    ∃ path, Walk g s v path ∧ (path.length - 1) * cost = n
  have existsCost (v : Nat) : ∃ n, candidate v n := ⟨goal, .inl rfl⟩
  let label (v : Nat) := Nat.find (existsCost v)
  have attained (v : Nat) : candidate v (label v) := Nat.find_spec (existsCost v)
  have least (v n : Nat) (h : candidate v n) : label v ≤ n := Nat.find_min' (existsCost v) h
  have cap (v : Nat) : label v ≤ goal := least v goal (.inl rfl)
  refine ⟨label, ⟨?_, ?_, ?_⟩, cap⟩
  · exact Nat.eq_zero_of_le_zero (least s 0 (.inr ⟨[s], .single hs, by simp⟩))
  · apply Nat.le_antisymm (cap t)
    rcases attained t with eq | ⟨path, walk, eq⟩
    · rw [eq]
    · rw [← eq]
      exact lower path walk
  · intro u v edge
    rcases attained u with eq | ⟨path, walk, eq⟩
    · rw [eq]
      exact Nat.le_trans (cap v) (Nat.le_add_right goal cost)
    · apply least v
      refine .inr ⟨path ++ [v], walk.extend edge (bounded u v edge).2, ?_⟩
      have pos := List.length_pos_iff.mpr walk.nonempty
      have len : (path.length - 1).succ = path.length := by omega
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, ← eq, ← Nat.succ_mul, len]

theorem Minimum.labels {d : Nat} (h : Minimum g s t d) (hs : s < g.size)
    (bounded : ∀ a b, g.Edge a b → a < g.size ∧ b < g.size) :
    ∃ label, Labels g s t d 1 label ∧ ∀ v, label v ≤ d :=
  labels_of_lower_bound (fun p walk => by simpa only [Nat.mul_one] using h p walk) hs bounded

theorem Disconnected.labels (h : Disconnected g s t) (hs : s < g.size)
    (bounded : ∀ a b, g.Edge a b → a < g.size ∧ b < g.size) :
    ∃ label, Labels g s t 1 0 label ∧ ∀ v, label v ≤ 1 :=
  labels_of_lower_bound (fun p walk => (h p walk).elim) hs bounded

end ShortestSpec
