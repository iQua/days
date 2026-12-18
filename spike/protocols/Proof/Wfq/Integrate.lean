import Proof.Wfq.Outer

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar

/-- Even if an active class has weight zero, strictly positive work
    passes its zero-cost departure without requesting a division. -/
theorem no_cost (ws : Weights) (fs : Finishes) (v service finish : Rat)
    (live : v < finish) (positive : 0 < service)
    (scan : wfq_advance_virtual_time_loop0_loop0 (start ws fs) v 0 none = ok (0, some finish)) :
    wfq_advance_virtual_time_loop0 ws v fs service =
      wfq_advance_virtual_time_loop0 ws finish fs service := by
  have noDiv : service < (finish - v) * ((0 : Nat) : Rat) → 0 < (0 : Nat) := by
    simp [not_lt.mpr positive.le]
  rw [busy ws fs v service finish 0 live noDiv scan]
  simp [not_lt.mpr positive.le, positive.ne']

theorem integrate_step (ws : Weights) (fs : Finishes) (v service finish : Rat) (weight : Nat)
    (live : v < finish) (positive : 0 < service ∨ 0 < weight)
    (scan : wfq_advance_virtual_time_loop0_loop0 (start ws fs) v 0 none = ok (weight, some finish)) :
    wfq_advance_virtual_time_loop0 ws v fs service =
      let cost := (finish - v) * (weight : Rat)
      if service ≤ cost then ok (v + service / (weight : Rat))
      else wfq_advance_virtual_time_loop0 ws finish fs (service - cost) := by
  cases weight with
  | zero =>
    have pos : 0 < service := positive.resolve_right (lt_irrefl _)
    simp [no_cost ws fs v service finish live pos scan, not_le.mpr pos]
  | succ w => exact busy_le ws fs v service finish _ live (Nat.succ_pos w) scan

/-- Traverse the sorted list. Rust rescans, removing tied departures
    together. The reference consumes each tie individually at zero cost. -/
theorem integrate (ws : Weights) (fs : Finishes) (v service : Rat) (xs : List Class)
    (order : xs.Pairwise (fun x y => x.1 ≤ y.1)) (future : Future ws fs v xs)
    (lower : ∀ x ∈ xs, v ≤ x.1)
    (progress : xs ≠ [] → 0 < service ∨ (0 < total xs ∧ ∀ x ∈ xs, v < x.1)) :
    wfq_advance_virtual_time_loop0 ws v fs service = ok (drain xs v service) := by
  induction xs generalizing v service with
  | nil =>
    have empty : active v (records ws fs) = [] := List.Perm.eq_nil future
    exact idle ws fs v service empty
  | cons x xs ih =>
    obtain ⟨f,w⟩ := x
    obtain ⟨least, ordered⟩ := List.pairwise_cons.mp order
    have le : v ≤ f := lower _ List.mem_cons_self
    have rest := future_tail ws fs v f w xs le future
    have either := progress (by simp)
    rcases le.eq_or_lt with eq | live
    · subst v
      have pos : 0 < service := either.resolve_right fun h =>
        (lt_irrefl f) (h.2 _ List.mem_cons_self)
      rw [drain]
      simp [not_le.mpr pos]
      exact ih f service ordered rest least (fun _ => .inl pos)
    · have scanned := scan_next ws fs v (f,w) xs live least future
      rw [integrate_step ws fs v service f _ live (either.imp_right And.left) scanned, drain]
      dsimp only
      split
      · rfl
      · rename_i exceeds
        exact ih _ _ ordered rest least (fun _ => .inl (sub_pos.mpr (lt_of_not_ge exceeds)))

theorem drain_zero (xs : List Class) (v : Rat) (lower : ∀ x ∈ xs, v ≤ x.1) :
    drain xs v 0 = v := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨f,w⟩ := x
    have h : v ≤ f := lower _ List.mem_cons_self
    have cost : 0 ≤ (f - v) * (total ((f,w) :: xs) : Rat) :=
      mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg _)
    simp [drain, cost]

end WfqProof
