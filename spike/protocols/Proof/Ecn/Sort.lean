import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.AqmEventLog

open private Array.qpartition.loop Array.qsort.sort from Init.Data.Array.QSort.Basic

namespace EcnProof

variable {α : Type} {n : Nat}

private theorem partition_loop (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (p : α) (xs : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi p xs i k ilo ik w).2.Perm xs := by
  rw [Array.qpartition.loop]
  split
  · split
    · exact (partition_loop lt lo hi hhi p _ _ _ _ _ _).trans (Vector.swap_perm _ _)
    · exact partition_loop lt lo hi hhi p _ _ _ _ _ _
  · exact Vector.swap_perm (by omega) hhi
termination_by hi - k
decreasing_by all_goals omega

private theorem conditional_swap {xs : Vector α n} {b : Bool} {i j : Nat}
    {hi : i < n} {hj : j < n} : (if b then xs.swap i j hi hj else xs).Perm xs := by
  split
  · exact Vector.swap_perm hi hj
  · exact Vector.Perm.refl _

private theorem partition_perm (lt : α → α → Bool) (xs : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition xs lt lo hi w hlo hhi).2.Perm xs := by
  unfold Array.qpartition
  refine (partition_loop lt lo hi hhi _ _ lo lo (Nat.le_refl _) (Nat.le_refl _) w).trans ?_
  exact conditional_swap.trans (conditional_swap.trans conditional_swap)

private theorem sort_perm (lt : α → α → Bool) (xs : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qsort.sort lt xs lo hi w hlo hhi).Perm xs := by
  rw [Array.qsort.sort]
  split
  · have perm := partition_perm lt xs lo hi w hlo hhi
    generalize Array.qpartition xs lt lo hi w hlo hhi = mid at perm ⊢
    rcases mid with ⟨⟨j, lower, upper⟩, ys⟩
    dsimp only at perm ⊢
    split
    · exact perm
    · exact (sort_perm lt _ _ _ _ _ _).trans ((sort_perm lt _ _ _ _ _ _).trans perm)
  · exact Vector.Perm.refl _
termination_by hi - lo
decreasing_by all_goals omega

theorem qsort_perm (lt : α → α → Bool) (xs : Array α) :
    (xs.qsort lt).toList.Perm xs.toList := by
  unfold Array.qsort
  split
  · exact List.Perm.refl _
  · exact (sort_perm lt xs.toVector _ _ _ _ _).toArray.toList

end EcnProof
