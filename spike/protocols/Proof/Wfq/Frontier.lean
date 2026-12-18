import Proof.Wfq.Scan

namespace WfqProof
open Aeneas.Std Result RustWfq.scalar

abbrev Weights := alloc.vec.Vec U64
abbrev Finishes := alloc.vec.Vec Rat

def records (weights : Weights) (finishes : Finishes) : List Class :=
  finishes.val.zip (weights.val.map UScalar.val)

def start (weights : Weights) (finishes : Finishes) : Zip :=
  ⟨⟨alloc.vec.Vec.deref finishes, 0⟩, ⟨alloc.vec.Vec.deref weights, 0⟩⟩

theorem scan_start (ws : Weights) (fs : Finishes) (v : Rat) :
    wfq_advance_virtual_time_loop0_loop0 (start ws fs) v 0 none =
      ok (total (active v (records ws fs)), first (active v (records ws fs))) := by
  rw [scan]
  simp [pairs, remaining, start, alloc.vec.Vec.deref, records, least]

theorem active_after {f v : Rat} (le : v ≤ f) (xs : List Class) :
    active f (active v xs) = active f xs := by
  unfold active
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases h : f < x.1
  · simp [h, le.trans_lt h]
  · simp [h]

theorem active_strict (v : Rat) (xs : List Class) :
    ∀ x ∈ active v xs, v < x.1 := by
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem first_of_perm {x : Class} {xs ys : List Class}
    (p : ys.Perm (x :: xs)) (least : ∀ y ∈ xs, x.1 ≤ y.1) :
    first ys = some x.1 := by
  apply List.min?_eq_some_iff.mpr
  refine ⟨List.mem_map.mpr ⟨x, p.mem_iff.mpr List.mem_cons_self, rfl⟩, ?_⟩
  intro f mem
  obtain ⟨y, found, rfl⟩ := List.mem_map.mp mem
  rcases List.mem_cons.mp (p.mem_iff.mp found) with rfl | tail
  · exact le_rfl
  · exact least y tail

/-- The Lean traversal still visits classes tied at the current virtual
    time. Rust drops all of them in one scan. Compare only future work. -/
def Future (ws : Weights) (fs : Finishes) (v : Rat) (xs : List Class) : Prop :=
  (active v (records ws fs)).Perm (active v xs)

theorem future_sorted (ws : Weights) (fs : Finishes) (v : Rat) :
    Future ws fs v (sorted (active v (records ws fs))) := by
  have perm := (sorted_perm (active v (records ws fs))).symm
  have result : (active v (active v (records ws fs))).Perm
      (active v (sorted (active v (records ws fs)))) := perm.filter _
  rwa [active_after le_rfl] at result

theorem future_tail (ws : Weights) (fs : Finishes) (v f : Rat) (w : Nat) (xs : List Class)
    (le : v ≤ f) (p : Future ws fs v ((f,w) :: xs)) :
    Future ws fs f xs := by
  have result : (active f (active v (records ws fs))).Perm (active f (active v ((f,w) :: xs))) :=
    List.Perm.filter _ p
  rw [active_after le, active_after le] at result
  simpa [Future, active] using result

theorem scan_next (ws : Weights) (fs : Finishes) (v : Rat) (x : Class) (xs : List Class)
    (live : v < x.1) (least : ∀ y ∈ xs, x.1 ≤ y.1) (p : Future ws fs v (x :: xs)) :
    wfq_advance_virtual_time_loop0_loop0 (start ws fs) v 0 none =
      ok (total (x :: xs), some x.1) := by
  unfold Future at p
  have allLive : active v (x :: xs) = x :: xs := by
    apply List.filter_eq_self.mpr
    intro y hy
    apply decide_eq_true
    rcases List.mem_cons.mp hy with rfl | mem
    · exact live
    · exact live.trans_le (least y mem)
  rw [allLive] at p
  rw [scan_start, total_perm p, first_of_perm p least]

end WfqProof
