import Aeneas
import Proof.Wfq.Spec

/-! Relate LeanGuard’s sorted fluid departures to a sequence of minimum
    scans. Adapted from the WFQ spike on proof/protocols. -/

namespace WfqProof
open LeanGuard.Days.Semantics

abbrev Class := Rat × Nat

def active (v : Rat) (xs : List Class) : List Class :=
  xs.filter fun x => v < x.1

def total (xs : List Class) : Nat := (xs.map Prod.snd).sum

def sorted (xs : List Class) := xs.mergeSort fun x y => x.1 ≤ y.1

def work (rate elapsed : Nat) : Rat := ((elapsed * rate : Nat) : Rat) / 1_000_000_000

/-- Read the sorted fluid departures one at a time. A departure removes
    its weight from the next sum, including ties at the same finish. -/
def drain : List Class → Rat → Rat → Rat
  | [], v, _ => v
  | (f, w) :: xs, v, service =>
    let weight := (total ((f, w) :: xs) : Rat)
    let cost := (f - v) * weight
    if service ≤ cost then v + service / weight
    else drain xs f (service - cost)

theorem total_cons (x : Class) (xs : List Class) : total (x :: xs) = x.2 + total xs := by
  simp [total]

theorem total_perm {xs ys : List Class} (p : xs.Perm ys) : total xs = total ys := by
  exact (p.map Prod.snd).sum_eq

theorem sorted_perm (xs : List Class) : (sorted xs).Perm xs := by
  exact List.mergeSort_perm _ _

theorem sorted_pairwise (xs : List Class) :
    (sorted xs).Pairwise (fun x y => x.1 ≤ y.1) := by
  simp only [sorted]
  have trans : ∀ (a b c : Class), decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true →
      decide (a.1 ≤ c.1) = true := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have connected : ∀ a b : Class, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun a b : Class => decide (a.1 ≤ b.1)) trans connected xs

private theorem weight_fold (xs : List Class) (initial : Rat) :
    xs.foldl (fun s x => s + (x.2 : Rat)) initial = initial + (total xs : Rat) := by
  induction xs generalizing initial with
  | nil => simp [total]
  | cons x xs ih => simp [ih, total_cons, add_assoc]

private abbrev Cursor := Option Rat × Rat × Rat × Rat

private def step (x : Class) (s : Cursor) : Id (ForInStep Cursor) :=
  let f := x.1
  let w := x.2
  let total := s.2.1
  let work := s.2.2.1
  let v := s.2.2.2
  let cost := (f - v) * total
  if work ≤ cost then pure (.done (some (v + work / total), total, work, v))
  else pure (.yield (none, total - w, work - cost, f))

private def clock (next : Id Cursor) : Rat := Id.run do
  let s ← next
  match s.1 with
  | some r => pure r
  | none => pure s.2.2.2

private theorem process (xs : List Class) (v service : Rat) :
    clock (forIn (m := Id) xs (none, (total xs : Rat), service, v) step) = drain xs v service := by
  induction xs generalizing v service with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f,w⟩ := x
    rw [List.forIn_cons, drain]
    simp only [step, total_cons, Nat.cast_add]
    split
    · rfl
    · rw [add_sub_cancel_left]
      exact ih _ _

theorem reference_advance (rate : Nat) (weights : List Nat) (s : Wfq.State) (time : Nat) :
    Wfq.advance rate weights s time =
      drain (sorted (active s.virtualTime (s.finishTimes.zip weights))) s.virtualTime
        (work rate (time - s.lastUpdatedNs)) := by
  let xs := active s.virtualTime (s.finishTimes.zip weights)
  rw [← process, total_perm (sorted_perm xs)]
  unfold clock step
  simp only [Wfq.advance, weight_fold, zero_add, xs, sorted, active, work]
  congr 2
  funext cursor
  cases h : cursor.1 <;> rfl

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
