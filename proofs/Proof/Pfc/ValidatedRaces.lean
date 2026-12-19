import Proof.Pfc.ValidatedWakes

namespace PfcControl.Validated

/-- A lost runtime wake has a RESUME on the first lane and a PAUSE on
the second lane. Both endpoint occurrences are charged. -/
def usesLane (i : Nat) (pair : Nat × Nat) : Bool := pair.1 == i || pair.2 == i

private theorem sum_parts (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs <;> simp [*]
  omega

private theorem smaller (xs : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h _ (.head _)) (ih (fun i hi => h _ (.tail _ hi)))

private theorem one_term (xs : List Nat) (f : Nat → Nat) {i : Nat}
    (member : i ∈ xs) : f i ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at member
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have := ih later
      omega

private def chargeOutside (excluded i : Nat) (pair : Nat × Nat) : Bool :=
  i != excluded && usesLane i pair

private theorem count_outside (ps : List Nat) (excluded : Nat) (pairs : List (Nat × Nat))
    (endpoints : ∀ e ∈ pairs, e.1 ∈ ps ∧ e.2 ∈ ps ∧ e.1 ≠ e.2) :
    pairs.length ≤ (ps.map fun i => (pairs.filter (chargeOutside excluded i)).length).sum := by
  induction pairs with
  | nil => exact Nat.zero_le _
  | cons e tail ih =>
    obtain ⟨left, right, separate⟩ := endpoints e (.head _)
    let first (i : Nat) := if chargeOutside excluded i e then 1 else 0
    have paid : 1 ≤ (ps.map first).sum := by
      by_cases same : e.1 = excluded
      · have other : e.2 ≠ excluded := by omega
        simpa [first, chargeOutside, usesLane, other] using one_term ps first right
      · simpa [first, chargeOutside, usesLane, same] using one_term ps first left
    have rest := ih (fun p hp => endpoints p (.tail _ hp))
    have step : (fun i => ((e :: tail).filter (chargeOutside excluded i)).length) =
        fun i => first i + (tail.filter (chargeOutside excluded i)).length := by
      funext i
      cases taken : chargeOutside excluded i e <;> simp [first, taken, Nat.add_comm]
    rw [step, sum_parts, List.length_cons]
    omega

private def capacity (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

private theorem outside (xs : List Nat) (pairs : List (Nat × Nat))
    (endpoints : ∀ e ∈ pairs, e.1 < xs.length ∧ e.2 < xs.length ∧ e.1 ≠ e.2)
    (singleUse : ∀ i, i < xs.length → (pairs.filter (usesLane i)).length ≤ capacity xs i)
    (j : Nat) : pairs.length + capacity xs j ≤ xs.sum := by
  let ps := List.range xs.length
  let claims (i : Nat) := (pairs.filter (chargeOutside j i)).length
  let credit (i : Nat) := if i = j then capacity xs j else 0
  have all : ps.map (capacity xs) = xs := by
    apply List.ext_getElem
    · simp [ps]
    · intro i h k
      simp [ps, capacity, k]
  have paid : pairs.length ≤ (ps.map claims).sum := count_outside ps j pairs (by
    intro e member
    obtain ⟨a, b, c⟩ := endpoints _ member
    exact ⟨List.mem_range.mpr a, List.mem_range.mpr b, c⟩)
  have inLane : capacity xs j ≤ (ps.map credit).sum := by
    by_cases inside : j < xs.length
    · simpa [credit] using one_term ps credit (List.mem_range.mpr inside)
    · simp [capacity, List.getElem?_eq_none (Nat.le_of_not_lt inside)]
  have limit : (ps.map fun i => claims i + credit i).sum ≤ (ps.map (capacity xs)).sum := by
    apply smaller
    intro i mem
    by_cases same : i = j
    · subst i
      simp [claims, chargeOutside, credit]
    · have eq : chargeOutside j i = usesLane i := by funext pair; simp [chargeOutside, same]
      simpa [claims, eq, credit, same] using singleUse _ (List.mem_range.mp mem)
  rw [sum_parts, all] at limit
  omega

private theorem keep_max {n k : Nat} (xs : List Nat) (base : Nat)
    (start : n + base ≤ k) (each : ∀ x ∈ xs, n + x ≤ k) :
    n + xs.foldl max base ≤ k := by
  induction xs generalizing base with
  | nil => exact start
  | cons x tail ih =>
    have here := each x (.head _)
    exact ih (max base x) (by omega) (fun y hy => each y (.tail _ hy))

/-- Reserve for every imported RESUME, even a wasted one. For any
disjoint pairing of runtime races, at least one of the two frames lies
outside a lane attaining the maximum. This holds for any number of
lanes, including none, one or several tied for the maximum. -/
theorem race_bound (lanes : List LaneWork) (pairs : List (Nat × Nat)) (imported : Nat)
    (releases : imported ≤ (lanes.map fun l => (l.imported.filter (!·)).length).sum)
    (endpoints : ∀ e ∈ pairs, e.1 < lanes.length ∧ e.2 < lanes.length ∧ e.1 ≠ e.2)
    (singleUse : ∀ i, ∀ h : i < lanes.length,
      (pairs.filter (usesLane i)).length ≤ lanes[i].racers) :
    imported + pairs.length ≤ wakeups lanes := by
  let xs := lanes.map LaneWork.racers
  have fit : ∀ j, pairs.length + capacity xs j ≤ xs.sum := by
    intro j
    apply outside
    · simpa [xs] using endpoints
    · intro i inList
      have good : i < lanes.length := by simpa [xs] using inList
      simpa [capacity, xs, good] using singleUse i good
  have limit : pairs.length + xs.foldl max 0 ≤ xs.sum := by
    apply keep_max
    · have := fit 0
      omega
    · intro value member
      obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
      simpa [capacity, atIndex] using fit i
  unfold wakeups
  exact Nat.add_le_add releases (by change pairs.length ≤ xs.sum - xs.foldl max 0; omega)

end PfcControl.Validated
