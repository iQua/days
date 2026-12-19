import Proof.Seeded.Model

/-! Interval arithmetic of the weights: the remaining mass below an expert, the
chosen mass below it, and the cumulative start of its interval. -/

namespace SeededProof

open SeededSpec

theorem foldr_add (g : Nat → Nat) (l : List Nat) (a : Nat) :
    l.foldr (fun i acc => g i + acc) a = (l.map g).sum + a := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; omega

theorem massBelow_eq (ws ch : List Nat) (e : Nat) :
    massBelow ws ch e = (((List.range e).filter (· ∉ ch)).map (ws[·]!)).sum := by
  unfold massBelow
  rw [foldr_add (fun i => ws[i]!), Nat.add_zero]

/-- The chosen weight with index below `e`. -/
def chosenBelow (ws ch : List Nat) (e : Nat) : Nat :=
  (((List.range e).filter (· ∈ ch)).map (ws[·]!)).sum

theorem massBelow_succ (ws ch : List Nat) (e : Nat) :
    massBelow ws ch (e + 1) = massBelow ws ch e + if e ∈ ch then 0 else ws[e]! := by
  rw [massBelow_eq, massBelow_eq, List.range_succ, List.filter_append]
  by_cases h : e ∈ ch <;> simp [h]

theorem chosenBelow_succ (ws ch : List Nat) (e : Nat) :
    chosenBelow ws ch (e + 1) = chosenBelow ws ch e + if e ∈ ch then ws[e]! else 0 := by
  unfold chosenBelow
  rw [List.range_succ, List.filter_append]
  by_cases h : e ∈ ch <;> simp [h]

theorem massBelow_mono (ws ch : List Nat) {e e' : Nat} (h : e ≤ e') :
    massBelow ws ch e ≤ massBelow ws ch e' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [massBelow_succ]; omega

theorem massBelow_congr (ws : List Nat) {ch ch' : List Nat} (h : ∀ x, x ∈ ch ↔ x ∈ ch')
    (e : Nat) : massBelow ws ch e = massBelow ws ch' e := by
  simp only [massBelow_eq, h]

theorem pre_succ (ws : List Nat) {e : Nat} (h : e < ws.length) :
    pre ws (e + 1) = pre ws e + ws[e]! := by
  unfold pre
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem h]
  simp [h]

theorem pre_mono (ws : List Nat) {e e' : Nat} (h : e ≤ e') : pre ws e ≤ pre ws e' := by
  unfold pre
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]
  omega

theorem pre_le_sum (ws : List Nat) (e : Nat) : pre ws e ≤ ws.sum := by
  unfold pre
  conv => rhs; rw [← List.take_append_drop e ws]
  rw [List.sum_append]
  omega

/-- The start of an interval splits into remaining and chosen weight below it. -/
theorem pre_split (ws ch : List Nat) {e : Nat} (h : e ≤ ws.length) :
    pre ws e = massBelow ws ch e + chosenBelow ws ch e := by
  induction e with
  | zero => simp [pre, massBelow, chosenBelow]
  | succ e ih =>
    rw [pre_succ ws (by omega), ih (by omega), massBelow_succ, chosenBelow_succ]
    split <;> omega

theorem remaining_split (ws ch : List Nat) :
    ws.sum = remaining ws ch + chosenBelow ws ch ws.length := by
  have := pre_split ws ch (Nat.le_refl ws.length)
  simp only [pre, List.take_length] at this
  rw [remaining]
  exact this

/-- The chosen weight below `v` of a strictly increasing list is its prefix up to `v`. -/
theorem chosenBelow_take (ws cs : List Nat) (sorted : cs.Pairwise (· < ·)) (k v : Nat)
    (hk : k ≤ cs.length) (lo : ∀ i (h : i < k), cs[i]'(by omega) < v)
    (hi : ∀ i (h : i < cs.length), k ≤ i → v ≤ cs[i]) :
    chosenBelow ws cs v = ((cs.take k).map (ws[·]!)).sum := by
  unfold chosenBelow
  apply List.Perm.sum_eq
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _)
    ((sorted.imp Nat.ne_of_lt).nodup.sublist (List.take_sublist _ _))).mpr
  intro x
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hc
    have : i < k := by
      by_contra hn
      have := hi i hi' (by omega)
      omega
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  · intro hx
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hi'
    simp only [List.getElem_take]
    exact ⟨lo i (by omega), List.getElem_mem _⟩

/-- The expert whose remaining interval holds `u`. -/
def Holds (ws ch : List Nat) (u e : Nat) : Prop :=
  e ∉ ch ∧ massBelow ws ch e ≤ u ∧ u < massBelow ws ch e + ws[e]!

theorem holds_unique {ws ch : List Nat} {u e e' : Nat} (h : Holds ws ch u e)
    (h' : Holds ws ch u e') : e = e' := by
  by_contra ne
  have a := h.2.1
  have b := h.2.2
  have c := h'.2.1
  have d := h'.2.2
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := massBelow_mono ws ch (Nat.succ_le_of_lt lt)
    rw [massBelow_succ, if_neg h.1] at this
    omega
  · have := massBelow_mono ws ch (Nat.succ_le_of_lt lt)
    rw [massBelow_succ, if_neg h'.1] at this
    omega

theorem holds_exists {ws ch : List Nat} {u : Nat} (h : u < remaining ws ch) :
    ∃ e, e < ws.length ∧ Holds ws ch u e := by
  have ex : ∃ e, u < massBelow ws ch (e + 1) := by
    cases hm : ws.length with
    | zero => simp [remaining, hm, massBelow] at h
    | succ m => exact ⟨m, by rw [remaining, hm] at h; exact h⟩
  classical
  let e := Nat.find ex
  have he : u < massBelow ws ch (e + 1) := Nat.find_spec ex
  have below : massBelow ws ch e ≤ u := by
    cases hz : e with
    | zero => simp [massBelow]
    | succ d =>
      have := Nat.find_min ex (show d < e by omega)
      omega
  have notin : e ∉ ch := by
    intro hc
    rw [massBelow_succ, if_pos hc] at he
    omega
  refine ⟨e, ?_, notin, below, ?_⟩
  · by_contra hn
    have := massBelow_mono ws ch (show ws.length ≤ e + 1 by omega)
    have h2 := massBelow_mono ws ch (show ws.length ≤ e by omega)
    rw [remaining] at h
    -- every index from the length on adds no weight
    have flat : massBelow ws ch (e + 1) = massBelow ws ch e := by
      rw [massBelow_succ]
      split
      · rfl
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (show ws.length ≤ e by omega)]
    omega
  · rw [massBelow_succ, if_neg notin] at he
    exact he

theorem pick_eq {ws ch : List Nat} {u e : Nat} (lt : e < ws.length) (h : Holds ws ch u e) :
    pick ws ch u = some e := by
  unfold pick
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨?_, e, by simp [lt], by simp, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · intro j hj
    simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_contra hn
    simp only [not_or, Classical.not_not] at hn
    have := holds_unique ⟨hn.1.1, hn.1.2, hn.2⟩ h
    omega

end SeededProof
