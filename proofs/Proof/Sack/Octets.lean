import Proof.Sack.Spec
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.SplitIfs

/-!
# TCP with SACK: ranges and single octets

RFC 6675 §4 counts single octets, and `Spec.lean` works with ranges. Nothing depends on this file.

* `pipe_by_octets`: on ascending ranges, `pipe` is the count over single octets of SetPipe ().
* `lost_on_hole`: IsLost has one value for all octets of a hole.
* `mark_separate`, `mark_octets`: marking a block keeps the ranges separate and ascending, and adds exactly its octets.
-/

namespace SackSpec

/-- The ranges lie in `[a, nxt)`, are not empty and ascend. -/
def Ascending (nxt : ℕ) : ℕ → List Range → Prop
  | a, [] => a ≤ nxt
  | a, r :: rs => a ≤ r.1 ∧ r.1 < r.2 ∧ Ascending nxt r.2 rs

def isSacked (rs : List Range) (s : ℕ) : Prop := ∃ r ∈ rs, r.1 ≤ s ∧ s < r.2

instance (rs : List Range) (s : ℕ) : Decidable (isSacked rs s) := by unfold isSacked; infer_instance

theorem Ascending.le {nxt : ℕ} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a rs → a ≤ nxt
  | [], _, h => h
  | _ :: _, _, h => h.1.trans (h.2.1.le.trans h.2.2.le)

theorem Ascending.lower {nxt : ℕ} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a rs → ∀ r ∈ rs, a ≤ r.1 ∧ r.1 < r.2
  | r :: rs, a, h, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h.1, h.2.1⟩
    · have := h.2.2.lower q hq
      exact ⟨h.1.trans (h.2.1.le.trans this.1), this.2⟩

/-- A hole lies on one side of each range. -/
theorem hole_apart {nxt : ℕ} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a rs → ∀ h ∈ holes nxt a rs,
    a ≤ h.1 ∧ ∀ r ∈ rs, r.2 ≤ h.1 ∨ h.2 ≤ r.1
  | [], a, _, h, hh => by
    unfold holes at hh
    split_ifs at hh
    · rw [List.mem_singleton.mp hh]; simp
    · simp at hh
  | r :: rs, a, asc, h, hh => by
    have tail : ∀ h ∈ holes nxt r.2 rs, a ≤ h.1 ∧ ∀ q ∈ r :: rs, q.2 ≤ h.1 ∨ h.2 ≤ q.1 := fun h hh => by
      have := hole_apart asc.2.2 h hh
      refine ⟨asc.1.trans (asc.2.1.le.trans this.1), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl this.1
      · exact this.2 q hq
    unfold holes at hh
    split_ifs at hh with lt
    · rcases List.mem_cons.mp hh with rfl | hh
      · refine ⟨le_rfl, fun q hq => .inr ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact asc.2.1.le.trans (asc.2.2.lower q hq).1
      · exact tail h hh
    · exact tail h hh

/-- **IsLost has one value for all octets of a hole.** -/
theorem lost_on_hole {nxt a smss : ℕ} {rs : List Range} (asc : Ascending nxt a rs) {h : Range}
    (hh : h ∈ holes nxt a rs) {s : ℕ} (low : h.1 ≤ s) (high : s < h.2) :
    isLost smss rs s = isLost smss rs h.1 := by
  have side := (hole_apart asc h hh).2
  have pos := asc.lower
  have same : rs.filter (fun r => decide (s + 1 < r.2)) = rs.filter (fun r => decide (h.1 + 1 < r.2)) := by
    apply List.filter_congr
    intro r hr
    have := side r hr
    have := (pos r hr).2
    simp only [decide_eq_decide]
    omega
  have sizes : (rs.filter (fun r => decide (h.1 + 1 < r.2))).map (fun r => r.2 - max r.1 (s + 1)) =
      (rs.filter (fun r => decide (h.1 + 1 < r.2))).map (fun r => r.2 - max r.1 (h.1 + 1)) := by
    apply List.map_congr_left
    intro r hr
    have := side r (List.mem_of_mem_filter hr)
    have : h.1 + 1 < r.2 := by simpa using (List.mem_filter.mp hr).2
    omega
  simp only [isLost, same, sizes]

/-- A sum over the octets that are not SACKed, hole by hole. -/
theorem sum_holes (g : ℕ → ℕ) {nxt : ℕ} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a rs →
    ((holes nxt a rs).map fun h => ∑ s ∈ Finset.Ico h.1 h.2, g s).sum =
      ∑ s ∈ Finset.Ico a nxt, if isSacked rs s then 0 else g s
  | [], a, asc => by
    have : ∀ s, ¬ isSacked [] s := by simp [isSacked]
    unfold holes
    split_ifs with lt
    · simp [this]
    · simp [Finset.Ico_eq_empty_of_le (not_lt.mp lt)]
  | r :: rs, a, asc => by
    have ih := sum_holes g asc.2.2
    have e1 : ∑ s ∈ Finset.Ico a r.1, (if isSacked (r :: rs) s then 0 else g s) = ∑ s ∈ Finset.Ico a r.1, g s := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [ite_eq_right]
      rintro ⟨q, hq, l, _⟩
      have := (Finset.mem_Ico.mp hs).2
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := (asc.2.2.lower q hq).1
        have := asc.2.1
        omega
    have e2 : ∑ s ∈ Finset.Ico r.1 r.2, (if isSacked (r :: rs) s then 0 else g s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rw [ite_eq_left ⟨r, List.mem_cons_self, Finset.mem_Ico.mp hs⟩]
    have e3 : ∑ s ∈ Finset.Ico r.2 nxt, (if isSacked (r :: rs) s then 0 else g s) =
        ∑ s ∈ Finset.Ico r.2 nxt, if isSacked rs s then 0 else g s := by
      apply Finset.sum_congr rfl
      intro s hs
      have low := (Finset.mem_Ico.mp hs).1
      have : isSacked (r :: rs) s ↔ isSacked rs s := by
        simp only [isSacked, List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (h | h)
          · omega
          · exact h
        · exact .inr
      simp only [this]
    rw [← Finset.sum_Ico_consecutive _ asc.1 (asc.2.1.le.trans asc.2.2.le),
      ← Finset.sum_Ico_consecutive _ asc.2.1.le asc.2.2.le, e1, e2, e3, ← ih, zero_add]
    rw [holes]
    split_ifs with lt
    · simp
    · simp [Finset.Ico_eq_empty_of_le (not_lt.mp lt)]

private theorem count_below (a b k : ℕ) : ∑ s ∈ Finset.Ico a b, (if s < k then 1 else 0) = min b k - a := by
  have : (Finset.Ico a b).filter (· < k) = Finset.Ico a (min b k) := by ext; simp
  rw [Finset.sum_ite, this]; simp

private theorem count_above (a b k : ℕ) : ∑ s ∈ Finset.Ico a b, (if k ≤ s then 1 else 0) = b - max a k := by
  have : (Finset.Ico a b).filter (k ≤ ·) = Finset.Ico (max a k) b := by ext; simp
  rw [Finset.sum_ite, this]; simp

/-- **SetPipe () octet by octet.** Every octet between HighACK and HighData that is not SACKed counts once if IsLost is false
(and it is not presumed lost after a timeout), and once if it was sent again. -/
theorem pipe_by_octets {smss una nxt highRxt presumed : ℕ} {sacked : List Range} (asc : Ascending nxt una sacked) :
    pipe smss sacked una nxt highRxt presumed =
      ∑ s ∈ Finset.Ico una nxt, if isSacked sacked s then 0 else
        (if isLost smss sacked s then 0 else if presumed ≤ s then 1 else 0) + (if s < highRxt then 1 else 0) := by
  rw [← sum_holes _ asc, pipe]
  congr 1
  apply List.map_congr_left
  intro h hh
  rw [Finset.sum_add_distrib, count_below]
  congr 1
  have : ∑ s ∈ Finset.Ico h.1 h.2, (if isLost smss sacked s then 0 else if presumed ≤ s then 1 else 0) =
      ∑ s ∈ Finset.Ico h.1 h.2, (if isLost smss sacked h.1 then 0 else if presumed ≤ s then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [lost_on_hole asc hh (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2]
  rw [this]
  split_ifs
  · simp
  · rw [count_above]

/-- Nonempty ranges in ascending order with at least one octet between two of them, so that each is one "discontiguous SACKed
sequence". -/
def Separate (rs : List Range) : Prop := rs.Pairwise (fun r q => r.2 < q.1) ∧ ∀ r ∈ rs, r.1 < r.2

private theorem fold_ends : ∀ (qs : List Range) (j : Range),
    let k := qs.foldl (fun j r => (min j.1 r.1, max j.2 r.2)) j
    (k.1 = j.1 ∨ ∃ q ∈ qs, k.1 = q.1) ∧ (k.2 = j.2 ∨ ∃ q ∈ qs, k.2 = q.2) ∧ k.1 ≤ j.1 ∧ j.2 ≤ k.2 ∧
      ∀ q ∈ qs, k.1 ≤ q.1 ∧ q.2 ≤ k.2
  | [], j => by simp
  | q :: qs, j => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := fold_ends qs (min j.1 q.1, max j.2 q.2)
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp, forall_eq_or_imp] at *
    refine ⟨?_, ?_, by omega, by omega, by omega, h5⟩
    · rcases h1 with h | h
      · omega
      · exact .inr (.inr h)
    · rcases h2 with h | h
      · omega
      · exact .inr (.inr h)

/-- The joined range: its ends are ends of the block or of a range that the block touches, and it covers them all. -/
theorem joined_ends (a b : ℕ) (rs : List Range) :
    ((joined a b rs).1 = a ∨ ∃ q ∈ rs, (q.1 ≤ b ∧ a ≤ q.2) ∧ (joined a b rs).1 = q.1) ∧
    ((joined a b rs).2 = b ∨ ∃ q ∈ rs, (q.1 ≤ b ∧ a ≤ q.2) ∧ (joined a b rs).2 = q.2) ∧
    (joined a b rs).1 ≤ a ∧ b ≤ (joined a b rs).2 ∧
      ∀ q ∈ rs, q.1 ≤ b → a ≤ q.2 → (joined a b rs).1 ≤ q.1 ∧ q.2 ≤ (joined a b rs).2 := by
  have := fold_ends (rs.filter (touches a b)) (a, b)
  simp only [List.mem_filter, touches, decide_eq_true_eq] at this
  obtain ⟨h1, h2, h3, h4, h5⟩ := this
  refine ⟨h1.imp_right ?_, h2.imp_right ?_, h3, h4, fun q hq l r => h5 q ⟨hq, l, r⟩⟩
  all_goals rintro ⟨q, ⟨hq, t⟩, e⟩; exact ⟨q, hq, t, e⟩

private theorem Separate.apart {rs : List Range} (sep : Separate rs) {r q : Range} (hr : r ∈ rs) (hq : q ∈ rs) :
    r = q ∨ r.2 < q.1 ∨ q.2 < r.1 := by
  by_cases e : r = q
  · exact .inl e
  · have sym : Std.Symm (fun r q : Range => r.2 < q.1 ∨ q.2 < r.1) := ⟨fun _ _ h => h.symm⟩
    have both : rs.Pairwise fun r q => r.2 < q.1 ∨ q.2 < r.1 := sep.1.imp Or.inl
    exact .inr (List.Pairwise.forall (R := fun r q : Range => r.2 < q.1 ∨ q.2 < r.1) both hr hq e)

/-- **Update () keeps the ranges separate.** -/
theorem mark_separate {rs : List Range} (sep : Separate rs) {b : Range} (pos : b.1 < b.2) : Separate (mark rs b) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := joined_ends b.1 b.2 rs
  have low : ∀ r ∈ rs, r.2 < b.1 → r.2 < (joined b.1 b.2 rs).1 := fun r hr l => by
    rcases h1 with e | ⟨q, hq, t, e⟩
    · omega
    · have := sep.2 r hr
      rcases sep.apart hr hq with rfl | h | h <;> omega
  have high : ∀ r ∈ rs, b.2 < r.1 → (joined b.1 b.2 rs).2 < r.1 := fun r hr l => by
    rcases h2 with e | ⟨q, hq, t, e⟩
    · omega
    · have := sep.2 r hr
      rcases sep.apart hr hq with rfl | h | h <;> omega
  simp only [Separate, mark, List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons, List.mem_filter,
    decide_eq_true_eq]
  refine ⟨⟨sep.1.filter _, ⟨fun r hr => high r hr.1 hr.2, sep.1.filter _⟩, ?_⟩, ?_⟩
  · rintro r ⟨hr, l⟩ q (rfl | ⟨hq, l'⟩)
    · exact low r hr l
    · have := low r hr l
      have := high q hq l'
      omega
  · rintro r (⟨hr, _⟩ | rfl | ⟨hr, _⟩)
    · exact sep.2 r hr
    · omega
    · exact sep.2 r hr

/-- **Update () marks exactly the octets of the block.** -/
theorem mark_octets {rs : List Range} {b : Range} (s : ℕ) :
    isSacked (mark rs b) s ↔ isSacked rs s ∨ (b.1 ≤ s ∧ s < b.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := joined_ends b.1 b.2 rs
  simp only [isSacked, mark, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, _⟩ | rfl | ⟨hr, _⟩, l⟩
    · exact .inl ⟨r, hr, l⟩
    · by_cases i : b.1 ≤ s ∧ s < b.2
      · exact .inr i
      · left
        by_cases left : s < b.1
        · rcases h1 with e | ⟨q, hq, t, e⟩
          · omega
          · exact ⟨q, hq, by omega⟩
        · rcases h2 with e | ⟨q, hq, t, e⟩
          · omega
          · exact ⟨q, hq, by omega⟩
    · exact .inl ⟨r, hr, l⟩
  · rintro (⟨r, hr, l⟩ | l)
    · by_cases before : r.2 < b.1
      · exact ⟨r, .inl ⟨hr, before⟩, l⟩
      · by_cases after : b.2 < r.1
        · exact ⟨r, .inr (.inr ⟨hr, after⟩), l⟩
        · have := h5 r hr (by omega) (by omega)
          exact ⟨_, .inr (.inl rfl), by omega⟩
    · exact ⟨_, .inr (.inl rfl), by omega⟩

end SackSpec
