import Proof.Sp.Spec

/-! The physical deque represents the same priority FIFOs as an append-only
arrival history with the served occurrences removed. No uniqueness or
injectivity of service priorities, classes or packets is needed here. -/
namespace SpSpec

variable {α : Type} {level : α → Nat} {q history : List α}

theorem rank_le (level : α → Nat) (q : List α) (p : α) : rank level q p ≤ q.length :=
  List.length_filter_le _ _

theorem Ordered.insert (sorted : Ordered level q) (p : α) :
    q.findIdx (fun x => decide (level x < level p)) = rank level q p ∧
    Represents level (q.insertIdx (rank level q p) p) (q ++ [p]) := by
  induction q with
  | nil => simp [rank, Represents, Ordered, band]
  | cons x xs ih =>
    obtain ⟨bound, tail⟩ := List.pairwise_cons.mp sorted
    by_cases bigger : level x < level p
    · have below : ∀ y ∈ x :: xs, level y < level p := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact bigger
        · exact Nat.lt_of_le_of_lt (bound y hy) bigger
      have none : List.filter (fun y => decide (level p ≤ level y)) (x :: xs) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [Nat.not_le.mpr (below y hy)]
      have zero : rank level (x :: xs) p = 0 := by simp only [rank, none, List.length_nil]
      rw [zero, List.insertIdx_zero]
      refine ⟨by simp [List.findIdx_cons, bigger],
        List.pairwise_cons.mpr ⟨fun y hy => Nat.le_of_lt (below y hy), sorted⟩, ?_⟩
      intro n
      unfold band
      rw [List.filter_append, List.filter_cons]
      by_cases hn : level p = n
      · subst n
        have empty : List.filter (fun y => level y == level p) (x :: xs) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy => by simp [Nat.ne_of_lt (below y hy)]
        simp [empty]
      · simp [hn]
    · have hp := Nat.le_of_not_lt bigger
      obtain ⟨idx, ordered, same⟩ := ih tail
      have step : rank level (x :: xs) p = rank level xs p + 1 := by simp [rank, hp]
      rw [step, List.insertIdx_succ_cons]
      refine ⟨by simp [List.findIdx_cons, bigger, idx], List.pairwise_cons.mpr ⟨?_, ordered⟩, ?_⟩
      · intro y hy
        rcases (List.mem_insertIdx (rank_le level xs p)).mp hy with rfl | hy
        · exact hp
        · exact bound y hy
      · intro n
        simp only [List.cons_append, band, List.filter_cons]
        rw [show List.filter (fun y => level y == n) (xs.insertIdx (rank level xs p) p) =
          List.filter (fun y => level y == n) (xs ++ [p]) from same n]

/-- An admitted packet follows all earlier ties. A refused one changes no band. -/
theorem Represents.enqueue (rep : Represents level q history) (p : α) (kept : Bool) :
    Represents level (if kept then q.insertIdx (rank level q p) p else q)
      (SpSpec.enqueue history p kept) := by
  cases kept
  · exact rep
  · obtain ⟨_, sorted, same⟩ := rep.1.insert p
    refine ⟨sorted, fun n => (same n).trans ?_⟩
    unfold SpSpec.enqueue
    simp only [ite_true, band, List.filter_append]
    rw [show List.filter (fun y => level y == n) q = _ from rep.2 n]
    rfl

variable (allowed : α → Bool)

private theorem highest_cons (x : α) (xs : List α) :
    highest level allowed (x :: xs) =
      if allowed x then max (level x) (highest level allowed xs) else highest level allowed xs := by
  cases h : allowed x <;> simp [highest, h]

theorem highest_le (n : Nat) :
    highest level allowed q ≤ n ↔ ∀ x ∈ q, allowed x → level x ≤ n := by
  induction q with
  | nil => simp [highest]
  | cons x xs ih =>
    rw [highest_cons]
    cases h : allowed x <;> simp [h, Nat.max_le, ih]

private theorem highest_mono {ys : List α}
    (same : ∀ n, band level n q = band level n ys) :
    highest level allowed q ≤ highest level allowed ys := by
  apply (highest_le allowed _).mpr
  intro x hx ha
  have mem : x ∈ band level (level x) q := by simp [band, hx]
  rw [same] at mem
  exact (highest_le allowed _).mp (Nat.le_refl _) x (List.mem_filter.mp mem).1 ha

theorem Represents.highest_eq (rep : Represents level q history) :
    highest level allowed q = highest level allowed history :=
  Nat.le_antisymm (highest_mono allowed rep.2) (highest_mono allowed fun n => (rep.2 n).symm)

private theorem Ordered.first (sorted : Ordered level q) :
    q.find? allowed = select level allowed q ∧ q.eraseP allowed = remaining level allowed q := by
  induction q with
  | nil => simp [select, band, remaining]
  | cons x xs ih =>
    obtain ⟨bound, tail⟩ := List.pairwise_cons.mp sorted
    cases hx : allowed x
    · obtain ⟨find, remove⟩ := ih tail
      simp only [select, remaining, band] at find remove ⊢
      rw [highest_cons]
      by_cases eq : level x = highest level allowed xs <;>
        simp [hx, eq, find, remove]
    · have limit : highest level allowed xs ≤ level x :=
        (highest_le allowed _).mpr fun y hy _ => bound y hy
      simp [select, band, remaining, highest_cons, hx, Nat.max_eq_left limit]

/-- The mask is supplied at service time. In particular it need not agree
with the mask when a ready event was emitted. -/
theorem Represents.first (rep : Represents level q history) :
    q.find? allowed = select level allowed history := by
  rw [(rep.1.first allowed).1]
  unfold select
  rw [rep.highest_eq allowed, rep.2]

private theorem band_erase (n h : Nat) :
    band level n (q.eraseP fun x => allowed x && level x == h) =
      if n = h then (band level n q).eraseP allowed else band level n q := by
  induction q with
  | nil => simp [band]
  | cons x xs ih =>
    unfold band at *
    rw [List.eraseP_cons]
    by_cases eq : n = h
    · subst h
      cases hx : allowed x <;> by_cases hit : level x = n <;>
        simp [hx, hit, ih]
    · by_cases hit : level x = n
      · simp [hit, eq, ih]
      · by_cases other : level x = h <;> simp [other, hit, eq, ih, Ne.symm eq] <;>
          split <;> simp_all

/-- Service consumes just the oldest eligible occurrence in the highest
available band. This also holds with no eligible waiter. -/
theorem Represents.pop (rep : Represents level q history) :
    Represents level (q.eraseP allowed) (remaining level allowed history) := by
  refine ⟨List.Pairwise.sublist List.eraseP_sublist rep.1, ?_⟩
  intro n
  rw [(rep.1.first allowed).2]
  unfold remaining
  rw [rep.highest_eq allowed, band_erase, band_erase, rep.2]

theorem erase_at_first (q : List α) :
    q.eraseIdx (q.takeWhile fun x => !allowed x).length = q.eraseP allowed := by
  induction q with
  | nil => rfl
  | cons x xs ih =>
    cases h : allowed x <;> simp [h, ih]

end SpSpec
