import Proof.QueueOrder.Position

namespace QueueOrderProof

open Aeneas Aeneas.Std Result
open RustQueueOrder.scalar RustQueueOrder.image

/-- A physical FIFO entry records its PFC class and its arrival sequence key. -/
abbrev Entry := Nat × U64

def rowItems (xs : List Entry) (i : Nat) : List U64 :=
  (xs.filter (fun x => x.1 == i)).map Prod.snd

/-- Per-class subsequences are read from the same physical FIFO. This relation
    requires no prior claim that selection or key ranks are correct. -/
structure Tracks (q : PfcClassOrder) (xs : List Entry) : Prop where
  ordered : xs.Pairwise (fun x y => x.2.val < y.2.val)
  valid : ∀ x ∈ xs, x.1 < 8
  rows : ∀ i row, q.classes.val[i]? = some row → row.items = rowItems xs i

variable {q : PfcClassOrder} {xs : List Entry} {p : PfcQueueState}

theorem Tracks.sorted (h : Tracks q xs) : Sorted q := by
  intro row mem
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
  rw [h.rows _ _ get, rowItems, List.pairwise_map]
  exact (h.ordered.filter _).imp (fun lt => Nat.le_of_lt lt)

private theorem grouped (indices : List Nat) (distinct : indices.Nodup)
    (valid : ∀ x ∈ xs, x.1 ∈ indices) :
    (indices.map (rowItems xs)).flatten.Perm (xs.map Prod.snd) := by
  induction indices generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => exact False.elim (List.not_mem_nil (valid x (by simp)))
  | cons i indices ih =>
    rw [List.nodup_cons] at distinct
    let rest := xs.filter (fun x => !(x.1 == i))
    have cover : ∀ x ∈ rest, x.1 ∈ indices := by
      intro x mem
      obtain ⟨hx, ne⟩ := List.mem_filter.mp mem
      rcases List.mem_cons.mp (valid x hx) with eq | mem
      · simp [eq] at ne
      · exact mem
    have same : indices.map (rowItems xs) = indices.map (rowItems rest) := by
      apply List.map_congr_left
      intro j hj
      have ne : j ≠ i := fun eq => distinct.1 (eq ▸ hj)
      simp only [rowItems, rest, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro x _
      by_cases hx : x.1 = j <;> simp [hx, ne]
    rw [List.map_cons, List.flatten_cons, same]
    refine (List.Perm.append_left _ (ih distinct.2 cover)).trans ?_
    have perm := (List.filter_append_perm (fun x : Entry => x.1 == i) xs).map Prod.snd
    rw [List.map_append] at perm
    exact perm

theorem Tracks.permutation (h : Tracks q xs) : (keys q).Perm (xs.map Prod.snd) := by
  have rows : q.classes.val.zipIdx.map ((fun row : Row => row.items) ∘ Prod.fst) =
      q.classes.val.zipIdx.map (rowItems xs ∘ Prod.snd) := by
    apply List.map_congr_left
    intro e mem
    exact h.rows _ _ (List.mem_zipIdx_iff_getElem?.mp mem)
  rw [← List.map_map, ← List.map_map, List.zipIdx_map_fst, List.zipIdx_map_snd,
    class_count, ← List.range_eq_range'] at rows
  rw [keys, rows]
  exact grouped _ List.nodup_range (fun x mem => List.mem_range.mpr (h.valid x mem))

private theorem head_member (h : Tracks q xs) {a : U64}
    (member : a ∈ eligibleHeads q p) :
    ∃ x ∈ xs, x.2 = a ∧ available p x.1 := by
  obtain ⟨e, allowed, head⟩ := List.mem_filterMap.mp member
  obtain ⟨pos, unpaused⟩ := List.mem_filter.mp allowed
  obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp head
  have key : a ∈ rowItems xs e.2 := by
    rw [← h.rows _ _ (List.mem_zipIdx_iff_getElem?.mp pos), eq]
    exact List.mem_cons_self
  obtain ⟨x, hx, key⟩ := List.mem_map.mp key
  obtain ⟨mem, same⟩ := List.mem_filter.mp hx
  exact ⟨x, mem, key, by rwa [beq_iff_eq.mp same]⟩

private theorem head_below (h : Tracks q xs) {x : Entry}
    (mem : x ∈ xs) (allowed : available p x.1) :
    ∃ a ∈ eligibleHeads q p, a.val ≤ x.2.val := by
  have valid : x.1 < q.classes.val.length := by rw [class_count]; exact h.valid x mem
  let row := q.classes.val[x.1]
  have get : q.classes.val[x.1]? = some row := List.getElem?_eq_getElem valid
  have key : x.2 ∈ row.items := by
    rw [h.rows _ _ get]
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨mem, by simp⟩, rfl⟩
  have sorted := h.sorted row (List.mem_iff_getElem?.mpr ⟨x.1, get⟩)
  cases eq : row.items with
  | nil => simp [eq] at key
  | cons a tail =>
    refine ⟨a, ?_, ?_⟩
    · refine List.mem_filterMap.mpr ⟨(row, x.1), List.mem_filter.mpr
        ⟨List.mem_zipIdx_iff_getElem?.mpr get, allowed⟩, ?_⟩
      exact List.head?_eq_some_iff.mpr ⟨tail, eq⟩
    · rw [eq, List.pairwise_cons] at sorted
      rw [eq, List.mem_cons] at key
      rcases key with h | h
      · rw [h]
      · exact sorted.1 _ h

private theorem scan_rank (x : Entry)
    (ordered : xs.Pairwise (fun a b => a.2.val < b.2.val)) (mem : x ∈ xs)
    (allowed : available p x.1)
    (least : ∀ y ∈ xs, available p y.1 → x.2.val ≤ y.2.val) :
    xs.findIdx? (fun y => available p y.1) =
      some (((xs.map Prod.snd).filter (below x.2.val)).length) := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rw [List.pairwise_cons] at ordered
    rw [List.findIdx?_cons, List.map_cons, List.filter_cons]
    by_cases first : available p y.1
    · have le := least y (by simp) first
      have empty : (ys.map Prod.snd).filter (below x.2.val) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro k hk
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
        simp [below]
        exact Nat.le_trans le (Nat.le_of_lt (ordered.1 z hz))
      have skip : below x.2.val y.2 = false := by simp [below, le]
      simp [first, skip, empty]
    · have tail : x ∈ ys := by
        rcases List.mem_cons.mp mem with eq | rest
        · exact False.elim (first (eq ▸ allowed))
        · exact rest
      have smaller : below x.2.val y.2 := by simp [below, ordered.1 x tail]
      have ihEq := ih ordered.2 tail (fun z hz => least z (List.mem_cons_of_mem _ hz))
      simp [first, ihEq, smaller]

theorem Tracks.first_by_rank (h : Tracks q xs) (p : PfcQueueState) :
    ((eligibleHeads q p).map (·.val)).min?.map (rank q) =
      xs.findIdx? (fun x => available p x.1) := by
  cases hm : ((eligibleHeads q p).map (·.val)).min? with
  | none =>
    have empty : eligibleHeads q p = [] := by simpa using List.min?_eq_none_iff.mp hm
    symm
    apply List.findIdx?_eq_none_iff.mpr
    intro x mem
    apply Bool.eq_false_iff.mpr
    intro allowed
    obtain ⟨a, ha, _⟩ := head_below h mem allowed
    simp [empty] at ha
  | some k =>
    obtain ⟨member, minimal⟩ := List.min?_eq_some_iff.mp hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
    obtain ⟨x, mem, key, allowed⟩ := head_member h ha
    have least : ∀ y ∈ xs, available p y.1 → x.2.val ≤ y.2.val := by
      intro y hy ok
      obtain ⟨b, hb, le⟩ := head_below h hy ok
      rw [key]
      exact Nat.le_trans (minimal _ (List.mem_map_of_mem hb)) le
    rw [scan_rank _ h.ordered mem allowed least, key, Option.map_some, rank,
      (h.permutation.filter _).length_eq]

/-- The extracted eight-class search returns the exact index a linear scan
    of the physical FIFO would select, including the no-eligible-packet case. -/
theorem first_by_scan_refines (q : PfcClassOrder) (p : PfcQueueState) (xs : List Entry)
    (tracks : Tracks q xs) (fits : xs.length ≤ Usize.max) :
    ∃ slot, q.first_unpaused_position p = ok slot ∧
      slot.map (·.val) = xs.findIdx? (fun x => available p x.1) := by
  have bound : (keys q).length ≤ Usize.max := by
    rwa [tracks.permutation.length_eq, List.length_map]
  obtain ⟨slot, run, eq⟩ := first_unpaused_position_refines q p tracks.sorted bound
  exact ⟨slot, run, eq.trans (tracks.first_by_rank p)⟩

end QueueOrderProof
