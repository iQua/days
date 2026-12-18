import Proof.TcpRx.Intervals
import Std.Data.DTreeMap.Internal.WF.Lemmas
import Std.Data.TreeMap.Lemmas

namespace TcpRxProof

open Std Std.DTreeMap.Internal

abbrev Table := TreeMap Nat Nat

private theorem entry_ge (t : Table) (k : Nat) :
    t.getEntryGE? k = t.toList.find? (fun x => (compare x.1 k).isGE) := by
  change Impl.Const.getEntryGE? k t.inner.inner = (Impl.Const.toList t.inner.inner).find? _
  rw [Impl.Const.getEntryGE?_eq_map, Impl.getEntryGE?_eq_find? t.inner.wf.ordered,
    Impl.Const.toList_eq_toListModel_map, List.find?_map]
  rfl

private theorem entry_le (t : Table) (k : Nat) :
    t.getEntryLE? k = t.toList.reverse.find? (fun x => (compare x.1 k).isLE) := by
  change Impl.Const.getEntryLE? k t.inner.inner = (Impl.Const.toList t.inner.inner).reverse.find? _
  rw [Impl.Const.getEntryLE?_eq_map, Impl.getEntryLE?_eq_findRev? t.inner.wf.ordered,
    List.findRev?_eq_find?_reverse, Impl.Const.toList_eq_toListModel_map, ← List.map_reverse,
    List.find?_map]
  rfl

private theorem keys_ordered (t : Table) : t.toList.Pairwise (fun x y => x.1 < y.1) := by
  exact (TreeMap.ordered_keys_toList (t := t)).imp (fun h => compare_lt_iff_lt.mp h)

private theorem first_before {xs : List Span} {p : Span → Bool} {r : Span → Span → Prop}
    {x : Span} (ho : xs.Pairwise r) (h : xs.find? p = some x) :
    x ∈ xs ∧ p x ∧ ∀ y ∈ xs, p y → y = x ∨ r x y := by
  obtain ⟨hp, pre, tail, rfl, hn⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨by simp, hp, ?_⟩
  intro y hy hpy
  rcases List.mem_append.mp hy with hy | hy
  · have := hn y hy
    simp [hpy] at this
  · rcases List.mem_cons.mp hy with hy | hy
    · exact .inl hy
    · exact .inr ((List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 y hy)

theorem ge_none {t : Table} {k : Nat} (h : t.getEntryGE? k = none) :
    ∀ x ∈ t.toList, x.1 < k := by
  rw [entry_ge, List.find?_eq_none] at h
  intro x hx
  exact Nat.lt_of_not_ge (fun hk => h x hx (Ordering.isGE_iff_ne_lt.mpr (compare_ge_iff_ge.mpr hk)))

theorem le_none {t : Table} {k : Nat} (h : t.getEntryLE? k = none) :
    ∀ x ∈ t.toList, k < x.1 := by
  rw [entry_le, List.find?_eq_none] at h
  intro x hx
  exact Nat.lt_of_not_ge (fun hk =>
    h x (List.mem_reverse.mpr hx) (Ordering.isLE_iff_ne_gt.mpr (compare_le_iff_le.mpr hk)))

theorem ge_some {t : Table} {k : Nat} {x : Span} (h : t.getEntryGE? k = some x) :
    x ∈ t.toList ∧ k ≤ x.1 ∧ ∀ y ∈ t.toList, k ≤ y.1 → x.1 ≤ y.1 := by
  rw [entry_ge] at h
  obtain ⟨hx, hp, hmin⟩ := first_before (keys_ordered t) h
  refine ⟨hx, compare_ge_iff_ge.mp (Ordering.isGE_iff_ne_lt.mp hp), ?_⟩
  intro y hy hk
  rcases hmin y hy (Ordering.isGE_iff_ne_lt.mpr (compare_ge_iff_ge.mpr hk)) with rfl | hlt
  · exact le_rfl
  · exact hlt.le

theorem le_some {t : Table} {k : Nat} {x : Span} (h : t.getEntryLE? k = some x) :
    x ∈ t.toList ∧ x.1 ≤ k ∧ ∀ y ∈ t.toList, y.1 ≤ k → y.1 ≤ x.1 := by
  rw [entry_le] at h
  have rev : t.toList.reverse.Pairwise (fun x y => y.1 < x.1) :=
    List.pairwise_reverse.mpr (keys_ordered t)
  obtain ⟨hx, hp, hmax⟩ := first_before rev h
  refine ⟨List.mem_reverse.mp hx, compare_le_iff_le.mp (Ordering.isLE_iff_ne_gt.mp hp), ?_⟩
  intro y hy hk
  rcases hmax y (List.mem_reverse.mpr hy)
    (Ordering.isLE_iff_ne_gt.mpr (compare_le_iff_le.mpr hk)) with rfl | hlt
  · exact le_rfl
  · exact hlt.le

theorem same_start {t : Table} {x y : Span} (hx : x ∈ t.toList) (hy : y ∈ t.toList)
    (h : x.1 = y.1) : x = y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change a = c at h
  subst c
  rw [TreeMap.mem_toList_iff_getElem?_eq_some] at hx hy
  rw [Option.some.inj (hx.symm.trans hy)]

theorem erased {t : Table} {x : Span} {k : Nat} :
    x ∈ (t.erase k).toList ↔ x.1 ≠ k ∧ x ∈ t.toList := by
  rcases x with ⟨a, b⟩
  simp only [TreeMap.mem_toList_iff_getElem?_eq_some, TreeMap.getElem?_erase,
    _root_.compare_eq_iff_eq]
  split <;> grind

theorem inserted {t : Table} {x : Span} {lo hi : Nat} :
    x ∈ (t.insert lo hi).toList ↔ x = (lo, hi) ∨ (x.1 ≠ lo ∧ x ∈ t.toList) := by
  rcases x with ⟨a, b⟩
  simp only [TreeMap.mem_toList_iff_getElem?_eq_some, TreeMap.getElem?_insert,
    _root_.compare_eq_iff_eq, Prod.mk.injEq]
  split <;> grind

theorem runs_gap {n : Nat} {xs : List Span} {x y : Span} (h : Runs n xs)
    (hx : x ∈ xs) (hy : y ∈ xs) (hlt : x.1 < y.1) : x.2 < y.1 := by
  induction xs generalizing n with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨_, hp, ht⟩ := runs_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hxTail
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (Nat.lt_irrefl _ hlt).elim
      · exact (ht.1 y hy).1
    · rcases List.mem_cons.mp hy with rfl | hy
      · have := ht.1 x hxTail
        omega
      · exact ih ht hxTail hy

theorem table_runs {t : Table} {n : Nat}
    (hv : ∀ x ∈ t.toList, n ≤ x.1 ∧ x.1 < x.2)
    (hg : ∀ x ∈ t.toList, ∀ y ∈ t.toList, x.1 < y.1 → x.2 < y.1) :
    Runs n t.toList := by
  exact ⟨hv, (keys_ordered t).imp_of_mem (fun hx hy => hg _ hx _ hy)⟩

theorem erase_runs {t : Table} {n : Nat} (hr : Runs n t.toList) (k : Nat) :
    Runs n (t.erase k).toList := by
  refine table_runs (fun x hx => hr.1 x (erased.mp hx).2) ?_
  exact fun x hx y hy => runs_gap hr (erased.mp hx).2 (erased.mp hy).2

/-- Removing an entry changes the union by precisely its own half-open range. -/
theorem erase_union {t : Table} {x : Span} (hx : x ∈ t.toList) (i : Nat) :
    Covers t.toList i ↔ Covers (t.erase x.1).toList i ∨ (x.1 ≤ i ∧ i < x.2) := by
  constructor
  · rintro ⟨y, hy, hb⟩
    by_cases he : y.1 = x.1
    · rw [same_start hy hx he] at hb
      exact .inr hb
    · exact .inl ⟨y, erased.mpr ⟨he, hy⟩, hb⟩
  · rintro (⟨y, hy, hb⟩ | hb)
    · exact ⟨y, (erased.mp hy).2, hb⟩
    · exact ⟨x, hx, hb⟩

end TcpRxProof
