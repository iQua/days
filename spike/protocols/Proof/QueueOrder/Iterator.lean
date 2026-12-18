import Proof.QueueOrder.Funs
import Proof.Words

namespace QueueOrderProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.iter.traits.iterator (Iterator IteratorSliceIter IteratorEnumerate)
open Aeneas.Std.core.iter.adapters.enumerate (Enumerate)
open Aeneas.Std.core.ops.function (FnMut)
open RustQueueOrder.core.iter.adapters.filter (Filter)
open RustQueueOrder.core.iter.adapters.filter_map (FilterMap)
open RustQueueOrder.core.iter.adapters.map.Map.Insts (CoreIterTraitsIteratorIterator)

/-- A finite iterator emits the listed values, in order, and then None.
    All calls to next succeed. -/
inductive Trace {S X : Type} (it : Iterator S X) : S → List X → Prop
  | nil {s t} (step : it.next s = ok (none, t)) : Trace it s []
  | cons {s t x xs} (step : it.next s = ok (some x, t)) (tail : Trace it t xs) :
      Trace it s (x :: xs)

variable {X S : Type} {it : Iterator S X} {s : S} {xs : List X}

open Protocols (success)

private theorem Trace.skip {s' : S} (h : Trace it s xs) (eq : it.next s' = it.next s) :
    Trace it s' xs := by
  cases h with
  | nil step => exact .nil (eq.trans step)
  | cons step tail => exact .cons (eq.trans step) tail

theorem slice_trace (v : Slice X) :
    Trace (IteratorSliceIter X) ⟨v, 0⟩ v.val := by
  have from_index (i : Nat) (bound : i ≤ v.val.length) :
      Trace (IteratorSliceIter X) ⟨v, i⟩ (v.val.drop i) := by
    induction bound using Nat.decreasingInduction with
    | self =>
      rw [List.drop_eq_nil_of_le (Nat.le_refl _)]
      refine .nil (t := ⟨v, v.val.length⟩) ?_
      simp [core.slice.iter.IteratorSliceIter.next]
    | of_succ k hk ih =>
      rw [List.drop_eq_getElem_cons hk]
      refine .cons ?_ ih
      simp [core.slice.iter.IteratorSliceIter.next, hk]
      rfl
  exact from_index 0 (Nat.zero_le _)

def indexPair (p : Usize × X) : X × Nat := (p.2, p.1.val)

theorem Trace.enumerated (h : Trace it s xs) (i : Usize) (bound : i.val + xs.length ≤ Usize.max) :
    ∃ ys, Trace (IteratorEnumerate it) ⟨s, i⟩ ys ∧ ys.map indexPair = xs.zipIdx i.val := by
  induction h generalizing i with
  | @nil s t step =>
    refine ⟨[], .nil (t := ⟨t, i⟩) ?_, rfl⟩
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      step]
  | @cons s t x xs step _ ih =>
    rw [List.length_cons] at bound
    obtain ⟨j, add, val⟩ := success (Usize.add_spec (x := i) (y := 1#usize)
      (by rw [show (1#usize).val = 1 from rfl]; omega))
    rw [show (1#usize).val = 1 from rfl] at val
    obtain ⟨ys, trace, eq⟩ := ih j (by omega)
    refine ⟨(i, x) :: ys, .cons ?_ trace, ?_⟩
    · simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        step, add]
    · simp only [List.map_cons, indexPair, eq, List.zipIdx_cons, val]

theorem Trace.filtered {P : Type} (h : Trace it s xs) (test : FnMut P X Bool) (p : P)
    (g : X → Bool) (law : ∀ x ∈ xs, test.call_mut p x = ok (g x, p)) :
    Trace (Filter.Insts.CoreIterTraitsIteratorIterator it test) ⟨s, p⟩ (xs.filter g) := by
  induction h with
  | @nil s t step =>
    refine .nil (t := ⟨t, p⟩) ?_
    simp only [Filter.Insts.CoreIterTraitsIteratorIterator.next]
    rw [loop.eq_1]
    simp [step]
  | @cons s t x xs step _ ih =>
    have hx := law x (by simp)
    have tail := ih (fun a ha => law a (List.mem_cons_of_mem _ ha))
    rw [List.filter_cons]
    split
    · rename_i hg
      refine .cons ?_ tail
      simp only [Filter.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [step, hx, hg]
    · rename_i hg
      apply tail.skip
      simp only [Filter.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [step, hx, hg]

theorem Trace.filterMapped {P B : Type} (h : Trace it s xs) (f : FnMut P X (Option B)) (p : P)
    (g : X → Option B) (law : ∀ x ∈ xs, f.call_mut p x = ok (g x, p)) :
    Trace (FilterMap.Insts.CoreIterTraitsIteratorIterator it f) ⟨s, p⟩ (xs.filterMap g) := by
  induction h with
  | @nil s t step =>
    refine .nil (t := ⟨t, p⟩) ?_
    simp only [FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
    rw [loop.eq_1]
    simp [step]
  | @cons s t x xs step _ ih =>
    have hx := law x (by simp)
    have tail := ih (fun a ha => law a (List.mem_cons_of_mem _ ha))
    rw [List.filterMap_cons]
    cases hg : g x with
    | none =>
      apply tail.skip
      simp only [FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [step, hx, hg]
    | some y =>
      refine .cons ?_ tail
      simp only [FilterMap.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [step, hx, hg]

theorem Trace.mapped {P : Type} (h : Trace it s xs) (f : FnMut P X Usize) (p : P)
    (g : X → Nat) (law : ∀ x ∈ xs, ∃ y, f.call_mut p x = ok (y, p) ∧ y.val = g x) :
    ∃ ys, Trace (CoreIterTraitsIteratorIterator it f) ⟨s, p⟩ ys ∧
      ys.map (·.val) = xs.map g := by
  induction h with
  | @nil s t step =>
    refine ⟨[], .nil (t := ⟨t, p⟩) ?_, rfl⟩
    simp [CoreIterTraitsIteratorIterator.next, step]
  | @cons s t x xs step _ ih =>
    obtain ⟨y, hy, val⟩ := law x (by simp)
    obtain ⟨ys, trace, eq⟩ := ih (fun a ha => law a (List.mem_cons_of_mem _ ha))
    refine ⟨y :: ys, .cons ?_ trace, ?_⟩
    · simp [CoreIterTraitsIteratorIterator.next, step, hy]
    · simp only [List.map_cons, val, eq]

theorem Trace.any {P : Type} (h : Trace it s xs) (test : FnMut P X Bool) (p : P)
    (g : X → Bool) (law : ∀ x ∈ xs, test.call_mut p x = ok (g x, p)) :
    ∃ rest, RustQueueOrder.core.iter.traits.iterator.Iterator.any.default it test s p =
      ok (xs.any g, rest) := by
  induction h with
  | @nil s t step =>
    refine ⟨t, ?_⟩
    rw [RustQueueOrder.core.iter.traits.iterator.Iterator.any.default, loop.eq_1]
    simp [step]
  | @cons s t x xs step _ ih =>
    have hx := law x (by simp)
    rw [RustQueueOrder.core.iter.traits.iterator.Iterator.any.default, loop.eq_1]
    cases hg : g x with
    | true =>
      refine ⟨t, ?_⟩
      simp [step, hx, hg]
    | false =>
      obtain ⟨rest, eq⟩ := ih (fun a ha => law a (List.mem_cons_of_mem _ ha))
      refine ⟨rest, ?_⟩
      simp [step, hx, hg]
      exact eq

private theorem min_pair (x y : Nat) (zs : List Nat) :
    (min x y :: zs).min? = (x :: y :: zs).min? := by
  simp only [List.min?_cons]
  cases zs.min? <;> simp [min_assoc]

theorem Trace.minimum {it : Iterator S U64} {xs : List U64}
    (h : Trace it s xs) (acc : Option U64) :
    ∃ least, RustQueueOrder.minimumFrom it core.cmp.OrdU64 s acc = ok least ∧
      least.map (·.val) = ((acc.toList ++ xs).map (·.val)).min? := by
  induction h generalizing acc with
  | nil step =>
    refine ⟨acc, ?_, ?_⟩
    · rw [RustQueueOrder.minimumFrom, loop.eq_1]
      simp [step]
    · cases acc <;> simp
  | @cons s t x xs step _ ih =>
    rw [RustQueueOrder.minimumFrom, loop.eq_1]
    cases acc with
    | none =>
      obtain ⟨least, run, val⟩ := ih (some x)
      refine ⟨least, ?_, val⟩
      simpa [step, RustQueueOrder.minimumFrom, liftFun2] using run
    | some y =>
      obtain ⟨least, run, val⟩ := ih (some (core.cmp.impls.OrdU64.min y x))
      refine ⟨least, ?_, ?_⟩
      · simpa [step, RustQueueOrder.minimumFrom, liftFun2] using run
      · have m : (core.cmp.impls.OrdU64.min y x).val = min y.val x.val := by
          simp only [core.cmp.impls.OrdU64.min, UScalar.lt_equiv]
          split <;> omega
        simp only [val, Option.toList_some, List.cons_append, List.nil_append, List.map_cons,
          m, min_pair]

theorem Trace.sum {it : Iterator S Usize} {xs : List Usize}
    (h : Trace it s xs) (acc : Usize) (bound : acc.val + (xs.map (·.val)).sum ≤ Usize.max) :
    ∃ total, RustQueueOrder.sumFrom it s acc = ok total ∧
      total.val = acc.val + (xs.map (·.val)).sum := by
  induction h generalizing acc with
  | nil step =>
    refine ⟨acc, ?_, rfl⟩
    rw [RustQueueOrder.sumFrom, loop.eq_1]
    simp [step]
  | @cons s t x xs step _ ih =>
    simp only [List.map_cons, List.sum_cons] at bound ⊢
    obtain ⟨b, add, val⟩ := success (Usize.add_spec (x := acc) (y := x) (by omega))
    obtain ⟨total, run, eq⟩ := ih b (by omega)
    refine ⟨total, ?_, by omega⟩
    rw [RustQueueOrder.sumFrom, loop.eq_1]
    simp [step, add]
    exact run

end QueueOrderProof
