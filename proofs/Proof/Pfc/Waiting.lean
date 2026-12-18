import Proof.Pfc.Index

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics

variable {T : Type} {lookup : ClassRead T} {ctx : T} {xs : List Waiting}
  {bits : Aeneas.Std.Array Bool 8#usize} {m : Pfc.PauseMask}

/-- The cache, when present, groups exactly the keys of the visible queue. -/
structure QueueView (lookup : ClassRead T) (ctx : T) (q : pfc.Waiting) (xs : List Waiting)
    : Prop extends Rows lookup ctx q.payloads.1 q.payloads.2 xs where
  index : ∀ lanes, q.order = some lanes → Indexed lanes xs

private theorem check_mask (mask : Mask bits m) (p : Usize) (bound : p.val ≤ 8) :
    ∃ stop, pfc.Waiting.first_loop bits p = ok stop ∧
      (stop = 8#usize → ∀ i, p.val ≤ i → i < 8 → Pfc.eligible m i) := by
  rw [pfc.Waiting.first_loop.eq_def]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl]
  split
  case isFalse =>
    exact ⟨p, rfl, fun _ i lo hi => by omega⟩
  case isTrue h =>
    have gate := mask _ h
    simp only [Array.index_usize, Array.getElem?_Usize_eq, gate, bind_ok]
    cases free : Pfc.eligible m p.val
    · exact ⟨p, by simp, fun eq => by
        rw [UScalar.eq_equiv, show (8#usize).val = 8 from rfl] at eq
        omega⟩
    obtain ⟨next, add, inc⟩ :=
      Protocols.success (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
    change next.val = p.val + 1 at inc
    obtain ⟨stop, run, clear⟩ := check_mask mask next (by omega)
    refine ⟨stop, by simp [add, run], ?_⟩
    intro last i lo hi
    by_cases same : i = p.val
    · exact same.symm ▸ free
    exact clear last i (by omega) hi
termination_by 8 - p.val
decreasing_by omega

private theorem first_at (ys : List Waiting) (w : Waiting)
    (found : (ys.find? fun x => Pfc.eligible m x.priority) = some w) :
    ys[(ys.takeWhile fun x => !Pfc.eligible m x.priority).length]? = some w := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    cases h : Pfc.eligible m y.priority <;> simp [h] at found ⊢
    · exact ih found
    · exact found

/-- Every branch reads the same physical order. A cached FIFO reports zero
packet reads regardless of which packet is eligible. -/
theorem waiting_refines {q : pfc.Waiting} (view : QueueView lookup ctx q xs)
    (mask : Mask bits m) (node : NodeId) :
    ∃ hit reads, pfc.Waiting.first lookup q node bits ctx = ok (.Ok (hit, reads)) ∧
      First m xs 0 hit ∧ (q.order.isSome → reads.val = 0) := by
  rcases q with ⟨⟨left, right⟩, order⟩
  have rows : Rows lookup ctx left right xs := view.toRows
  have length := rows.length
  rw [List.length_append] at length
  obtain ⟨len, add, size⟩ := Protocols.success (Usize.add_spec
    (x := left.len) (y := right.len)
    (by simpa only [Slice.len_val, Slice.length, length] using rows.fits))
  rw [Slice.len_val, Slice.len_val, Slice.length, Slice.length, length] at size
  dsimp only [pfc.Waiting.first, uncurry]
  have empty_iff : len = 0#usize ↔ xs.length = 0 := by
    rw [UScalar.eq_equiv, size]; rfl
  simp only [add, bind_ok, empty_iff]
  by_cases empty : xs.length = 0
  · refine ⟨none, 0#usize, by simp [empty], ?_, fun _ => rfl⟩
    simp [First, List.length_eq_zero_iff.mp empty]
  obtain ⟨stop, test, clear⟩ := check_mask mask 0#usize (by simp)
  simp only [ite_eq_right empty, test, bind_ok]
  by_cases allFree : stop = 8#usize
  · have head : 0 < xs.length := by omega
    obtain ⟨id, at_head, same⟩ := rows.payload 0#usize (by simpa using head)
    have free := clear allFree _ (by simp) (rows.priority _ (List.getElem_mem head))
    refine ⟨some (0#usize, id), 0#usize, by simp [allFree, at_head], ?_, fun _ => rfl⟩
    change id.val = xs[0].payload at same
    have expose : xs = xs[0] :: xs.drop 1 := by
      simpa only [List.drop_zero] using List.drop_eq_getElem_cons head
    unfold First
    conv => rhs; rw [expose, List.find?_cons, List.takeWhile_cons]
    simp [free, same]
  simp only [ite_eq_right allFree]
  cases ho : order with
  | none =>
    obtain ⟨hit, reads, run, chosen, _⟩ := scan_refines rows mask
    exact ⟨hit, reads, run, chosen, by simp⟩
  | some lanes =>
    obtain ⟨pos, run, hit⟩ := index_refines (view.index lanes ho) mask rows.fits
    simp only [run, bind_ok]
    cases found : xs.find? (fun w => Pfc.eligible m w.priority) with
    | none =>
      have miss : pos = none := by simpa [found] using hit
      exact ⟨none, 0#usize, by simp [miss], by simp [First, found], fun _ => rfl⟩
    | some w =>
      obtain ⟨i, rfl, index⟩ : ∃ i, pos = some i ∧
          i.val = (xs.takeWhile fun y => !Pfc.eligible m y.priority).length := by
        cases pos with
        | none => simp [found] at hit
        | some i => exact ⟨i, rfl, by simpa [found] using hit⟩
      have elem := first_at xs w found
      rw [← index] at elem
      obtain ⟨hi, here⟩ := List.getElem?_eq_some_iff.mp elem
      obtain ⟨id, read, same⟩ := rows.payload i hi
      refine ⟨some (i, id), 0#usize, ?_, ?_, fun _ => rfl⟩
      · simp [UScalar.lt_equiv, size, hi, read]
      · simp [First, found, same, here, ← index]

end PfcControl.Switch
