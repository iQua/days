import Proof.Wfq.Resident

/-! Fold both halves of the waiting deque. At index i the masks describe
exactly the in-service packet and the prefix already visited. -/
namespace WfqProof.History

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.validate WfqSpec

variable {A T R : Type} {a : scalar.wfq.Arithmetic A Q Nat} {table : scalar.wfq.Tags T Q}
  {get : Lookup T} {s : State T} {read : Read R} {ctx : R}
  {view : PayloadId → Resident} {busy : Option Resident}

def Reads (a : scalar.wfq.Arithmetic A Q Nat) (table : scalar.wfq.Tags T Q)
    (s : State T) (read : Read R) (ctx : R) (view : PayloadId → Resident) (id : PayloadId) :=
  ∃ i p, wfq.resident a table read s id ctx = ok (i, p, (view id).older) ∧
    AtSlot s.weights.val.length (view id) i p

private theorem extend {n : Nat} {x : Resident} {i : Usize} {p : U8}
    {v : Slice U8} {pre : List Resident} (slot : AtSlot n x i p)
    (h : Encodes v.val n (skipped busy pre))
    (order : ∀ y ∈ pre, y.classId = x.classId → x.older = true → y.older = true) :
    ∃ out, (if x.older then do
        let b ← 1#u8 <<< p
        let m ← Slice.index_usize v i
        let next ← lift (m ||| b)
        Slice.update v i next
      else Slice.update v i 0#u8) = ok out ∧
      Encodes out.val n (skipped busy (pre ++ [x])) := by
  obtain ⟨m, entry, eq⟩ := h.entry slot.fits
  cases older : x.older with
  | false =>
    refine ⟨v.set i 0#u8, update entry _, ?_⟩
    rw [Slice.set_val_eq]
    refine h.write _ _ (fun c => ?_)
    rw [skipped_append busy pre x order, slot.index, older]
    rfl
  | true =>
    obtain ⟨b, shiftEq, bitEq⟩ := shift p slot.small
    refine ⟨v.set i (m ||| b), ?_, ?_⟩
    · simp only [ite_true, shiftEq, bind_ok, read_slice entry, lift, update entry]
    · rw [Slice.set_val_eq]
      refine h.write _ _ (fun c => ?_)
      rw [skipped_append busy pre x order, older, ite_eq_left (show true = true from rfl),
        show mask (m ||| b) = mask m ||| mask b by rfl, eq, bitEq, slot.index, slot.key]
      split
      · rename_i same
        rw [same]
      · rfl

private theorem scan (block : Slice PayloadId)
    (all : ∀ id ∈ block.val, Reads a table s read ctx view id)
    (v : Slice U8) (i : Usize) (pre : List Resident)
    (h : Encodes v.val s.weights.val.length (skipped busy pre))
    (order : Coherent (pre ++ (block.val.drop i.val).map view)) :
    ∃ out, wfq.waiting_loop a table read s block ctx v i = ok out ∧
      Encodes out.val s.weights.val.length (skipped busy (pre ++ (block.val.drop i.val).map view)) := by
  rw [wfq.waiting_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rename_i done
    exact ⟨v, rfl, by simpa [List.drop_eq_nil_of_le (le_of_not_gt done)] using h⟩
  case isTrue =>
    rename_i more
    obtain ⟨c, p, residentEq, slot⟩ := all _ (List.getElem_mem more)
    rw [List.drop_eq_getElem_cons more, List.map_cons] at order ⊢
    have prior := (List.pairwise_append.mp order).2.2
    obtain ⟨v', run, masks⟩ :=
      extend slot h (fun y mem => prior y mem _ List.mem_cons_self)
    obtain ⟨j, add, inc⟩ := increment more
    obtain ⟨out, tail, result⟩ := scan block all v' j (pre ++ [view block.val[i.val]]) masks
      (by simpa [inc] using order)
    refine ⟨out, ?_, by simpa [inc] using result⟩
    simp only [read_slice (List.getElem?_eq_getElem more), bind_ok, residentEq, uncurry, run, add, tail]
termination_by block.val.length - i.val
decreasing_by omega

theorem waiting_refines (block : Slice PayloadId)
    (all : ∀ id ∈ block.val, Reads a table s read ctx view id)
    (v : Slice U8) (pre : List Resident)
    (h : Encodes v.val s.weights.val.length (skipped busy pre))
    (order : Coherent (pre ++ block.val.map view)) :
    ∃ out, wfq.waiting a table read s block ctx v = ok out ∧
      Encodes out.val s.weights.val.length (skipped busy (pre ++ block.val.map view)) := by
  simpa using scan block all v 0#usize pre h (by simpa using order)

end WfqProof.History
