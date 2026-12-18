import Proof.Round.Test

namespace RoundProof

open Aeneas Aeneas.Std Result RustRound.image RustRound.scalar
open LeanGuard.Days
open private LeanGuard.Days.Semantics.classHeads from LeanGuard.Days.Semantics

/-- The WRR search is inline. This uses the same slice operation with the
    extracted WRR callback. DRR has an extracted named closure for both. -/
def wrrHead (xs : Slice PacketDescriptor) (count i : Usize) : Result (Option Usize) := do
  let it ← core.slice.Slice.iter xs
  let (o, _) ← RustRound.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    wrrTest it (count, i)
  ok o

theorem heads_agree (xs : Slice PacketDescriptor) (count i : Usize) :
    drrHead (xs, count) i = wrrHead xs count i := by
  rfl

private theorem scan_refines (count i : Usize) (xs : List PacketDescriptor) :
    RustRound.scan wrrTest xs (count, i) = ok (xs.findIdx? (belongs count i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [RustRound.scan, (test_refines count i x).2, List.findIdx?_cons]
    simp only [bind_ok]
    cases belongs count i x
    · simp [ih]
    · rfl

/-- Exact first match and absence for the two extracted packet tests,
    including invalid counts and queries and empty slices. -/
theorem head_index_refines (xs : Slice PacketDescriptor) (count i : Usize) :
    ∃ index, drrHead (xs, count) i = ok index ∧ wrrHead xs count i = ok index ∧
      index.map (·.val) = xs.val.findIdx? (belongs count i) := by
  rw [heads_agree]
  simp only [wrrHead, core.slice.Slice.iter, bind_ok,
    RustRound.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position,
    List.drop_zero, scan_refines, Nat.sub_zero]
  cases h : xs.val.findIdx? (belongs count i) with
  | none => simp only [bind_ok]; exact ⟨none, rfl, rfl, rfl⟩
  | some j =>
    obtain ⟨lt, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [dite_eq_left lt, bind_ok]
    exact ⟨_, rfl, rfl, by simp [Usize.ofNatCore_val_eq]⟩

private theorem heads_size (count : Nat) (xs : List Semantics.Packet) :
    (LeanGuard.Days.Semantics.classHeads count xs).size = count := by
  unfold LeanGuard.Days.Semantics.classHeads
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, _root_.Array.size_setIfInBounds, ih]

theorem first_eligible (count i : Usize) (xs : List PacketDescriptor) :
    (xs.find? (belongs count i)).map packet =
      (LeanGuard.Days.Semantics.classHeads count.val (xs.map packet))[i.val]?.join := by
  induction xs with
  | nil =>
    simp only [List.find?_nil, List.map_nil, LeanGuard.Days.Semantics.classHeads,
      List.foldr_nil, _root_.Array.getElem?_replicate]
    split <;> rfl
  | cons p xs ih =>
    have step : LeanGuard.Days.Semantics.classHeads count.val (packet p :: xs.map packet) =
        (LeanGuard.Days.Semantics.classHeads count.val (xs.map packet)).setIfInBounds
          (Semantics.packetClass (packet p) count.val) (some (packet p)) := by rfl
    rw [List.map_cons, step, _root_.Array.getElem?_setIfInBounds, heads_size, List.find?_cons]
    by_cases same : Semantics.packetClass (packet p) count.val = i.val
    · by_cases valid : i.val < count.val
      · simp [belongs, same, valid]
      · simp [belongs, same, valid]
    · simpa [belongs, same] using ih

theorem head_refines (xs : Slice PacketDescriptor) (count i : Usize) :
    ∃ index, drrHead (xs, count) i = ok index ∧ wrrHead xs count i = ok index ∧
      (index.bind (fun j => xs.val[j.val]?)).map packet =
        (LeanGuard.Days.Semantics.classHeads count.val (xs.val.map packet))[i.val]?.join := by
  obtain ⟨index, drr, wrr, eq⟩ := head_index_refines xs count i
  refine ⟨index, drr, wrr, ?_⟩
  rw [← first_eligible, List.find?_eq_bind_findIdx?_getElem?, ← eq]
  cases index <;> rfl

end RoundProof
