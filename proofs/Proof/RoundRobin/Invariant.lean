import Proof.RoundRobin.Words

/-! On entry to move t the saved vector includes the arrivals through
t - 1. Testing the head brings just the current class up to move t.
At move zero there is no arrival and the vector is already current. -/

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustTime.image

structure Fixed (s : State) (q : Vec U64) (xs : Slice PacketDescriptor) : Prop where
  count : q.len.val = s.count
  quanta : (values q).toArray = s.quanta
  heads : modelHeads xs q.len = s.head

structure Holds (s : State) (t : Nat) (d : Vec U64) : Prop where
  width : d.len.val = s.count
  atClass : ∀ j, j < s.count → (values d).toArray[j]! = balance s t j

variable {s : State} {t v : Nat} {p : Packet} {d q : Vec U64} {xs : Slice PacketDescriptor}

theorem fixed_initial (q d : Vec U64) (u : U64) (xs : Slice PacketDescriptor) :
    Fixed (initial (values q) (values d) u.val (xs.val.map packet)) q xs := by
  simp only [initial, length_eq]
  constructor <;> rfl

theorem holds_initial {u : U64} (xs : Slice PacketDescriptor)
    (wf : WellFormed (values q) (values d) u.val) :
    Holds (initial (values q) (values d) u.val (xs.val.map packet)) 0 d := by
  refine ⟨(length_eq d).symm.trans wf.2.1, ?_⟩
  intro j _
  simp only [balance, arrivals_zero (valid_initial _ _ _ _ wf)]
  split <;> rfl

theorem Holds.fits (h : Holds s t d) : Fits s t := by
  intro i lt
  rw [← h.atClass i lt]
  exact values_fit d i (by rwa [h.width])

theorem Holds.paid_eq (h : Holds s v d) (valid : Valid s) (first : First s v p)
    (width : s.credit.size = s.count) : (values d).toArray = paid s v := by
  have size : (values d).toArray.size = s.count := by rw [List.size_toArray, length_eq, h.width]
  apply _root_.Array.ext (by rw [size, paid_size, width])
  intro i hi hj
  have lt : i < s.count := hi.trans_eq size
  rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hj, h.atClass i lt, paid_get valid first width lt]

theorem at_visit (valid : Valid s) {i : Nat} (index : i = position s t)
    (head : s.head i = some p) :
    balance s t i = if t = 0 then balance s (t-1) i
      else grant p.sizeBytes s.quanta[i]! (balance s (t-1) i) := by
  cases t with
  | zero => rfl
  | succ t =>
    have lt : i < s.count := index ▸ position_lt valid _
    have step := arrivals_step valid lt t
    rw [ite_eq_left index] at step
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, balance, head, step, funding]

private theorem other_balance (valid : Valid s) {j : Nat} (inside : j < s.count)
    (other : j ≠ position s t) : balance s t j = balance s (t-1) j := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [Nat.add_sub_cancel, balance, arrivals_step valid inside t, other, ↓reduceIte]

theorem Holds.keep (h : Holds s (t-1) d) (valid : Valid s) {i : Nat}
    (index : i = position s t) (same : balance s t i = balance s (t-1) i) : Holds s t d := by
  refine ⟨h.width, ?_⟩
  intro j inside
  rw [h.atClass j inside]
  by_cases eq : j = i
  · exact eq ▸ same.symm
  · exact (other_balance valid inside (index ▸ eq)).symm

theorem Holds.write (h : Holds s (t-1) d) (valid : Valid s) {i : Usize}
    (index : i.val = position s t) {w : U64} (value : w.val = balance s t i.val) :
    Holds s t (d.set i w) := by
  have lt : i.val < d.len.val := by rw [h.width, index]; exact position_lt valid t
  refine ⟨(same_length _ _ _).trans h.width, ?_⟩
  intro j inside
  rw [array_set _ _ _ lt]
  by_cases eq : i.val = j
  · subst j
    rw [_root_.Array.getElem!_set!_self _ _ _ (by rwa [List.size_toArray, length_eq])]
    exact value
  rw [_root_.Array.getElem!_set!_ne _ _ _ _ eq, h.atClass j inside]
  exact (other_balance valid inside (index ▸ Ne.symm eq)).symm

/-- The validation check on a class's maximum frame implies every
grant fits, independent of which eligible header a pause exposes. -/
def Room (s : State) : Prop :=
  ∀ i, i < s.count → ∀ x, s.head i = some x →
    x.sizeBytes = 0 ∨ s.quanta[i]! + (x.sizeBytes - 1) < 2^64

theorem fits_of_room (room : Room s) (initialFit : ∀ i, i < s.count → s.credit[i]! < 2^64)
    (v : Nat) : Fits s v := by
  intro i inside
  have init := initialFit i inside
  unfold balance
  cases h : s.head i with
  | none => exact init
  | some x =>
    have fit := room i inside x h
    change funding x.sizeBytes s.credit[i]! s.quanta[i]! (arrivals s v i) < 2^64
    induction arrivals s v i with
    | zero => exact init
    | succ k ih => rw [funding, grant]; split <;> omega

end RoundProof.Drr
