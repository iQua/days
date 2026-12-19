import Proof.RoundRobin.Words

/-! At absolute visit t, every conditional grant up to t / count
has been tried. During a wrap, only indices below the loop cursor
have seen the next grant. -/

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

structure Progress (s : State) (t : Nat) (d : Vec U64) (i : Nat) : Prop where
  width : d.len.val = s.count
  atClass : ∀ j, j < s.count →
    (values d).toArray[j]! = if j < i then balance s (t+1) j else balance s t j

variable {s : State} {t v : Nat} {p : Packet} {d q : Vec U64} {xs : Slice PacketDescriptor}

theorem fixed_initial (q d : Vec U64) (u : U64) (xs : Slice PacketDescriptor) :
    Fixed (initial (values q) (values d) u.val (xs.val.map packet)) q xs := by
  simp only [initial, length_eq]
  constructor <;> rfl

theorem holds_initial {u : U64} (xs : Slice PacketDescriptor)
    (wf : WellFormed (values q) (values d) u.val) :
    Holds (initial (values q) (values d) u.val (xs.val.map packet)) u.val d := by
  refine ⟨(length_eq d).symm.trans wf.2.1, ?_⟩
  intro j _
  simp only [balance, initial, Nat.div_eq_of_lt wf.1]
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

theorem Holds.next (h : Holds s t d) (more : (t+1) % s.count ≠ 0) : Holds s (t+1) d := by
  refine ⟨h.width, ?_⟩
  intro j lt
  rw [h.atClass j lt]
  simp only [balance, Nat.succ_div_of_mod_ne_zero more]

theorem Holds.start (h : Holds s t d) : Progress s t d 0 :=
  ⟨h.width, fun j lt => by simpa using h.atClass j lt⟩

theorem Progress.done {i : Nat} (h : Progress s t d i) (stop : s.count ≤ i) :
    Holds s (t+1) d :=
  ⟨h.width, fun j lt => by simpa [lt.trans_le stop] using h.atClass j lt⟩

theorem Progress.keep {i : Nat} (h : Progress s t d i)
    (same : balance s (t+1) i = balance s t i) : Progress s t d (i+1) := by
  refine ⟨h.width, ?_⟩
  intro j lt
  rw [h.atClass j lt]
  by_cases eq : j = i
  · simp [eq, same]
  · split_ifs <;> first | rfl | omega

theorem Progress.write {i : Usize} (h : Progress s t d i.val) (lt : i.val < s.count)
    {w : U64} (value : w.val = balance s (t+1) i.val) : Progress s t (d.set i w) (i.val+1) := by
  refine ⟨(same_length _ _ _).trans h.width, ?_⟩
  intro j inside
  rw [array_set _ _ _ (by rwa [h.width])]
  by_cases eq : i.val = j
  · subst j
    rw [_root_.Array.getElem!_set!_self _ _ _ (by rwa [List.size_toArray, length_eq, h.width])]
    simp [value]
  rw [_root_.Array.getElem!_set!_ne _ _ _ _ eq, h.atClass j inside]
  split_ifs <;> first | rfl | omega

theorem after_wrap (wrap : (t+1) % s.count = 0) {i : Nat} (hit : s.head i = some p) :
    balance s (t+1) i = grant p.sizeBytes s.quanta[i]! (balance s t i) := by
  simp only [balance, hit, Nat.succ_div_of_mod_eq_zero wrap, funding]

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
    change funding x.sizeBytes s.credit[i]! s.quanta[i]! (v / s.count) < 2^64
    induction v / s.count with
    | zero => exact init
    | succ k ih => rw [funding, grant]; split <;> omega

end RoundProof.Drr
