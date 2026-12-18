import Proof.Round.Head

namespace RoundProof

open Aeneas Aeneas.Std Result RustRound.image
open LeanGuard.Days
open private LeanGuard.Days.Semantics.classHeads from LeanGuard.Days.Semantics

abbrev Head := Nat → Option Semantics.Packet

def modelHeads (xs : Slice PacketDescriptor) (n : Usize) : Head :=
  fun i => (LeanGuard.Days.Semantics.classHeads n.val (xs.val.map packet))[i]!

def returned (xs : Slice PacketDescriptor) (o : Option Usize) : Option Semantics.Packet :=
  (o.bind fun i => xs.val[i.val]?).map packet

/-- One interface for both generated callbacks. Only valid class indices
    are observed by either algorithm. The ordered slice contains exactly
    the candidates that survived eligibility filtering. -/
def Heads (xs : Slice PacketDescriptor) (n : Usize) (heads : Head) : Prop :=
  ∀ i : Usize, i.val < n.val → ∃ j,
    drrHead (xs, n) i = ok j ∧ wrrHead xs n i = ok j ∧
    j.map (·.val) = xs.val.findIdx? (belongs n i) ∧ returned xs j = heads i.val

theorem head_size (n : Nat) (xs : List Semantics.Packet) :
    (LeanGuard.Days.Semantics.classHeads n xs).size = n := by
  unfold LeanGuard.Days.Semantics.classHeads
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, _root_.Array.size_setIfInBounds, ih]

theorem heads_refine (xs : Slice PacketDescriptor) (n : Usize) :
    Heads xs n (modelHeads xs n) := by
  intro i valid
  obtain ⟨j, drr, wrr, found⟩ := head_index_refines xs n i
  refine ⟨j, drr, wrr, found, ?_⟩
  unfold returned modelHeads
  rw [← show xs.val.find? (belongs n i) = j.bind (fun k => xs.val[k.val]?) by
    rw [List.find?_eq_bind_findIdx?_getElem?, ← found]; cases j <;> rfl, first_eligible]
  have bound : i.val < (LeanGuard.Days.Semantics.classHeads n.val (xs.val.map packet)).size := by
    rwa [head_size]
  rw [getElem?_pos (LeanGuard.Days.Semantics.classHeads n.val (xs.val.map packet)) i.val bound,
    getElem!_pos (LeanGuard.Days.Semantics.classHeads n.val (xs.val.map packet)) i.val bound]
  rfl

private theorem index_word (n : Usize) (i : Nat) (lt : i < n.val) : ∃ k : Usize, k.val = i :=
  ⟨Usize.ofNatCore i (lt.trans (BitVec.isLt n.bv)), rfl⟩

variable {xs : Slice PacketDescriptor} {n : Usize} {heads : Head}

theorem heads_agree_on (okHeads : Heads xs n heads) (i : Nat) (lt : i < n.val) :
    heads i = modelHeads xs n i := by
  obtain ⟨j, rfl⟩ := index_word n i lt
  obtain ⟨o, actual, _, _, left⟩ := okHeads j lt
  obtain ⟨p, model, _, _, right⟩ := heads_refine xs n j lt
  rw [actual, Result.ok.injEq] at model
  subst p
  exact left.symm.trans right

theorem class_available (okHeads : Heads xs n heads) (count : 0 < n.val)
    (somePacket : xs.val ≠ []) :
    ∃ i, i < n.val ∧ ∃ p, heads i = some p := by
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil xs.val somePacket
  have lt : Semantics.packetClass (packet x) n.val < n.val := Nat.mod_lt _ count
  obtain ⟨i, eq⟩ := index_word n _ lt
  rw [← eq] at lt
  refine ⟨i.val, lt, ?_⟩
  obtain ⟨o, _, _, first, got⟩ := okHeads i lt
  have hit : (xs.val.find? (belongs n i)).isSome := by
    exact List.find?_isSome.mpr ⟨x, m, by simp [belongs, ← eq, lt]⟩
  have result : heads i.val = (xs.val.find? (belongs n i)).map packet := by
    rw [← got, List.find?_eq_bind_findIdx?_getElem?, ← first]
    cases o <;> rfl
  rw [result]
  cases h : xs.val.find? (belongs n i) with
  | some p => exact ⟨packet p, rfl⟩
  | none => rw [h] at hit; contradiction

end RoundProof
