import Proof.Time.Funs
import Proof.RoundRobin.Loop
import Proof.RoundRobin.WrrBound

namespace RoundProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustTime.image (PacketDescriptor)

def values (xs : Vec U64) : List Nat := xs.val.map (·.val)

theorem length_eq (xs : Vec U64) : (values xs).length = xs.len.val := by
  rw [values, List.length_map, Vec.len_val]

theorem at_word (xs : Vec U64) (i : Nat) (lt : i < xs.len.val) :
    ∃ w : U64, xs.val[i]? = some w ∧ (values xs).toArray[i]! = w.val := by
  have inside : i < xs.val.length := by rwa [Vec.len_val] at lt
  refine ⟨xs.val[i], getElem?_pos xs.val i inside, ?_⟩
  rw [List.getElem!_toArray, getElem!_pos _ i (by rwa [length_eq])]
  exact List.getElem_map ..

theorem values_fit (xs : Vec U64) (i : Nat) (lt : i < xs.len.val) :
    (values xs).toArray[i]! < 2^64 := by
  obtain ⟨w, _, value⟩ := at_word xs i lt
  rw [value]
  exact BitVec.isLt w.bv

theorem class_word (n : Usize) (i : Nat) (inside : i < n.val) : ∃ x : Usize, x.val = i :=
  ⟨Usize.ofNatCore i (inside.trans (BitVec.isLt n.bv)), rfl⟩

theorem class_count_bound (n : Usize) : n.val < 2^64 := by
  have h : n.val < 2 ^ System.Platform.numBits := BitVec.isLt n.bv
  rcases System.Platform.numBits_eq with h' | h' <;> rw [h'] at h <;> omega

theorem cursor_step (i n : Usize) (lt : i.val < n.val) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 ∧
      (if next.val = n.val then 0 else next.val) = (i.val + 1) % n.val ∧
      (UScalar.cast .U64 i).val = i.val := by
  have one : (1#usize).val = 1 := by simp
  have hi : i.val + (1#usize).val ≤ Usize.max := by
    have bound : n.val ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨next, op, eq⟩ := Protocols.success (Usize.add_spec hi)
  rw [one] at eq
  refine ⟨next, op, eq, ?_, ?_⟩
  · rw [eq]
    split
    · rename_i hit
      rw [hit, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (class_count_bound i)]

theorem quota_step (count weight : U64) (okQuota : count.val < weight.val) :
    ∃ next, count + 1#u64 = ok next ∧ next.val = count.val + 1 := by
  have hi : count.val + (1#u64).val ≤ U64.max := by
    have bound := U64.le_max weight
    rw [show (1#u64).val = 1 from rfl, U64.max_eq]
    omega
  exact Protocols.success (U64.add_spec hi)


theorem widen (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (class_count_bound x)]

theorem narrow {x : U64} {n : Usize} (h : x.val < n.val) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt (h.trans (BitVec.isLt n.bv))]

theorem word (xs : Vec U64) (i : Usize) (lt : i.val < xs.len.val) :
    ∃ w : U64, xs.index_usize i = ok w ∧ (values xs).toArray[i.val]! = w.val := by
  have bound : i.val < xs.length := by rwa [Vec.len_val] at lt
  obtain ⟨w, get, rfl⟩ := Protocols.success (Vec.index_usize_spec xs i bound)
  refine ⟨_, get, ?_⟩
  rw [List.getElem!_toArray, getElem!_pos _ i.val (by rwa [length_eq])]
  exact List.getElem_map ..

theorem values_set (xs : Vec U64) (i : Usize) (w : U64) :
    values (xs.set i w) = (values xs).set i.val w.val := by
  simp [values, List.map_set]

theorem array_set (xs : Vec U64) (i : Usize) (w : U64) (_lt : i.val < xs.len.val) :
    (values (xs.set i w)).toArray = (values xs).toArray.set! i.val w.val := by
  simp [values_set, Array.set!]

theorem same_length (xs : Vec U64) (i : Usize) (w : U64) :
    (xs.set i w).len.val = xs.len.val := by simp

def packet (p : PacketDescriptor) : Packet :=
  ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

def modelHeads (xs : Slice PacketDescriptor) (n : Usize) : Head :=
  heads n.val (xs.val.map packet)

end RoundProof
