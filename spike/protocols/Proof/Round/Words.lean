import Proof.Round.Loop
import Proof.Round.WrrBound

namespace RoundProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustRound.image (PacketDescriptor)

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

theorem head_position (xs : Slice PacketDescriptor) (n : Usize)
    (i : Nat) (p : Packet) (inside : i < n.val) (live : modelHeads xs n i = some p) :
    ∃ c j x, c.val = i ∧ drrHead (xs, n) c = ok (some j) ∧
      wrrHead xs n c = ok (some j) ∧ xs.val[j.val]? = some x ∧ packet x = p ∧
      xs.val.findIdx? (belongs n c) = some j.val := by
  obtain ⟨c, rfl⟩ := class_word n i inside
  obtain ⟨o, drr, wrr, idx, found⟩ := heads_refine xs n c inside
  rw [live] at found
  cases o with
  | none => contradiction
  | some j =>
    simp only [returned, Option.bind_some, Option.map_eq_some_iff] at found
    obtain ⟨x, mem, eq⟩ := found
    exact ⟨c, j, x, rfl, drr, wrr, mem, eq, idx.symm⟩

/-- The type conversion and the two filters target the 64-bit executor. -/
theorem guard_word (platform : System.Platform.numBits = 64) (n : Usize) (cursor : U64) :
    ∃ i, RustRound.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from cursor =
        ok (.Ok i) ∧ i.val = cursor.val ∧
      drrGuard n i = ok (decide (cursor.val < n.val)) ∧
      wrrGuard n i = ok (decide (cursor.val < n.val)) := by
  let i := UScalar.cast .Usize cursor
  have value : i.val = cursor.val := by
    have fit : cursor.val < 2^64 := BitVec.isLt cursor.bv
    rw [show i = UScalar.cast .Usize cursor from rfl,
      UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform, Nat.mod_eq_of_lt fit]
  refine ⟨i, ?_, value, ?_⟩
  · simp only [RustRound.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok, i]
  rw [← value]
  exact cursor_refines n i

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

end RoundProof
