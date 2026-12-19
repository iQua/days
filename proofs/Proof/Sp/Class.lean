import Proof.Sp.Order
import Proof.Time.Funs
import Proof.Words

/-! The class and service level shared by live insertion, admission, and
the initial and live SP records. The service table and PFC class are independent. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics

abbrev Entry := FlowDescriptor × PacketDescriptor

def table (t : Slice U64) : List Nat := t.val.map UScalar.val

def packet (p : PacketDescriptor) : Packet := ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

def level (t : Slice U64) (x : Entry) : Nat := SpSpec.priority (table t) x.2.flow.val

def ids (xs : List Entry) : List PayloadId := xs.map fun x => x.2.id

theorem widen (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have bound : x.val < 2 ^ System.Platform.numBits := BitVec.isLt x.bv
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega

theorem scheduler_class_refines (flow : FlowId) (count : Usize) :
    if count.val = 0 then scheduler_class flow count = ok none
    else ∃ k, scheduler_class flow count = ok (some k) ∧ k.val < count.val ∧
      k.val = flow.val % count.val := by
  simp only [scheduler_class, UScalar.eq_equiv, show (0#usize).val = 0 from rfl]
  split
  · rfl
  · rename_i nz
    have nw : (UScalar.cast .U64 count).val ≠ 0 := by rwa [widen]
    obtain ⟨k, h, hv⟩ := Protocols.success (U64.rem_spec flow nw)
    rw [widen] at hv
    have small : k.val < count.val := hv ▸ Nat.mod_lt flow.val (Nat.pos_of_ne_zero nz)
    have bound : count.val < 2 ^ System.Platform.numBits := BitVec.isLt count.bv
    have val : (UScalar.cast .Usize k).val = k.val := by
      rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    refine ⟨UScalar.cast .Usize k, ?_, by omega, val.trans hv⟩
    simp only [h, lift, bind_ok]

theorem classify {t : Slice U64} (valid : t.val ≠ []) (flow : FlowId) :
    ∃ k v, scheduler_class flow t.len = ok (some k) ∧ Slice.index_usize t k = ok v ∧
      k.val = flow.val % (table t).length ∧ k.val < (table t).length ∧
      v.val = SpSpec.priority (table t) flow.val := by
  have h := scheduler_class_refines flow t.len
  have nz : t.len.val ≠ 0 := by simp [valid]
  rw [ite_eq_right nz] at h
  obtain ⟨k, call, bound, eq⟩ := h
  rw [Slice.len_val, Slice.length] at bound eq
  obtain ⟨v, get, val⟩ := Protocols.success (Slice.index_usize_spec t k bound)
  refine ⟨k, v, call, get, by simpa [table] using eq, by simpa [table] using bound, ?_⟩
  simp [SpSpec.priority, table, List.getD, ← eq, List.getElem?_eq_getElem bound, val]

theorem empty_class {t : Slice U64} (empty : t.val = []) (flow : FlowId) :
    scheduler_class flow t.len = ok none := by
  simpa [Slice.len_val, Slice.length, empty] using scheduler_class_refines flow t.len

end SpProof
