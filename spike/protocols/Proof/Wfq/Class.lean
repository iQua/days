import Proof.Wfq.Advance
import Proof.Words

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image
open LeanGuard.Days

def packet (p : PacketDescriptor) : Semantics.Packet :=
  ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

def classId (s : WfqSchedulerState) (p : PacketDescriptor) : Nat :=
  Semantics.packetClass (packet p) s.weights.val.length

theorem widen_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have bound : x.val < 2 ^ System.Platform.numBits := BitVec.isLt x.bv
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega

theorem scheduler_class_refines (flow : U64) (count : Usize) (id bytes : Nat) :
    if count.val = 0 then scheduler_class flow count = ok none
    else ∃ k, scheduler_class flow count = ok (some k) ∧ k.val < count.val ∧
      k.val = Semantics.packetClass ⟨id, flow.val, bytes⟩ count.val := by
  simp only [scheduler_class,
    RustWfq.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    RustWfq.core.result.Result.ok, lift, bind_ok,
    RustWfq.core.option.Option.Insts.CoreOpsTry_traitTry.branch, UScalar.eq_equiv,
    widen_val, show (0#u64).val = 0 from rfl]
  split
  · rfl
  · rename_i nz
    have nw : (UScalar.cast .U64 count).val ≠ 0 := by rwa [widen_val]
    obtain ⟨k, h, hv⟩ := Protocols.success (U64.rem_spec flow nw)
    rw [widen_val] at hv
    have small : k.val < count.val := hv ▸ Nat.mod_lt flow.val (Nat.pos_of_ne_zero nz)
    have bound : count.val < 2 ^ System.Platform.numBits := BitVec.isLt count.bv
    have val : (UScalar.cast .Usize k).val = k.val := by
      rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    refine ⟨UScalar.cast .Usize k, ?_, by omega, val.trans hv⟩
    simp only [h, bind_ok, RustWfq.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      lift]

theorem class_exists (s : WfqSchedulerState) (p : PacketDescriptor)
    (nonempty : 0 < s.weights.val.length) :
    ∃ k, scheduler_class p.flow s.weights.len = ok (some k) ∧ k.val < s.weights.val.length ∧
      k.val = classId s p := by
  have pick := scheduler_class_refines p.flow s.weights.len p.id.val p.size_bytes.val
  have len : s.weights.len.val = s.weights.val.length := alloc.vec.Vec.len_val _
  rw [ite_eq_right (by omega), len] at pick
  exact pick

end WfqProof
