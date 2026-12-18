import Proof.Round.Funs
import Proof.Words
import LeanGuard.Days.Scheduler
import Batteries.Tactic.OpenPrivate

namespace RoundProof

open Aeneas Aeneas.Std Result RustRound.image RustRound.scalar
open LeanGuard.Days

abbrev drrGuard :=
  scheduler_select_position.closure.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once
abbrev wrrGuard :=
  scheduler_select_position.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once

abbrev drrTest : core.ops.function.FnMut (Usize × Usize) PacketDescriptor Bool :=
  scheduler_select_position.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared4PacketDescriptorBool
abbrev wrrTest : core.ops.function.FnMut (Usize × Usize) PacketDescriptor Bool :=
  scheduler_select_position.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2PacketDescriptorBool
abbrev drrHead :=
  scheduler_select_position.closure_1.Insts.CoreOpsFunctionFnTupleUsizeOptionUsize.call

def packet (p : PacketDescriptor) : Semantics.Packet :=
  ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

def belongs (count i : Usize) (p : PacketDescriptor) : Bool :=
  decide (Semantics.packetClass (packet p) count.val = i.val ∧ i.val < count.val)

theorem cursor_refines (count i : Usize) :
    drrGuard count i = ok (decide (i.val < count.val)) ∧
    wrrGuard count i = ok (decide (i.val < count.val)) := by
  exact ⟨rfl, rfl⟩

private theorem widen_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have bound : x.val < 2 ^ System.Platform.numBits := BitVec.isLt x.bv
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega

theorem scheduler_class_refines (flow : U64) (count : Usize) (id bytes : Nat) :
    if count.val = 0 then scheduler_class flow count = ok none
    else ∃ k, scheduler_class flow count = ok (some k) ∧ k.val < count.val ∧
      k.val = Semantics.packetClass ⟨id, flow.val, bytes⟩ count.val := by
  simp only [scheduler_class, scheduler_class_loop,
    RustRound.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    RustRound.core.result.Result.ok, lift, bind_ok,
    RustRound.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    RustRound.core.option.Option.Insts.CoreOpsTry_traitTry.branch_loop, UScalar.eq_equiv,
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
    simp only [h, bind_ok, RustRound.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      lift]

theorem test_refines (count i : Usize) (p : PacketDescriptor) :
    drrTest.call_mut (count, i) p = ok (belongs count i p, (count, i)) ∧
    wrrTest.call_mut (count, i) p = ok (belongs count i p, (count, i)) := by
  have cls := scheduler_class_refines p.flow count p.id.val p.size_bytes.val
  suffices h : drrTest.call_mut (count, i) p = ok (belongs count i p, (count, i)) by
    exact ⟨h, h⟩
  change (do
      let o ← scheduler_class p.flow count
      let b ← RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq
        core.cmp.PartialEqUsize o (some i)
      ok (b, count, i)) = _
  simp only [belongs, packet]
  split at cls
  · rename_i zero
    simp [cls, zero, RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq_loop]
    change ¬(1#isize).val = 0
    simp
  · obtain ⟨k, found, small, eq⟩ := cls
    have iff : (Semantics.packetClass (packet p) count.val = i.val ∧ i.val < count.val) ↔
        k.val = i.val := by unfold packet; omega
    simp only [packet] at iff
    simp only [found, bind_tc_ok, RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq_loop,
      core.cmp.impls.PartialEqUsize.eq, liftFun2,
      UScalar.eq_equiv, iff]

end RoundProof
