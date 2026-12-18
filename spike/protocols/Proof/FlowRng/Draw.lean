import Proof.FlowRng.Funs
import Proof.Ecmp.Words
import Batteries.Tactic.OpenPrivate

namespace FlowRngProof
open Aeneas Aeneas.Std Result RustFlowRng
open RustFlowRng.rngs.small
open RustFlowRng.rngs.xoshiro256plusplus.Xoshiro256PlusPlus.Insts.Rand_coreTryRngNever
open RustFlowRng.rngs.xoshiro256plusplus.Xoshiro256PlusPlus.Insts.Rand_coreSeedable_rngSeedableRngArrayU832
open LeanGuard.Days LeanGuard.Days.MechanismEventLog.EcmpLog
open private Xoshiro256 Xoshiro256.mk Xoshiro256.s0 Xoshiro256.s1 Xoshiro256.s2
  Xoshiro256.s3 Xoshiro256.seedFromU64 Xoshiro256.nextU64 Xoshiro256.nextU32 rotl64
  from LeanGuard.Days.EcmpEventLog

def word (n : UInt64) : U64 := ⟨n.toBitVec⟩

def pack (a b c d : U64) : SmallRng := ⟨Aeneas.Std.Array.make 4#usize [a,b,c,d]⟩

def encode (r : Xoshiro256) : SmallRng :=
  pack (word (Xoshiro256.s0 r)) (word (Xoshiro256.s1 r)) (word (Xoshiro256.s2 r)) (word (Xoshiro256.s3 r))

theorem next_u64 (r : Xoshiro256) :
    try_next_u64 (encode r) =
      ok (.Ok (word (Xoshiro256.nextU64 r).1), encode (Xoshiro256.nextU64 r).2) := by
  have sh (a : U64) : (a <<< 17#i32 : Result U64) = ok ⟨a.bv <<< 17⟩ := rfl
  cases r
  simp [try_next_u64, encode, pack, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.update, lift, sh,
    RustFlowRng.rngs.xoshiro256plusplus.Xoshiro256PlusPlus.mk.injEq, Aeneas.Std.Array.eq_iff, Xoshiro256.nextU64]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem next_u32 (r : Xoshiro256) :
    ∃ v, try_next_u32 (encode r) =
      ok (.Ok v, encode (Xoshiro256.nextU32 r).2) ∧ v.val = (Xoshiro256.nextU32 r).1 := by
  let x := (Xoshiro256.nextU64 r).1
  refine ⟨UScalar.cast .U32 (word (x >>> 32)), ?_, ?_⟩
  · simp only [try_next_u32, next_u64, bind_ok, Xoshiro256.nextU32]
    have sh (a : UInt64) : (word a >>> 32#i32 : Result U64) = ok (word (a >>> 32)) := rfl
    simp [rngs.xoshiro256plusplus.TryRngXoshiro256PlusPlusNever.try_next_u32.closure.Insts.CoreOpsFunctionFnOnceTupleU64U32,
      rngs.xoshiro256plusplus.TryRngXoshiro256PlusPlusNever.try_next_u32.closure.Insts.CoreOpsFunctionFnOnceTupleU64U32.call_once,
      sh, x]
  · change (UScalar.cast .U32 (word (x >>> 32))).val = (x >>> 32).toNat
    rw [UScalar.cast_val_eq]
    change (x >>> 32).toNat % (2 ^ 32) = (x >>> 32).toNat
    rw [Nat.mod_eq_of_lt]
    rw [UInt64.toNat_shiftRight]
    change x.toNat >>> 32 < 2 ^ 32
    rw [Nat.shiftRight_eq_div_pow]
    have : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    omega

end FlowRngProof
