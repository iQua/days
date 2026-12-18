import Proof.FlowRange.Funs
import Proof.FlowRng.Result

namespace FlowRangeProof
open Aeneas Aeneas.Std Result Protocols RustFlowRange FlowRngProof
open RustFlowRng.rngs.small RustFlowRng.rngs.small.SmallRng.Insts.Rand_coreTryRngNever
open RustFlowRange.distr.uniform.int.UniformIntU32.Insts.RandDistrUniformUniformSamplerU32
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private Xoshiro256 Xoshiro256.nextU32 randomRangeU32 from LeanGuard.Days.EcmpEventLog
open RustFlowRange.U32.Insts.RandDistrUtilsWideningMultiplyU32PairU32U32

/-- Infallible rand_core dispatch at the concrete SmallRng instance.
    The sampler never calls fill_bytes. -/
def generator : rand_core.Rng SmallRng where
  TryRngSelfNeverInst := {
    coreerrorErrorInst := ⟨⟨fun e _ => nomatch e⟩, ⟨fun e _ => nomatch e⟩⟩
    try_next_u32 := try_next_u32
    try_next_u64 := try_next_u64
    try_fill_bytes := fun _ _ => fail .undef
  }
  next_u32 s := do
    let (out, s) ← try_next_u32 s
    match out with
    | .Ok x => ok (x, s)
    | .Err e => nomatch e
  next_u64 s := do
    let (out, s) ← try_next_u64 s
    match out with
    | .Ok x => ok (x, s)
    | .Err e => nomatch e
  fill_bytes _ _ := fail .undef

def borrow : distr.uniform.SampleBorrow U32 U32 := ⟨ok⟩

theorem draw (r : Xoshiro256) :
    ∃ x, rng.RngExt.random.default (rng.RngExt.Blanket generator)
      distr.StandardUniform.Insts.RandDistrDistributionDistributionU32 (encode r) =
        ok (x, encode (Xoshiro256.nextU32 r).2) ∧ x.val = (Xoshiro256.nextU32 r).1 := by
  obtain ⟨x, run, hv⟩ := small_u32 r
  refine ⟨x, ?_, hv⟩
  change generator.next_u32 (encode r) = _
  simp [generator, run]

theorem product (x b : U32) :
    ∃ hi lo, wmul x b = ok (hi, lo) ∧ hi.val = x.val * b.val / 2^32 ∧
      lo.val = x.val * b.val % 2^32 := by
  have widen (a : U32) : (UScalar.cast .U64 a).val = a.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
    exact (U32.le_max a).trans_lt (by decide)
  have fits : (UScalar.cast .U64 x).val * (UScalar.cast .U64 b).val ≤ U64.max := by
    rw [widen, widen, U64.max_eq]
    exact (Nat.mul_le_mul (U32.le_max x) (U32.le_max b)).trans (by decide)
  obtain ⟨p, mul, pv⟩ := success (U64.mul_spec fits)
  obtain ⟨s, sh, sv, _⟩ :=
    success (U64.ShiftRight_IScalar_spec p 32#i32 (by decide) (by decide))
  rw [widen, widen] at pv
  change s.val = p.val >>> 32 at sv
  refine ⟨UScalar.cast .U32 s, UScalar.cast .U32 p, ?_, ?_, ?_⟩
  · simp only [wmul, lift, bind_ok, mul, sh]
  · have small := U64.le_max p
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, sv, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), pv]
  · rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, pv]

def correction (lo hi : U32) : U32 :=
  UScalar.cast_fromBool .U32 (core.option.Option.is_none (lo.checked_add hi))

theorem correction_eq (lo hi : U32) :
    (correction lo hi).val = if 2^32 ≤ lo.val + hi.val then 1 else 0 := by
  have h := U32.checked_add_bv_spec lo hi
  rw [U32.max_eq] at h
  rw [correction, UScalar.cast_fromBool_val_eq]
  split at h
  · rename_i z hz
    rw [hz, ite_eq_right (by omega)]
    rfl
  · rename_i hz
    rw [hz, ite_eq_left (by omega)]
    rfl

end FlowRangeProof
