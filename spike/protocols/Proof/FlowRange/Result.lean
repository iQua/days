import Proof.FlowRange.Words
import Proof.FlowBound.Result

namespace FlowRangeProof
open Aeneas Aeneas.Std Result Protocols RustFlowRange FlowRngProof
open RustFlowRng.rngs.small
open RustFlowRange.distr.uniform.int.UniformIntU32.Insts.RandDistrUniformUniformSamplerU32
open RustFlowRange.U32.Insts.RandDistrUtilsWideningMultiplyU32PairU32U32
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private Xoshiro256 Xoshiro256.nextU32 randomRangeU32 calcBoundU32 from LeanGuard.Days.EcmpEventLog

private theorem size32 : UScalar.size .U32 = 2^32 := by
  rw [UScalar.size_def, UScalarTy.U32_numBits_eq]

private theorem left (x : U32) : core.num.U32.wrapping_add 0#u32 x = x := by
  rw [UScalar.eq_equiv, core.num.U32.wrapping_add_val_eq, size32]
  change (0 + x.val) % 2^32 = _
  rw [zero_add, Nat.mod_eq_of_lt ((U32.le_max x).trans_lt (by decide))]

private theorem right (x : U32) : core.num.U32.wrapping_sub x 0#u32 = x := by
  rw [UScalar.eq_equiv, core.num.U32.wrapping_sub_val_eq, size32]
  change (x.val + (2^32 - 0)) % 2^32 = _
  rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ((U32.le_max x).trans_lt (by decide))]

private theorem negate (x : U32) :
    (U32.wrapping_sub 0#u32 x).val = (2^32 - x.val) % 2^32 := by
  rw [U32.wrapping_sub_val_eq, size32, show (0#u32).val = 0 from rfl, zero_add]

private theorem increment (x b hi lo next : U32)
    (val : hi.val = x.val * b.val / 2^32) (pos : 0 < b.val) :
    ∃ y, hi + correction lo next = ok y ∧
      y.val = if 2^32 ≤ lo.val + next.val then hi.val + 1 else hi.val := by
  have less : hi.val < b.val := by
    rw [val, Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm b.val]
    exact Nat.mul_lt_mul_of_pos_right ((U32.le_max x).trans_lt (by decide)) pos
  have max := U32.le_max b
  have room : hi.val + (correction lo next).val ≤ U32.max := by
    rw [U32.max_eq, correction_eq]
    split <;> omega
  obtain ⟨y, run, eq⟩ := success (U32.add_spec room)
  refine ⟨y, run, ?_⟩
  rw [eq, correction_eq]
  split <;> omega

/-- The actual inclusive sampler on [0, upper]. The second draw changes
    the final state even when its carry is zero. -/
theorem sample (r : Xoshiro256) (upper : U32) :
    ∃ y, sample_single_inclusive generator borrow borrow 0#u32 upper (encode r) =
      ok (.Ok y, encode (randomRangeU32 r (upper.val+1)).2) ∧
      y.val = (randomRangeU32 r (upper.val+1)).1 := by
  let b := core.num.U32.wrapping_add upper 1#u32
  have nonneg : 0#u32 ≤ upper := Nat.zero_le _
  have bv : b.val = (upper.val + 1) % 2^32 := by
    rw [show b = core.num.U32.wrapping_add upper 1#u32 from rfl, core.num.U32.wrapping_add_val_eq, size32]
    rfl
  obtain ⟨x, first, raw⟩ := FlowRangeProof.draw r
  have max := U32.le_max upper
  by_cases full : upper.val + 1 = 2 ^ 32
  · have empty : b = 0#u32 := by rw [UScalar.eq_equiv, bv, full, Nat.mod_self]; rfl
    refine ⟨x, ?_, ?_⟩
    · unfold b at empty
      simp only [sample_single_inclusive, borrow, bind_ok, nonneg, ite_true, lift, right,
        empty, first, full, randomRangeU32, BEq.rfl, Bool.or_true]
      rfl
    · simp [full, randomRangeU32, raw]
  have small : upper.val+1 < 2^32 := by omega
  rw [Nat.mod_eq_of_lt small] at bv
  have pos : 0 < b.val := by omega
  have ne : b ≠ 0#u32 := fun h => pos.ne' (congrArg UScalar.val h)
  obtain ⟨hi, lo, wide, hv, lv⟩ := product x b
  have guard : lo > U32.wrapping_sub 0#u32 b ↔
      (Xoshiro256.nextU32 r).1 * (upper.val + 1) % 2^32 >
      (2^32 - (upper.val+1)) % 2^32 := by
    rw [gt_iff_lt, UScalar.lt_equiv, negate, lv, raw, bv]
  by_cases second : lo > U32.wrapping_sub 0#u32 b
  · obtain ⟨x', secondRun, raw'⟩ := FlowRangeProof.draw (Xoshiro256.nextU32 r).2
    obtain ⟨h, l, more, high, _⟩ := product x' b
    obtain ⟨y, add, yv⟩ := increment x b hi lo h hv pos
    refine ⟨y, ?_, ?_⟩
    · unfold b at ne wide more second
      unfold correction at add
      simp only [sample_single_inclusive, borrow, bind_ok, nonneg, ite_true, lift, right,
        ne, ite_false, first, RustFlowRange.core.num.U32.wrapping_neg, left, randomRangeU32,
        Nat.succ_ne_zero, beq_iff_eq, Bool.or_eq_true, full, false_or, guard.mp second,
        Aeneas.Std.uncurry, wide, second, secondRun, more, add]
    · rw [yv, hv, lv, high, raw, raw', bv]
      simp only [randomRangeU32, Nat.succ_ne_zero, beq_iff_eq, Bool.or_eq_true, false_or,
        ite_false, ite_true, full, guard.mp second]
  · refine ⟨hi, ?_, ?_⟩
    · have stay := mt guard.mpr second
      unfold b at ne wide second
      simp only [sample_single_inclusive, borrow, bind_ok, nonneg, ite_true, lift, right,
        ne, ite_false, first, RustFlowRange.core.num.U32.wrapping_neg, left,
        randomRangeU32, Nat.succ_ne_zero, beq_iff_eq, Bool.or_eq_true, full, false_or, stay,
        Aeneas.Std.uncurry, wide, second]
    · rw [hv, raw, bv]
      simp only [randomRangeU32, Nat.succ_ne_zero, beq_iff_eq, Bool.or_eq_true, false_or,
        ite_false, full, mt guard.mpr second]

private theorem word_lt (r : Xoshiro256) : (Xoshiro256.nextU32 r).1 < 2 ^ 32 := by
  obtain ⟨x, _, raw⟩ := FlowRangeProof.draw r
  rw [← raw]
  exact (U32.le_max x).trans_lt (by decide)

/-- A product in the last output bucket cannot trigger the extra draw. -/
theorem in_range (r : Xoshiro256) (b : Nat) (lo : 0 < b) (limit : b ≤ 2 ^ 32) :
    (randomRangeU32 r b).1 < b := by
  have raw := word_lt r
  by_cases full : b = 2 ^ 32
  · simp [randomRangeU32, full]
    exact raw
  have high : (Xoshiro256.nextU32 r).1 * b / 2^32 < b := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm b]
    exact Nat.mul_lt_mul_of_pos_right raw lo
  have last := Nat.mul_le_mul_right b raw
  rw [Nat.succ_mul] at last
  have identity := Nat.mod_add_div ((Xoshiro256.nextU32 r).1 * b) (2^32)
  simp only [randomRangeU32, Bool.or_eq_true, beq_iff_eq, lo.ne', full, false_or,
    ite_false, Nat.mod_eq_of_lt (show 2^32 - b < 2^32 by omega)]
  split
  · split <;> omega
  · exact high

theorem range (r : Xoshiro256) (b : Nat) (lo : 0 < b) (limit : b ≤ 2 ^ 32) :
    ∃ upper y : U32, upper.val + 1 = b ∧
      sample_single_inclusive generator borrow borrow 0#u32 upper (encode r) =
        ok (.Ok y, encode (randomRangeU32 r b).2) ∧
      y.val = (randomRangeU32 r b).1 ∧ y.val < b := by
  let u := U32.ofNatCore (b-1) (by rw [UScalarTy.U32_numBits_eq]; omega)
  have eq : u.val + 1 = b := by simp [u]; omega
  obtain ⟨y, run, val⟩ := sample r u
  rw [eq] at run val
  exact ⟨u, y, eq, run, val, val ▸ in_range r b lo limit⟩

/-- Composition of the extracted bound and sampler at a chunk refill.
    The caller decides when to refill and how to consume the chunk. -/
theorem shuffle_sample (r : Xoshiro256) (len i : Nat)
    (small : len < 2^32 - 1) (inside : i < len) :
    ∃ (m p upper y : U32) (c : U8), m.val = i + 1 ∧
      RustFlowBound.seq.increasing_uniform.calculate_bound_u32 m = ok (p, c) ∧
      calcBoundU32 (i+1) = (p.val, c.val) ∧ 0 < c.val ∧ c.val < 13 ∧
      upper.val + 1 = p.val ∧
      sample_single_inclusive generator borrow borrow 0#u32 upper (encode r) =
        ok (.Ok y, encode (randomRangeU32 r p.val).2) ∧
      y.val = (randomRangeU32 r p.val).1 ∧ y.val < p.val := by
  obtain ⟨m, p, c, mv, bound, pc, pos, count, lt, _⟩ :=
    FlowBoundProof.shuffle_bound len i small inside
  obtain ⟨upper, y, eq, run, val, fits⟩ := FlowRangeProof.range r p.val pos
    ((U32.le_max p).trans (by decide))
  exact ⟨m, p, upper, y, c, mv, bound, pc, count, lt, eq, run, val, fits⟩

end FlowRangeProof
