import Proof.DcqcnHost.Bridge

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

/-- The two timer calculations widen before multiplying and adding. Even
    three independent u64 words cannot overflow this u128 expression. -/
theorem wide_bound {x y z : Nat} (hx : x ≤ maxU64) (hy : y ≤ maxU64) (hz : z ≤ maxU64) :
    x * y + z ≤ U128.max := by
  rw [U128.max_eq]
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul hx hy) hz) (by decide)

/-- The narrowing followed by `unwrap_or` saturates on the error branch.
    In particular the successful cast never discards any high bits. -/
theorem try_from_saturates (x : U128) :
    ∃ r, RustDcqcnHost.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok r ∧
      (core.result.Result.unwrap_or r core.num.U64.MAX).val = min maxU64 x.val := by
  unfold RustDcqcnHost.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  simp only [gt_iff_lt, UScalar.lt_equiv, lift, bind_ok]
  split
  · rename_i h
    change maxU64 < x.val at h
    refine ⟨_, rfl, ?_⟩
    rw [core.result.Result.unwrap_or_err, max_val, min_eq_left h.le]
  · rename_i h
    change ¬ maxU64 < x.val at h
    refine ⟨_, rfl, ?_⟩
    rw [core.result.Result.unwrap_or_ok, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
      Nat.mod_eq_of_lt (by unfold maxU64 at h; omega), min_eq_right (Nat.le_of_not_gt h)]

end DcqcnHostProof
