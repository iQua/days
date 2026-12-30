import Aeneas
import Proof.Words

/-!
# The operations of the machine words, as equations of numbers

Each lemma gives the result of one operation, if the numbers fit. The bounds are written out, so that `omega` reads them.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols

theorem u64_lt (x : U64) : x.val < 18446744073709551616 := by scalar_tac
theorem u32_lt (x : U32) : x.val < 4294967296 := by scalar_tac

theorem add64 {x y : U64} (h : x.val + y.val < 18446744073709551616) : ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  success (U64.add_spec (by scalar_tac))

theorem sub64 {x y : U64} (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, run, value, _⟩ := success (U64.sub_spec h)
  exact ⟨z, run, value⟩

theorem mul64 {x y : U64} (h : x.val * y.val < 18446744073709551616) : ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  success (U64.mul_spec (by scalar_tac))

theorem div64 (x : U64) {y : U64} (h : y.val ≠ 0) : ∃ z, x / y = ok z ∧ z.val = x.val / y.val :=
  success (U64.div_spec x h)

theorem rem64 (x : U64) {y : U64} (h : y.val ≠ 0) : ∃ z, x % y = ok z ∧ z.val = x.val % y.val := by
  obtain ⟨z, run, value⟩ := success (U64.rem_spec x h)
  exact ⟨z, run, value⟩

theorem mul128 {x y : U128} (h : x.val * y.val < 340282366920938463463374607431768211456) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  success (U128.mul_spec (by scalar_tac))

theorem add128 {x y : U128} (h : x.val + y.val < 340282366920938463463374607431768211456) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  success (U128.add_spec (by scalar_tac))

theorem div128 (x : U128) {y : U128} (h : y.val ≠ 0) : ∃ z, x / y = ok z ∧ z.val = x.val / y.val :=
  success (U128.div_spec x h)

theorem wide (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

theorem wide32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

theorem narrow {x : U128} (h : x.val < 18446744073709551616) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

theorem narrow32 {x : U64} (h : x.val < 4294967296) : (UScalar.cast .U32 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

theorem sat64 (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq,
    Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

theorem max64 (x y : U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := core.cmp.impls.OrdU64.max_val x y
theorem min64 (x y : U64) : (core.cmp.impls.OrdU64.min x y).val = min x.val y.val := core.cmp.impls.OrdU64.min_val x y

/-! ## Signed words -/

theorem signed {x : U64} (h : x.val < 9223372036854775808) : (UScalar.hcast .I64 x).val = (x.val : Int) := by
  have := UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
  simpa only [lift, WP.spec_ok] using this

theorem unsigned {x : I64} (h : 0 ≤ x.val) : (IScalar.hcast .U64 x).val = x.val.toNat := by
  have := IScalar.hcast_inBounds_spec .U64 x (by constructor <;> scalar_tac)
  simp only [lift, WP.spec_ok] at this
  omega

theorem addI {x y : I64} (low : -9223372036854775808 ≤ x.val + y.val) (high : x.val + y.val < 9223372036854775808) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  success (I64.add_spec (by scalar_tac) (by scalar_tac))

theorem subI {x y : I64} (low : -9223372036854775808 ≤ x.val - y.val) (high : x.val - y.val < 9223372036854775808) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val :=
  success (I64.sub_spec (by scalar_tac) (by scalar_tac))

theorem u16_lt (x : U16) : x.val < 65536 := by scalar_tac

theorem lt_of_not_ge {t : UScalarTy} {x y : UScalar t} (h : ¬ x >= y) : x.val < y.val :=
  Nat.lt_of_not_le fun z => h ((UScalar.le_equiv _ _).mpr z)

theorem le_of_not_gt {t : UScalarTy} {x y : UScalar t} (h : ¬ x > y) : x.val ≤ y.val :=
  Nat.le_of_not_lt fun z => h ((UScalar.lt_equiv _ _).mpr z)

end NsccProof
