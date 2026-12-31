import Proof.Time.Funs
import Proof.Bbr.Spec
import Proof.Words

/-!
# The arithmetic of BBR in machine words

`mul_div` and `mul_div_up` are the exact quotients whenever the result fits in 64 bits. The product may have 128 bits.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result Protocols RustTime

theorem u64_lt (x : U64) : x.val < 18446744073709551616 := by scalar_tac

theorem max_val : (core.num.U64.MAX : U64).val = 18446744073709551615 := by
  simp [core.num.U64.MAX, U64.rMax]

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

theorem wide (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

theorem narrow {x : U128} (h : x.val < 18446744073709551616) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

theorem sat_sub (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq,
    Nat.zero_max]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- The quotient of a product of two words, plus less than a divisor, in 128 bits. -/
theorem wide_mul_div_eq (left right divisor more : U64) (hd : divisor.val ≠ 0)
    (fits : (left.val * right.val + more.val) / divisor.val < 18446744073709551616) :
    ∃ r, bbr.wide_mul_div left right divisor more = ok r ∧ r.val = (left.val * right.val + more.val) / divisor.val := by
  have product : left.val * right.val ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ (u64_lt left)) (Nat.le_of_lt_succ (u64_lt right))
  have more_lt := u64_lt more
  obtain ⟨p, e1, v1⟩ := success (U128.mul_spec (x := UScalar.cast .U128 left) (y := UScalar.cast .U128 right)
    (by rw [wide, wide]; scalar_tac))
  rw [wide, wide] at v1
  have most : U128.max = 340282366920938463463374607431768211455 := by simp [U128.max, U128.numBits]
  obtain ⟨t, e2, v2⟩ := success (U128.add_spec (x := p) (y := UScalar.cast .U128 more) (by rw [wide, v1, most]; omega))
  rw [wide, v1] at v2
  obtain ⟨q, e3, v3⟩ := success (U128.div_spec t (y := UScalar.cast .U128 divisor) (by rw [wide]; exact hd))
  rw [wide, v2] at v3
  have small : ¬ q > UScalar.cast .U128 core.num.U64.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, wide]
    rw [max_val]; omega
  have nonzero : ¬ divisor = 0#u64 := by intro e; exact hd (by rw [e]; rfl)
  refine ⟨UScalar.cast .U64 q, ?_, by rw [narrow (by omega), v3]⟩
  unfold bbr.wide_mul_div
  simp only [nonzero, ↓reduceIte, lift, bind_ok, e1, e2, e3, small]

theorem mul_div_eq (left right divisor : U64) (fits : left.val * right.val / divisor.val < 18446744073709551616) :
    ∃ r, bbr.mul_div left right divisor = ok r ∧ r.val = left.val * right.val / divisor.val := by
  unfold bbr.mul_div
  by_cases zero : divisor = 0#u64
  · subst zero
    exact ⟨0#u64, by simp, by simp⟩
  · have hd : divisor.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have checked := U64.checked_mul_bv_spec left right
    simp only [zero, ↓reduceIte, lift, bind_ok]
    cases eq : U64.checked_mul left right with
    | none =>
      obtain ⟨r, run, value⟩ := wide_mul_div_eq left right divisor 0#u64 hd (by simpa using fits)
      exact ⟨r, run, by simpa using value⟩
    | some product =>
      rw [eq] at checked
      obtain ⟨r, run, value⟩ := div64 product hd
      exact ⟨r, run, by rw [value, checked.2.1]⟩

theorem mul_div_up_eq (left right divisor : U64)
    (fits : (left.val * right.val + divisor.val - 1) / divisor.val < 18446744073709551616) :
    ∃ r, bbr.mul_div_up left right divisor = ok r ∧ r.val = BbrSpec.divUp (left.val * right.val) divisor.val := by
  unfold bbr.mul_div_up BbrSpec.divUp
  by_cases zero : divisor = 0#u64
  · subst zero
    exact ⟨0#u64, by simp, by simp⟩
  · have hd : divisor.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq (by rw [e]; rfl))
    obtain ⟨less, e1, v1⟩ := sub64 (x := divisor) (y := 1#u64) (by simpa using Nat.one_le_iff_ne_zero.mpr hd)
    have v1 : less.val = divisor.val - 1 := by simpa using v1
    have same : left.val * right.val + divisor.val - 1 = left.val * right.val + less.val := by omega
    rw [same] at fits ⊢
    have checked := U64.checked_mul_bv_spec left right
    simp only [zero, ↓reduceIte, lift, bind_ok]
    cases eq : U64.checked_mul left right with
    | none =>
      obtain ⟨r, run, value⟩ := wide_mul_div_eq left right divisor less hd fits
      exact ⟨r, by simp only [e1, bind_ok, run], value⟩
    | some product =>
      rw [eq] at checked
      have summed := U64.checked_add_bv_spec product less
      simp only [e1, bind_ok]
      cases eq' : U64.checked_add product less with
      | none =>
        obtain ⟨r, run, value⟩ := wide_mul_div_eq left right divisor less hd fits
        exact ⟨r, run, value⟩
      | some sum =>
        rw [eq'] at summed
        obtain ⟨r, run, value⟩ := div64 sum hd
        exact ⟨r, run, by rw [value, summed.2.1, checked.2.1]⟩

/-! ## The constants -/

theorem infinite_val : bbr.INFINITE.val = BbrSpec.inf := by rw [bbr.INFINITE, max_val]; rfl
theorem second_val : bbr.SECOND.val = 1000000000 := by rw [bbr.SECOND]; rfl
theorem milli_val : bbr.MILLI.val = 1000000 := by rw [bbr.MILLI]; rfl
theorem tick_val : bbr.TICK.val = 1024 := by rw [bbr.TICK]; rfl
theorem percent_val : bbr.PACING_PERCENT.val = 99 := by rw [bbr.PACING_PERCENT]; rfl
theorem loss_count_val : bbr.STARTUP_FULL_LOSS_COUNT.val = 6 := by rw [bbr.STARTUP_FULL_LOSS_COUNT]; rfl
theorem filter_len_val : bbr.EXTRA_ACKED_FILTER_LEN.val = 10 := by rw [bbr.EXTRA_ACKED_FILTER_LEN]; rfl
theorem quantum_val : bbr.MAX_QUANTUM.val = 65536 := by rw [bbr.MAX_QUANTUM]; rfl
theorem rounds_val : bbr.MAX_PROBE_ROUNDS.val = 63 := by rw [bbr.MAX_PROBE_ROUNDS]; rfl

theorem is_infinite (x : U64) : x = bbr.INFINITE ↔ x.val = BbrSpec.inf := by
  rw [← infinite_val]; exact ⟨fun e => by rw [e], UScalar.eq_of_val_eq⟩

theorem lt_word (x y : U64) : x < y ↔ x.val < y.val := UScalar.lt_equiv x y
theorem le_word (x y : U64) : x ≤ y ↔ x.val ≤ y.val := UScalar.le_equiv x y
theorem gt_word (x y : U64) : x > y ↔ y.val < x.val := UScalar.lt_equiv y x
theorem ge_word (x y : U64) : x ≥ y ↔ y.val ≤ x.val := UScalar.le_equiv y x
theorem eq_word (x y : U64) : x = y ↔ x.val = y.val := ⟨fun e => by rw [e], UScalar.eq_of_val_eq⟩

theorem max_word (x y : U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU64.max; split <;> scalar_tac

theorem min_word (x y : U64) : (core.cmp.impls.OrdU64.min x y).val = min x.val y.val := by
  unfold core.cmp.impls.OrdU64.min; split <;> scalar_tac

theorem sat_add (x y : U64) : (core.num.U64.saturating_add x y).val = min BbrSpec.inf (x.val + y.val) := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
  rw [Nat.mod_eq_of_lt (by scalar_tac)]
  have : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  simp [this, BbrSpec.inf]

end BbrProof
