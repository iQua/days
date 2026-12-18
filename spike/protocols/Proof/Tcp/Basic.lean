import Proof.Tcp.Funs
import Proof.TcpRto.Arithmetic

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

theorem scale_val : CUBIC_WINDOW_SCALE.val = scale := by
  unfold CUBIC_WINDOW_SCALE
  rfl

theorem scale_max : CUBIC_MAX_WINDOW_SCALED = ok 2000000000000000#u64 := by
  unfold CUBIC_MAX_WINDOW_SCALED CUBIC_MAX_SEGMENTS CUBIC_WINDOW_SCALE
  rfl

theorem sat_add (x y : U64) :
    (core.num.U64.saturating_add x y).val = saturatingAdd x.val y.val := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat,
    UScalarTy.U64_numBits_eq, UScalar.max_U64_eq, saturatingAdd, saturatingU64, maxU64]
  rw [Nat.mod_eq_of_lt (by omega), min_comm]

theorem sat_sub (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    Nat.zero_max, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem sat_mul (x y : U64) :
    ∃ z, RustTcp.core.num.U64.saturating_mul x y = ok z ∧
      z.val = saturatingMul x.val y.val := by
  exact TcpRtoProof.saturating_product x y

theorem clamp (x lo hi : U64) (bounds : lo.val ≤ hi.val) :
    ∃ z, core.cmp.impls.OrdU64.clamp x lo hi = ok z ∧
      z.val = min hi.val (max lo.val x.val) := by
  simp only [core.cmp.impls.OrdU64.clamp, UScalar.clamp, massert, bounds, ite_true]
  split
  · exact ⟨lo, by simp, by omega⟩
  · split
    · exact ⟨hi, by simp, by omega⟩
    · exact ⟨x, by simp, by omega⟩

theorem nonzero_refines (x : U64) :
    ∃ y, nonzero_mss x = ok y ∧ y.val = max x.val 1 := by
  simp only [nonzero_mss, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  split
  · rename_i h
    exact ⟨1#u64, rfl, by rw [h]; rfl⟩
  · exact ⟨x, rfl, by omega⟩

theorem narrow (q : U128) :
    (UScalar.cast .U64 (core.cmp.impls.OrdU128.min q
      (core.convert.num.FromU128U64.from core.num.U64.MAX))).val = saturatingU64 q.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, core.cmp.impls.OrdU128.min_val,
    core.convert.num.FromU128U64.from_val_eq, show core.num.U64.MAX.val = maxU64 from rfl,
    Nat.mod_eq_of_lt (by unfold maxU64; omega)]
  rfl

theorem ratio_refines (x num den : U64) (h : den.val ≠ 0) :
    ∃ r, mul_ratio x num den = ok r ∧
      r.val = saturatingU64 (x.val * num.val / den.val) := by
  obtain ⟨p, hp, pv⟩ := wide_product x num
  obtain ⟨q, hq, qv⟩ := success (U128.div_spec p (y := core.convert.num.FromU128U64.from den)
    (by rw [core.convert.num.FromU128U64.from_val_eq]; exact h))
  simp only [mul_ratio, lift, bind_ok, hp, hq]
  refine ⟨_, rfl, ?_⟩
  rw [narrow, qv, pv, core.convert.num.FromU128U64.from_val_eq]

private theorem scaled_ratio (a b c : U64) (hc : c.val ≠ 0) :
    ∃ p q, UScalar.cast .U128 a * UScalar.cast .U128 b = ok p ∧
      p / UScalar.cast .U128 c = ok q ∧
      ∃ z, (if q > UScalar.cast .U128 core.num.U64.MAX then ok core.num.U64.MAX
            else ok (UScalar.cast .U64 q)) = ok z ∧
        z.val = saturatingU64 (a.val * b.val / c.val) := by
  obtain ⟨p, hp, pv⟩ := wide_product a b
  obtain ⟨q, hq, qv⟩ := success (U128.div_spec p (y := UScalar.cast .U128 c)
    (by rwa [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 c (by decide)]))
  refine ⟨p, q, hp, hq, ?_⟩
  rw [pv, UScalar.cast_val_mod_pow_greater_numBits_eq .U128 c (by decide)] at qv
  simp only [← qv, gt_iff_lt, UScalar.lt_equiv,
    UScalar.cast_val_mod_pow_greater_numBits_eq .U128 core.num.U64.MAX (by decide),
    show core.num.U64.MAX.val = maxU64 from rfl]
  split
  · rename_i h
    exact ⟨_, rfl, (min_eq_right h.le).symm⟩
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    rw [saturatingU64, min_eq_left (Nat.le_of_not_lt h)]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _
      (by rw [UScalarTy.U64_numBits_eq]; unfold maxU64 at h; omega)

theorem bytes_refines (x m : U64) :
    ∃ r, bytes_to_scaled_const x m = ok r ∧ r.val = bytesToScaled x.val (max m.val 1) := by
  obtain ⟨d, hd, dv⟩ := nonzero_refines m
  obtain ⟨p, q, hp, hq, z, hz, zv⟩ := scaled_ratio x CUBIC_WINDOW_SCALE d (by omega)
  rw [scale_val, dv] at zv
  refine ⟨z, ?_, zv⟩
  simp only [bytes_to_scaled_const, lift, bind_ok, hp, hd, hq, hz]

theorem scaled_refines (x m : U64) :
    ∃ r, scaled_to_bytes_const x m = ok r ∧ r.val = scaledToBytes x.val (max m.val 1) := by
  obtain ⟨d, hd, dv⟩ := nonzero_refines m
  obtain ⟨p, q, hp, hq, z, hz, zv⟩ := scaled_ratio x d CUBIC_WINDOW_SCALE
    (by rw [scale_val]; decide)
  rw [scale_val, dv] at zv
  refine ⟨z, ?_, zv⟩
  simp only [scaled_to_bytes_const, lift, bind_ok, hd, hp, hq, hz]

theorem partial_window_refines (w a m : U64) :
    ∃ r, partial_window w a m = ok r ∧ r.val = partialWindow w.val a.val m.val := by
  simp only [partial_window, partialWindow, ge_iff_le, UScalar.le_equiv]
  by_cases h : m.val ≤ a.val
  · obtain ⟨d, hd, dv, _⟩ := success (U64.sub_spec h)
    simp only [ite_eq_left h, hd, bind_ok, lift]
    exact ⟨_, rfl, by rw [core.cmp.impls.OrdU64.max_val, sat_sub, dv, max_comm]⟩
  · simp only [ite_eq_right h, lift, bind_ok]
    exact ⟨_, rfl, by rw [core.cmp.impls.OrdU64.max_val, sat_sub, max_comm]⟩

end TcpProof
