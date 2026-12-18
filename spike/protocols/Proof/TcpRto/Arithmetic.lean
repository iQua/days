import Proof.TcpRto.Funs
import Proof.Words
import LeanGuard.Days.TcpEventLog

namespace TcpRtoProof

open Aeneas Aeneas.Std Result Protocols
open RustTcpRto.tcp LeanGuard.Days.TcpEventLog

theorem saturating_product (x y : U64) :
    ∃ z, RustTcpRto.core.num.U64.saturating_mul x y = ok z ∧
      z.val = min (x.val * y.val) maxU64 := by
  have h := UScalar.overflowing_mul_eq x y
  simp only [UScalar.max_U64_eq] at h
  simp only [RustTcpRto.core.num.U64.saturating_mul, RustTcpRto.core.intrinsics.mul_with_overflow,
    RustTcpRto.core.intrinsics.cold_path, bind_ok]
  change ∃ z, (if (UScalar.overflowing_mul x y).2 then ok 18446744073709551615#u64
    else ok (UScalar.overflowing_mul x y).1) = ok z ∧ z.val = _
  split at h
  · rename_i hover
    rw [h.2]
    exact ⟨18446744073709551615#u64, rfl, (min_eq_right hover.le).symm⟩
  · rename_i hfit
    rw [h.2]
    exact ⟨(UScalar.overflowing_mul x y).1, rfl, h.1.trans (min_eq_left (Nat.le_of_not_gt hfit)).symm⟩

private theorem wrapping_exact (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val := by
  have hx := U64.le_max x
  rw [U64.wrapping_sub_val_eq, UScalar.size_UScalarTyU64, U64.size_eq,
    show x.val + (18446744073709551616 - y.val) = x.val - y.val + 18446744073709551616 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem deviation (x y : U64) :
    ∃ z, RustTcpRto.core.num.U64.abs_diff x y = ok z ∧
      z.val = max x.val y.val - min x.val y.val := by
  simp only [RustTcpRto.core.num.U64.abs_diff, UScalar.lt_equiv]
  split
  · rename_i h
    exact ⟨_, rfl, by rw [wrapping_exact _ _ h.le, max_eq_right h.le, min_eq_left h.le]⟩
  · rename_i h
    have hle := Nat.le_of_not_gt h
    exact ⟨_, rfl, by rw [wrapping_exact _ _ hle, max_eq_left hle, min_eq_right hle]⟩

/-- Both averages widen to u128 before multiplication. Convexity bounds
    each quotient by the largest u64 value, so neither cast loses a bit. -/
theorem average (x y : U64) (w d : U128) (hw : w.val ≤ 7) (hd : d.val = w.val + 1) :
    ∃ product num q,
      (core.convert.num.FromU128U64.from x * w : Result U128) = ok product ∧
      (product + core.convert.num.FromU128U64.from y : Result U128) = ok num ∧
      (num / d : Result U128) = ok q ∧
      (UScalar.cast .U64 (core.cmp.impls.OrdU128.min q
        (core.convert.num.FromU128U64.from core.num.U64.MAX))).val =
        (x.val * w.val + y.val) / d.val := by
  have hn : x.val * w.val + y.val ≤ d.val * maxU64 := by
    rw [hd, Nat.add_mul, one_mul, Nat.mul_comm w.val]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (U64.le_max x)) (U64.le_max y)
  have hwide : d.val * maxU64 ≤ U128.max := by
    rw [U128.max_eq]
    exact (Nat.mul_le_mul_right maxU64 (show d.val ≤ 8 by omega)).trans (by decide)
  have hm : (core.convert.num.FromU128U64.from x).val * w.val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq]
    exact (Nat.le_add_right _ _).trans (hn.trans hwide)
  obtain ⟨product, ep, vp⟩ := success (U128.mul_spec hm)
  have ha : product.val + (core.convert.num.FromU128U64.from y).val ≤ U128.max := by
    rw [vp, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
    exact hn.trans hwide
  obtain ⟨num, en, vn⟩ := success (U128.add_spec ha)
  obtain ⟨q, eq, vq⟩ := UScalar.div_spec num (y := d) (by omega)
  refine ⟨product, num, q, ep, en, eq, ?_⟩
  have hq : (x.val * w.val + y.val) / d.val ≤ maxU64 := Nat.div_le_of_le_mul hn
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, core.cmp.impls.OrdU128.min_val,
    core.convert.num.FromU128U64.from_val_eq, show core.num.U64.MAX.val = maxU64 from rfl,
    vq, vn, vp, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
    min_eq_left hq, Nat.mod_eq_of_lt (by unfold maxU64 at hq; omega)]

private theorem add_saturated (x y : U64) :
    (core.num.U64.saturating_add x y).val = min maxU64 (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat,
    UScalarTy.U64_numBits_eq, UScalar.max_U64_eq, maxU64]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bounded (x : U64) :
    ∃ z, core.cmp.impls.OrdU64.clamp x MIN_RTO_NS MAX_RTO_NS = ok z ∧
      z.val = min 60000000000 (max 1000000000 x.val) := by
  have lo : MIN_RTO_NS.val = 1000000000 := by unfold MIN_RTO_NS; rfl
  have hi : MAX_RTO_NS.val = 60000000000 := by unfold MAX_RTO_NS; rfl
  simp only [core.cmp.impls.OrdU64.clamp, UScalar.clamp, lo, hi, massert,
    show 1000000000 ≤ (60000000000 : Nat) from by decide, ite_true]
  split
  · exact ⟨MIN_RTO_NS, by simp, by omega⟩
  · split
    · exact ⟨MAX_RTO_NS, by simp, by omega⟩
    · exact ⟨x, by simp, by omega⟩

theorem timeout (s v : U64) :
    ∃ product t, RustTcpRto.core.num.U64.saturating_mul v 4#u64 = ok product ∧
      core.cmp.impls.OrdU64.clamp
        (core.num.U64.saturating_add s (core.cmp.impls.OrdU64.max product RTO_CLOCK_GRANULARITY_NS))
        MIN_RTO_NS MAX_RTO_NS = ok t ∧
      t.val = min 60000000000 (max 1000000000 (s.val + max 1000000 (4 * v.val))) := by
  obtain ⟨product, ep, vp⟩ := saturating_product v 4#u64
  obtain ⟨t, et, vt⟩ := bounded (core.num.U64.saturating_add s
    (core.cmp.impls.OrdU64.max product RTO_CLOCK_GRANULARITY_NS))
  refine ⟨product, t, ep, et, ?_⟩
  rw [vt, add_saturated, core.cmp.impls.OrdU64.max_val, vp,
    show (4#u64).val = 4 from rfl,
    show RTO_CLOCK_GRANULARITY_NS.val = 1000000 from by unfold RTO_CLOCK_GRANULARITY_NS; rfl]
  unfold maxU64
  omega

end TcpRtoProof
