import Proof.Time.Funs
import Proof.Tcp.Spec
import Proof.Words

/-! Word-level facts for the extracted TCP controller: saturating and clamped operations,
the fixed-point constants, the byte conversion, `mul_ratio`, W_cubic and the cube root. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 400000

theorem word_eq : word = 2 ^ 64 - 1 := rfl

theorem u64_le (x : U64) : x.val ≤ word := by
  have := x.hBounds; rw [word_eq]; simp only [UScalarTy.U64_numBits_eq] at this; omega

theorem u64_max_val : (core.num.U64.MAX).val = word := by
  rw [word_eq]; simp [core.num.U64.MAX, U64.rMax]

theorem u128_max_val : (core.num.U128.MAX).val = 2 ^ 128 - 1 := by
  simp [core.num.U128.MAX, U128.rMax]

@[simp] theorem sat_add_val (x y : U64) :
    (core.num.U64.saturating_add x y).val = sat (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, sat, word_eq]
  have m : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp [U64.max_eq]
  rw [m, Nat.mod_eq_of_lt (by omega), min_comm]

@[simp] theorem sat_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
  have := x.hBounds
  simp only [UScalar.val, UScalarTy.U64_numBits_eq] at this
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem clamp_eq (x lo hi : U64) (h : lo.val ≤ hi.val) :
    ∃ r, core.cmp.impls.OrdU64.clamp x lo hi = ok r ∧ r.val = max lo.val (min x.val hi.val) := by
  simp only [core.cmp.impls.OrdU64.clamp, UScalar.clamp, massert, h, ite_true]
  by_cases a : x.val < lo.val
  · exact ⟨lo, by simp [a], by omega⟩
  · by_cases b : x.val > hi.val
    · exact ⟨hi, by simp [a, b], by omega⟩
    · exact ⟨x, by simp [a, b], by omega⟩

/-- Bind through a computation known to succeed with a property. -/
theorem bind_exists {α β : Type} {m : Result α} {f : α → Result β} (P : α → Prop) (Q : β → Prop)
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ r, f a = ok r ∧ Q r) :
    ∃ r, (m >>= f) = ok r ∧ Q r := by
  obtain ⟨a, ha, pa⟩ := hm
  simp only [ha, bind_tc_ok]
  exact hf a pa

theorem scale_val : tcp.CUBIC_WINDOW_SCALE.val = seg := by
  simp [tcp.CUBIC_WINDOW_SCALE, seg]

theorem max_window : ∃ w, tcp.CUBIC_MAX_WINDOW_SCALED = ok w ∧ w.val = maxWindow := by
  unfold tcp.CUBIC_MAX_WINDOW_SCALED
  obtain ⟨w, hw, wv⟩ := success (U64.mul_spec (x := tcp.CUBIC_MAX_SEGMENTS)
    (y := tcp.CUBIC_WINDOW_SCALE) (by simp [tcp.CUBIC_MAX_SEGMENTS, tcp.CUBIC_WINDOW_SCALE, U64.max_eq]))
  refine ⟨w, hw, ?_⟩
  rw [wv]; simp [tcp.CUBIC_MAX_SEGMENTS, tcp.CUBIC_WINDOW_SCALE, maxWindow, seg]

theorem divisor_val : tcp.CUBIC_DIVISOR.val = 2500000000000000000 := by
  simp [tcp.CUBIC_DIVISOR]

theorem product_eq (v f : U64) :
    ∃ r, tcp.saturating_product v f = ok r ∧ r.val = sat (v.val * f.val) := by
  have hc := U64.checked_mul_bv_spec v f
  unfold tcp.saturating_product
  cases e : U64.checked_mul v f with
  | none =>
    rw [e] at hc
    refine ⟨core.num.U64.MAX, by simp [lift], ?_⟩
    rw [u64_max_val]; simp only [sat, word_eq]; rw [U64.max_eq] at hc; omega
  | some p =>
    rw [e] at hc
    refine ⟨p, by simp [lift], ?_⟩
    rw [hc.2.1]; simp only [sat, word_eq]; have := hc.1; rw [U64.max_eq] at this; omega

theorem distance_eq (x y : U64) :
    ∃ r, tcp.distance x y = ok r ∧ r.val = max x.val y.val - min x.val y.val := by
  unfold tcp.distance
  by_cases h : x < y
  · obtain ⟨r, hr, rv, _⟩ := success (U64.sub_spec (x := y) (y := x) (by scalar_tac))
    refine ⟨r, by simp [h, hr], ?_⟩
    rw [rv]; have : x.val < y.val := h; omega
  · obtain ⟨r, hr, rv, _⟩ := success (U64.sub_spec (x := x) (y := y) (by scalar_tac))
    refine ⟨r, by simp [h, hr], ?_⟩
    rw [rv]; have : ¬ x.val < y.val := h; omega

theorem nonzero_eq (m : U64) (hm : 0 < m.val) : tcp.nonzero_mss m = ok m := by
  unfold tcp.nonzero_mss
  have : m ≠ 0#u64 := by intro e; rw [e] at hm; simp at hm
  simp [this]

theorem mul_ratio_eq (v n d : U64) (hd : 0 < d.val) :
    ∃ r, tcp.mul_ratio v n d = ok r ∧ r.val = min (v.val * n.val / d.val) word := by
  unfold tcp.mul_ratio
  have hv := u64_le v
  have hn := u64_le n
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from v)
    (y := core.convert.num.FromU128U64.from n) (by
      simp only [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
      rw [word_eq] at hv hn
      calc v.val * n.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hv hn
        _ ≤ 2 ^ 128 - 1 := by norm_num))
  obtain ⟨q, hq, qv⟩ := success (U128.div_spec p (y := core.convert.num.FromU128U64.from d) (by
    simp only [core.convert.num.FromU128U64.from_val_eq]; omega))
  refine ⟨UScalar.cast .U64 (core.cmp.impls.OrdU128.min q (core.convert.num.FromU128U64.from
    core.num.U64.MAX)), by simp [lift, hp, hq], ?_⟩
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · simp only [core.cmp.impls.OrdU128.min_val, core.convert.num.FromU128U64.from_val_eq,
      u64_max_val, qv, pv]
  · simp only [core.cmp.impls.OrdU128.min_val, core.convert.num.FromU128U64.from_val_eq,
      u64_max_val, UScalarTy.U64_numBits_eq, word_eq]
    omega

theorem cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq] <;> simp

theorem to_seg_eq (b m : U64) (hm : 0 < m.val) :
    ∃ r, tcp.bytes_to_scaled_const b m = ok r ∧ r.val = toSeg b.val m.val := by
  have hb := u64_le b
  rw [word_eq] at hb
  have c2 : (UScalar.cast .U128 tcp.CUBIC_WINDOW_SCALE).val = seg := by rw [cast128, scale_val]
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 b)
    (y := UScalar.cast .U128 tcp.CUBIC_WINDOW_SCALE) (by
      rw [cast128, c2, U128.max_eq]; simp only [seg]; omega))
  obtain ⟨q, hq, qv⟩ := success (U128.div_spec p (y := UScalar.cast .U128 m) (by
    rw [cast128]; omega))
  rw [pv, cast128, c2, cast128] at qv
  have e : tcp.bytes_to_scaled_const b m =
      (if q > UScalar.cast .U128 core.num.U64.MAX then ok core.num.U64.MAX
       else ok (UScalar.cast .U64 q)) := by
    unfold tcp.bytes_to_scaled_const
    simp only [lift, bind_ok, nonzero_eq m hm, hp, hq]
  rw [e]
  have c4 : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    rw [cast128, u64_max_val, word_eq]
  by_cases big : q.val > 2 ^ 64 - 1
  · have hb' : q > UScalar.cast .U128 core.num.U64.MAX := by
      show (UScalar.cast .U128 core.num.U64.MAX).val < q.val; rw [c4]; exact big
    refine ⟨core.num.U64.MAX, by simp only [hb', if_true], ?_⟩
    rw [u64_max_val, toSeg, sat, word_eq, ← qv]; omega
  · have hb' : ¬ q > UScalar.cast .U128 core.num.U64.MAX := by
      show ¬ (UScalar.cast .U128 core.num.U64.MAX).val < q.val; rw [c4]; exact big
    refine ⟨UScalar.cast .U64 q, by simp only [hb', if_false], ?_⟩
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega), toSeg, sat, word_eq, ← qv]
    omega

theorem scaled_to_bytes_eq (w m : U64) (hm : 0 < m.val) :
    ∃ n, tcp.scaled_to_bytes_const w m = ok n ∧ n.val = sat (w.val * m.val / seg) := by
  have hw := u64_le w
  have cap := u64_le m
  obtain ⟨p, hp, pv⟩ := Protocols.success (U128.mul_spec (x := UScalar.cast .U128 w)
    (y := UScalar.cast .U128 m) (by
      rw [cast128, cast128, U128.max_eq]
      exact le_trans (Nat.mul_le_mul hw cap) (by unfold word; norm_num)))
  obtain ⟨q, hq, qv⟩ := Protocols.success
    (U128.div_spec p (y := UScalar.cast .U128 tcp.CUBIC_WINDOW_SCALE) (by
      rw [cast128, scale_val]; unfold seg; norm_num))
  rw [pv, cast128, cast128, cast128, scale_val] at qv
  have maxVal : (UScalar.cast .U128 core.num.U64.MAX).val = word := by rw [cast128, u64_max_val]
  have out : sat (w.val * m.val / seg) = min q.val word := by rw [qv]; rfl
  simp only [tcp.scaled_to_bytes_const, lift, bind_ok, nonzero_eq m hm, hp, hq, out,
    gt_iff_lt, UScalar.lt_equiv, maxVal]
  split
  · exact ⟨_, rfl, by rw [u64_max_val, min_eq_right (by omega)]⟩
  · exact ⟨_, rfl, by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
        simp only [UScalarTy.U64_numBits_eq]
        unfold word at *
        omega), min_eq_left (by omega)]⟩

end TcpProof
