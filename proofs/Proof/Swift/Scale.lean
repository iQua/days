import Proof.Swift.Timestamp

/-!
# Integer square-root flow scaling and config-time table refinement (Swift §3.5, Falcon §10.3.4)

Proves:
- `isqrt_u64_domain` satisfies `r^2 ≤ n < (r + 1)^2` and equals `Nat.sqrt n` on `n ≤ 2^64`.
- `sqrt_scale`, `flow_scale_exact`, `octave_of`, `mantissa_of`, `scale_bin`, `interior_rep`,
  and `bin_window` refine `SwiftSpec`.
- `build_scale_table` populates every bin `b < 130` with `SwiftSpec.scaleTableEntry`.
- `lookup_flow_scale` equals `SwiftSpec.flowScaleDelay` (including endpoints and zero scaling).
- `fabric_delay_target` equals `SwiftSpec.fabricDelayTarget`.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result Protocols RustSwift SwiftSpec

set_option maxHeartbeats 1200000

/-- Adding a power of two into a cleared low-bit position equals bitwise OR. -/
private theorem u64_or_pow2_eq_add {res bit : U64} {s : Nat}
    (hbit : bit.val = 2 ^ s)
    (halign : res.val % 2 ^ (s + 1) = 0) :
    (res ||| bit).val = res.val + 2 ^ s := by
  rw [UScalar.val_or, hbit]
  apply nat_or_eq_add_of_disjoint
  intro i hi
  rw [Nat.testBit_two_pow]
  by_cases hs : i = s
  · subst hs
    rw [nat_testBit_iff_mod] at hi
    have hq : res.val = 2 ^ (i + 1) * (res.val / 2 ^ (i + 1)) := by
      have := Nat.div_add_mod res.val (2 ^ (i + 1)); omega
    have hdiv : res.val / 2 ^ i = 2 * (res.val / 2 ^ (i + 1)) := by
      conv_lhs => rw [hq, pow_succ, Nat.mul_assoc]
      rw [Nat.mul_div_cancel_left _ (by positivity), ← pow_succ]
    rw [hdiv] at hi; simp at hi
  · simp [Ne.symm hs]

/-- Binary-search invariant for `isqrt_u64_domain_loop`. -/
private theorem isqrt_loop_spec (n : U128) :
    ∀ k (res : U64) (step : U32),
      step.val = k → k ≤ 33 →
      res.val % 2 ^ k = 0 →
      res.val + 2 ^ k ≤ 2 ^ 33 →
      res.val * res.val ≤ n.val →
      n.val < (res.val + 2 ^ k) * (res.val + 2 ^ k) →
      ∃ r, swift.isqrt_u64_domain_loop n res step = ok r ∧
        r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) := by
  intro k
  induction k with
  | zero =>
    intro res step hstep _ _ _ hlo hhi
    rw [swift.isqrt_u64_domain_loop.eq_def]
    have hnot : ¬ (step > 0#u32) := by
      intro h; have : 0 < step.val := h; omega
    refine ⟨res, by simp [hnot], hlo, by simpa using hhi⟩
  | succ s ih =>
    intro res step hstep hle hmod hbound hlo hhi
    rw [swift.isqrt_u64_domain_loop.eq_def]
    have hpos : step > 0#u32 := by
      show (0#u32).val < step.val; simp [hstep]
    obtain ⟨step1, hstep1, hstep1v, _⟩ := success (U32.sub_spec (x := step) (y := 1#u32) (by
      simp [hstep]))
    have hs_eq : step1.val = s := by simp [hstep] at hstep1v; omega
    obtain ⟨bit, hbit, hbitv, _⟩ := success (U64.ShiftLeft_spec (x := 1#u64) (y := step1) (by
      rw [hs_eq]; omega))
    have hbit_pow : bit.val = 2 ^ s := by
      rw [hbitv, hs_eq, show (1#u64).val = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hcand_val : (res ||| bit).val = res.val + 2 ^ s :=
      u64_or_pow2_eq_add hbit_pow hmod
    have hstep_split : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; omega
    have hcand_le : (res ||| bit).val ≤ 2 ^ 33 := by rw [hcand_val]; omega
    have hb33 : 2 ^ 33 * 2 ^ 33 ≤ U128.max := by rw [u128_max_val]; decide
    obtain ⟨sq, hsq, hsqv⟩ := success (U128.mul_spec
      (x := UScalar.cast .U128 (res ||| bit)) (y := UScalar.cast .U128 (res ||| bit)) (by
        rw [cast_u64_u128]
        exact (Nat.mul_le_mul hcand_le hcand_le).trans hb33))
    have hsq_eq : sq.val = (res.val + 2 ^ s) * (res.val + 2 ^ s) := by
      rw [hsqv, cast_u64_u128, hcand_val]
    have hmod_res : res.val % 2 ^ s = 0 := by
      have : 2 ^ s ∣ 2 ^ (s + 1) := by rw [pow_succ]; exact Nat.dvd_mul_right _ _
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans this (Nat.dvd_iff_mod_eq_zero.mpr hmod))
    have hmod_cand : (res ||| bit).val % 2 ^ s = 0 := by
      rw [hcand_val, Nat.add_mod, hmod_res, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    simp only [hpos, ↓reduceIte, hstep1, hbit, lift, bind_ok, hsq]
    by_cases hcmp : sq ≤ n
    · have hcmp' : (res.val + 2 ^ s) * (res.val + 2 ^ s) ≤ n.val := by
        rw [← hsq_eq]; exact hcmp
      simp only [hcmp, ↓reduceIte]
      exact ih (res ||| bit) step1 hs_eq (by omega) hmod_cand
        (by rw [hcand_val]; omega)
        (by rw [hcand_val]; exact hcmp')
        (by rw [hcand_val]; simpa [hstep_split, Nat.add_assoc] using hhi)
    · have hcmp' : n.val < (res.val + 2 ^ s) * (res.val + 2 ^ s) := by
        rw [← hsq_eq]; exact Nat.lt_of_not_ge hcmp
      simp only [hcmp, ↓reduceIte]
      exact ih res step1 hs_eq (by omega) hmod_res (by omega) hlo hcmp'

/-- `isqrt_u64_domain` computes the exact floor integer square root for every `n ≤ 2^64`. -/
theorem isqrt_u64_domain_spec (n : U128) (hn : n.val ≤ 2 ^ 64) :
    ∃ r, swift.isqrt_u64_domain n = ok r ∧
      r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) ∧
      r.val = Nat.sqrt n.val := by
  obtain ⟨r, hr, hlo, hhi⟩ := isqrt_loop_spec n 33 0#u64 33#u32 rfl (le_refl _) (by simp)
    (by simp) (by simp) (by
      have : (2 ^ 33) * (2 ^ 33) = 2 ^ 66 := by decide
      simp only [show (0#u64).val = 0 from rfl, Nat.zero_add]; omega)
  refine ⟨r, hr, hlo, hhi, ?_⟩
  exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩

/-- `sqrt_scale` refines `SwiftSpec.sqrtScale` on the entire Swift window domain `w ≤ 2^32`. -/
theorem sqrt_scale_refines (w : U64) (hw : w.val ≤ 2 ^ 32) :
    ∃ r, swift.sqrt_scale w = ok r ∧ r.val = SwiftSpec.sqrtScale w.val ∧ r.val ≤ 2 ^ 32 := by
  unfold swift.sqrt_scale SwiftSpec.sqrtScale
  obtain ⟨scaled, hsc, hscv, _⟩ := success (U128.ShiftLeft_IScalar_spec (UScalar.cast .U128 w) 32#i32
    (by decide) (by decide))
  have hsc_eq : scaled.val = w.val * 2 ^ 32 := by
    rw [hscv, cast_u64_u128, show IScalar.toNat 32#i32 = 32 by decide, Nat.shiftLeft_eq, U128.size]
    have hlt : w.val * 2 ^ 32 < 2 ^ 128 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) (by decide)
    exact Nat.mod_eq_of_lt (by simpa [U128.numBits] using hlt)
  have hsc_le : scaled.val ≤ 2 ^ 64 := by
    rw [hsc_eq]
    exact (Nat.mul_le_mul_right _ hw).trans (by decide)
  obtain ⟨r, hr, hlo, _, hsqrt⟩ := isqrt_u64_domain_spec scaled hsc_le
  have hr_le : r.val ≤ 2 ^ 32 := by
    by_contra hgt
    have hge : 2 ^ 32 + 1 ≤ r.val := by omega
    have hsq : (2 ^ 32 + 1) * (2 ^ 32 + 1) ≤ r.val * r.val := Nat.mul_le_mul hge hge
    have hgt64 : 2 ^ 64 < (2 ^ 32 + 1) * (2 ^ 32 + 1) := by decide
    omega
  refine ⟨r, by simp only [lift, bind_ok, hsc, hr], ?_, hr_le⟩
  rw [hsqrt, hsc_eq]

/-- `flow_scale_exact` refines the endpoint-preserving Swift §3.5 discrete formula. -/
theorem flow_scale_exact_refines (w w_min w_max flow_scale_ns : U64)
    (hw : w.val ≤ 2 ^ 32) (hmin : w_min.val ≤ 2 ^ 32) (hmax : w_max.val ≤ 2 ^ 32) :
    ∃ r, swift.flow_scale_exact w w_min w_max flow_scale_ns = ok r ∧
      r.val = SwiftSpec.flowScaleExact w.val w_min.val w_max.val flow_scale_ns.val ∧
      r.val ≤ flow_scale_ns.val := by
  unfold swift.flow_scale_exact SwiftSpec.flowScaleExact
  by_cases h0 : flow_scale_ns = 0#u64
  · have h0' : flow_scale_ns.val = 0 := by rw [h0]; rfl
    exact ⟨0#u64, by simp [h0], by simp [h0'], by simp⟩
  · have h0' : flow_scale_ns.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases hge : w ≥ w_max
    · have hge' : w_max.val ≤ w.val := hge
      exact ⟨0#u64, by simp [h0, hge], by simp [h0', hge'], by simp⟩
    · have hlt_max : w.val < w_max.val := Nat.lt_of_not_ge hge
      by_cases hle : w ≤ w_min
      · have hle' : w.val ≤ w_min.val := hle
        exact ⟨flow_scale_ns, by simp [h0, hge, hle], by simp [h0', Nat.not_le.mpr hlt_max, hle'], le_refl _⟩
      · have hgt_min : w_min.val < w.val := Nat.lt_of_not_ge hle
        obtain ⟨s_min, hsmin, hsminv, hsmin_le⟩ := sqrt_scale_refines w_min hmin
        obtain ⟨s_max, hsmax, hsmaxv, hsmax_le⟩ := sqrt_scale_refines w_max hmax
        obtain ⟨s_w, hsw, hswv, hsw_le⟩ := sqrt_scale_refines w hw
        simp only [h0, hge, hle, ↓reduceIte, hsmin, hsmax, hsw, bind_ok, h0',
          Nat.not_le.mpr hlt_max, Nat.not_le.mpr hgt_min, false_or]
        by_cases c1 : s_max ≤ s_min
        · have c1' : SwiftSpec.sqrtScale w_max.val ≤ SwiftSpec.sqrtScale w_min.val := by
            rw [← hsmaxv, ← hsminv]; exact c1
          exact ⟨0#u64, by simp [c1], by simp [c1'], by simp⟩
        · have hmin_lt_max : s_min.val < s_max.val := Nat.lt_of_not_ge c1
          by_cases c2 : s_w = 0#u64
          · have c2' : SwiftSpec.sqrtScale w.val = 0 := by rw [← hswv, c2]; rfl
            exact ⟨0#u64, by simp [c1, c2], by simp [c2'], by simp⟩
          · have hsw_pos : 0 < s_w.val := by
              rcases Nat.eq_zero_or_pos s_w.val with e | e
              · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) c2
              · exact e
            by_cases c3 : s_max ≤ s_w
            · have c3' : SwiftSpec.sqrtScale w_max.val ≤ SwiftSpec.sqrtScale w.val := by
                rw [← hsmaxv, ← hswv]; exact c3
              exact ⟨0#u64, by simp [c1, c2, c3], by simp [c3'], by simp⟩
            · have hsw_lt_max : s_w.val < s_max.val := Nat.lt_of_not_ge c3
              have hsw_ge_min : s_min.val ≤ s_w.val := by
                rw [hsminv, hswv, SwiftSpec.sqrtScale, SwiftSpec.sqrtScale]
                exact Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (Nat.le_of_lt hgt_min))
              obtain ⟨d1, hd1, hd1v, _⟩ := success (U64.sub_spec (x := s_max) (y := s_w) (by omega))
              have hb64 : 2 ^ 32 * 2 ^ 32 ≤ U128.max := by rw [u128_max_val]; decide
              obtain ⟨nf, hnf, hnfv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 s_min)
                (y := UScalar.cast .U128 d1) (by
                  rw [cast_u64_u128, cast_u64_u128]
                  exact (Nat.mul_le_mul hsmin_le (by omega)).trans hb64))
              have hnf_eq : nf.val = s_min.val * (s_max.val - s_w.val) := by
                rw [hnfv, cast_u64_u128, cast_u64_u128, hd1v]
              have hnf_le : nf.val ≤ 2 ^ 64 := by
                rw [hnf_eq]
                exact (Nat.mul_le_mul hsmin_le (by omega : s_max.val - s_w.val ≤ 2 ^ 32)).trans (by decide)
              have hf_le : flow_scale_ns.val ≤ SwiftSpec.maxU64 := U64.le_max flow_scale_ns
              have hb128 : SwiftSpec.maxU64 * 2 ^ 64 ≤ U128.max := by rw [u128_max_val]; decide
              obtain ⟨num, hnum, hnumv⟩ := success (U128.mul_spec
                (x := UScalar.cast .U128 flow_scale_ns) (y := nf) (by
                  rw [cast_u64_u128]
                  exact (Nat.mul_le_mul hf_le hnf_le).trans hb128))
              obtain ⟨d2, hd2, hd2v, _⟩ := success (U64.sub_spec (x := s_max) (y := s_min) (by omega))
              obtain ⟨den, hden, hdenv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 s_w)
                (y := UScalar.cast .U128 d2) (by
                  rw [cast_u64_u128, cast_u64_u128]
                  exact (Nat.mul_le_mul hsw_le (by omega : d2.val ≤ 2 ^ 32)).trans hb64))
              have hden_eq : den.val = s_w.val * (s_max.val - s_min.val) := by
                rw [hdenv, cast_u64_u128, cast_u64_u128, hd2v]
              have hden_pos : 0 < den.val := by rw [hden_eq]; exact Nat.mul_pos hsw_pos (by omega)
              obtain ⟨q, hq, hqv⟩ := success (U128.div_spec num (y := den) (by omega))
              have hnf_le_den : nf.val ≤ den.val := by
                rw [hnf_eq, hden_eq]
                exact Nat.mul_le_mul hsw_ge_min (by omega)
              have hq_le_fs : q.val ≤ flow_scale_ns.val := by
                rw [hqv, hnumv, cast_u64_u128]
                exact (Nat.div_le_iff_le_mul_add_pred hden_pos).mpr (by
                  have := Nat.mul_le_mul_left flow_scale_ns.val hnf_le_den
                  rw [Nat.mul_comm den.val flow_scale_ns.val]; omega)
              have hq_u64 : q.val ≤ U64.max := by rw [u64_max_val]; exact hq_le_fs.trans hf_le
              refine ⟨UScalar.cast .U64 q, by simp only [c1, c2, c3, ↓reduceIte, hd1, hnf, hnum, hd2, hden, hq, lift, bind_ok], ?_, ?_⟩
              · rw [cast_u128_u64 hq_u64, hqv, hnumv, hnf_eq, hden_eq, cast_u64_u128]
                have hcond : ¬ (SwiftSpec.sqrtScale w_max.val ≤ SwiftSpec.sqrtScale w_min.val ∨
                    SwiftSpec.sqrtScale w.val = 0 ∨
                    SwiftSpec.sqrtScale w_max.val ≤ SwiftSpec.sqrtScale w.val) := by
                  rw [← hsmaxv, ← hsminv, ← hswv]; omega
                rw [ite_eq_right hcond, ← hsminv, ← hsmaxv, ← hswv, Nat.mul_assoc]
              · rw [cast_u128_u64 hq_u64]; exact hq_le_fs

private theorem u64_shl_one_i32 (k : I32) (n : Nat) (hlo : 0 ≤ k.val) (hhi : k.val < 64)
    (hn : IScalar.toNat k = n) :
    ∃ z : U64, (1#u64 <<< k : Result U64) = ok z ∧ z.val = 2 ^ n := by
  obtain ⟨z, hz, hzv, _⟩ := success (U64.ShiftLeft_IScalar_spec 1#u64 k hlo (by simpa [U64.numBits] using hhi))
  refine ⟨z, hz, ?_⟩
  have : (IScalar.toNat k : Int) = k.val := Int.toNat_of_nonneg hlo
  rw [hzv, show (1#u64).val = 1 from rfl, hn, Nat.shiftLeft_eq, Nat.one_mul, U64.size,
    U64.numBits, UScalarTy.U64_numBits_eq,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]

/-- `octave_of` computes `min 31 (Nat.log2 w)` for every `1 ≤ w < 2^32`. -/
theorem octave_of_refines (w : U64) (hlo : 1 ≤ w.val) (hhi : w.val < 2 ^ 32) :
    ∃ r, swift.octave_of w = ok r ∧
      r.val = SwiftSpec.octaveOf w.val ∧ r.val ≤ 31 ∧
      2 ^ r.val ≤ w.val ∧ w.val < 2 ^ (r.val + 1) := by
  unfold swift.octave_of SwiftSpec.octaveOf
  obtain ⟨p16, h16, hp16⟩ := u64_shl_one_i32 16#i32 16 (by decide) (by decide) (by decide)
  obtain ⟨p8, h8, hp8⟩ := u64_shl_one_i32 8#i32 8 (by decide) (by decide) (by decide)
  obtain ⟨p4, h4, hp4⟩ := u64_shl_one_i32 4#i32 4 (by decide) (by decide) (by decide)
  obtain ⟨p2, h2, hp2⟩ := u64_shl_one_i32 2#i32 2 (by decide) (by decide) (by decide)
  obtain ⟨p1, h1, hp1⟩ := u64_shl_one_i32 1#i32 1 (by decide) (by decide) (by decide)
  rw [h16]; simp only [bind_ok]
  have step1 : ∃ x1 e1,
      (if w ≥ p16 then do
          let x1 ← w >>> 16#i32; let e1 ← 0#u32 + 16#u32; ok (x1, e1)
        else ok (w, 0#u32)) = ok (x1, e1) ∧
      x1.val = w.val / 2 ^ e1.val ∧ 1 ≤ x1.val ∧ x1.val < 2 ^ 16 ∧ e1.val ≤ 16 := by
    by_cases c : w ≥ p16
    · have c' : 2 ^ 16 ≤ w.val := by rw [← hp16]; exact c
      obtain ⟨x1, hx1, hx1v, _⟩ := success (U64.ShiftRight_IScalar_spec w 16#i32 (by decide) (by decide))
      obtain ⟨e1, he1, he1v⟩ := success (U32.add_spec (x := 0#u32) (y := 16#u32) (by rw [u32_max_val]; decide))
      have hx1_eq : x1.val = w.val / 2 ^ 16 := by
        rw [hx1v, show IScalar.toNat 16#i32 = 16 by decide, Nat.shiftRight_eq_div_pow]
      have he1_eq : e1.val = 16 := by simpa using he1v
      refine ⟨x1, e1, by simp only [c, ↓reduceIte, hx1, he1, bind_ok], ?_, ?_, ?_, by omega⟩
      · rw [hx1_eq, he1_eq]
      · rw [hx1_eq]; omega
      · rw [hx1_eq]; omega
    · have c' : w.val < 2 ^ 16 := by rw [← hp16]; exact Nat.lt_of_not_ge c
      exact ⟨w, 0#u32, by simp only [c, ↓reduceIte], by simp, hlo, c', by decide⟩
  obtain ⟨x1, e1, hs1, hx1v, hx1_lo, hx1_hi, he1⟩ := step1
  have step2 : ∃ x2 e2,
      (if x1 ≥ p8 then do
          let x2 ← x1 >>> 8#i32; let e2 ← e1 + 8#u32; ok (x2, e2)
        else ok (x1, e1)) = ok (x2, e2) ∧
      x2.val = w.val / 2 ^ e2.val ∧ 1 ≤ x2.val ∧ x2.val < 2 ^ 8 ∧ e2.val ≤ 24 := by
    by_cases c : x1 ≥ p8
    · have c' : 2 ^ 8 ≤ x1.val := by rw [← hp8]; exact c
      obtain ⟨x2, hx2, hx2v, _⟩ := success (U64.ShiftRight_IScalar_spec x1 8#i32 (by decide) (by decide))
      obtain ⟨e2, he2, he2v⟩ := success (U32.add_spec (x := e1) (y := 8#u32) (by rw [u32_max_val, SwiftSpec.maxU32]; simp; omega))
      have hx2_eq : x2.val = x1.val / 2 ^ 8 := by
        rw [hx2v, show IScalar.toNat 8#i32 = 8 by decide, Nat.shiftRight_eq_div_pow]
      refine ⟨x2, e2, by simp only [c, ↓reduceIte, hx2, he2, bind_ok], ?_, ?_, ?_, by simp at he2v; omega⟩
      · rw [hx2_eq, hx1v, Nat.div_div_eq_div_mul, ← pow_add]; simp [he2v]
      · rw [hx2_eq]; omega
      · rw [hx2_eq]; omega
    · have c' : x1.val < 2 ^ 8 := by rw [← hp8]; exact Nat.lt_of_not_ge c
      exact ⟨x1, e1, by simp only [c, ↓reduceIte], hx1v, hx1_lo, c', by omega⟩
  obtain ⟨x2, e2, hs2, hx2v, hx2_lo, hx2_hi, he2⟩ := step2
  have step3 : ∃ x3 e3,
      (if x2 ≥ p4 then do
          let x3 ← x2 >>> 4#i32; let e3 ← e2 + 4#u32; ok (x3, e3)
        else ok (x2, e2)) = ok (x3, e3) ∧
      x3.val = w.val / 2 ^ e3.val ∧ 1 ≤ x3.val ∧ x3.val < 2 ^ 4 ∧ e3.val ≤ 28 := by
    by_cases c : x2 ≥ p4
    · have c' : 2 ^ 4 ≤ x2.val := by rw [← hp4]; exact c
      obtain ⟨x3, hx3, hx3v, _⟩ := success (U64.ShiftRight_IScalar_spec x2 4#i32 (by decide) (by decide))
      obtain ⟨e3, he3, he3v⟩ := success (U32.add_spec (x := e2) (y := 4#u32) (by rw [u32_max_val, SwiftSpec.maxU32]; simp; omega))
      have hx3_eq : x3.val = x2.val / 2 ^ 4 := by
        rw [hx3v, show IScalar.toNat 4#i32 = 4 by decide, Nat.shiftRight_eq_div_pow]
      refine ⟨x3, e3, by simp only [c, ↓reduceIte, hx3, he3, bind_ok], ?_, ?_, ?_, by simp at he3v; omega⟩
      · rw [hx3_eq, hx2v, Nat.div_div_eq_div_mul, ← pow_add]; simp [he3v]
      · rw [hx3_eq]; omega
      · rw [hx3_eq]; omega
    · have c' : x2.val < 2 ^ 4 := by rw [← hp4]; exact Nat.lt_of_not_ge c
      exact ⟨x2, e2, by simp only [c, ↓reduceIte], hx2v, hx2_lo, c', by omega⟩
  obtain ⟨x3, e3, hs3, hx3v, hx3_lo, hx3_hi, he3⟩ := step3
  have step4 : ∃ x4 e4,
      (if x3 ≥ p2 then do
          let x4 ← x3 >>> 2#i32; let e4 ← e3 + 2#u32; ok (x4, e4)
        else ok (x3, e3)) = ok (x4, e4) ∧
      x4.val = w.val / 2 ^ e4.val ∧ 1 ≤ x4.val ∧ x4.val < 2 ^ 2 ∧ e4.val ≤ 30 := by
    by_cases c : x3 ≥ p2
    · have c' : 2 ^ 2 ≤ x3.val := by rw [← hp2]; exact c
      obtain ⟨x4, hx4, hx4v, _⟩ := success (U64.ShiftRight_IScalar_spec x3 2#i32 (by decide) (by decide))
      obtain ⟨e4, he4, he4v⟩ := success (U32.add_spec (x := e3) (y := 2#u32) (by rw [u32_max_val, SwiftSpec.maxU32]; simp; omega))
      have hx4_eq : x4.val = x3.val / 2 ^ 2 := by
        rw [hx4v, show IScalar.toNat 2#i32 = 2 by decide, Nat.shiftRight_eq_div_pow]
      refine ⟨x4, e4, by simp only [c, ↓reduceIte, hx4, he4, bind_ok], ?_, ?_, ?_, by simp at he4v; omega⟩
      · rw [hx4_eq, hx3v, Nat.div_div_eq_div_mul, ← pow_add]; simp [he4v]
      · rw [hx4_eq]; omega
      · rw [hx4_eq]; omega
    · have c' : x3.val < 2 ^ 2 := by rw [← hp2]; exact Nat.lt_of_not_ge c
      exact ⟨x3, e3, by simp only [c, ↓reduceIte], hx3v, hx3_lo, c', by omega⟩
  obtain ⟨x4, e4, hs4, hx4v, hx4_lo, hx4_hi, he4⟩ := step4
  have step5 : ∃ e5,
      (if x4 ≥ p1 then e4 + 1#u32 else ok e4) = ok e5 ∧
      2 ^ e5.val ≤ w.val ∧ w.val < 2 ^ (e5.val + 1) ∧ e5.val ≤ 31 := by
    by_cases c : x4 ≥ p1
    · have c' : 2 ≤ x4.val := by have : p1.val ≤ x4.val := c; rw [hp1] at this; omega
      obtain ⟨e5, he5, he5v⟩ := success (U32.add_spec (x := e4) (y := 1#u32) (by rw [u32_max_val, SwiftSpec.maxU32]; simp; omega))
      have he5_eq : e5.val = e4.val + 1 := by simpa using he5v
      refine ⟨e5, by simp only [c, ↓reduceIte, he5], ?_, ?_, by omega⟩
      · rw [he5_eq, pow_succ]
        have := Nat.mul_le_mul_left (2 ^ e4.val) c'
        have hdm := Nat.div_mul_le_self w.val (2 ^ e4.val)
        rw [← hx4v] at hdm
        nlinarith
      · rw [he5_eq, pow_succ, pow_succ]
        have hlt4 : w.val / 2 ^ e4.val < 4 := by omega
        have hpos : 0 < 2 ^ e4.val := by positivity
        have := (Nat.div_lt_iff_lt_mul hpos).mp hlt4
        omega
    · have c' : x4.val = 1 := by
        have : x4.val < 2 ^ 1 := by rw [← hp1]; exact Nat.lt_of_not_ge c
        omega
      refine ⟨e4, by simp only [c, ↓reduceIte], ?_, ?_, by omega⟩
      · have hdm := Nat.div_mul_le_self w.val (2 ^ e4.val)
        rw [← hx4v, c'] at hdm; omega
      · rw [pow_succ]
        have hlt2 : w.val / 2 ^ e4.val < 2 := by omega
        have hpos : 0 < 2 ^ e4.val := by positivity
        have := (Nat.div_lt_iff_lt_mul hpos).mp hlt2
        omega
  obtain ⟨e5, hs5, hlo5, hhi5, he5⟩ := step5
  have hnotgt : ¬ (e5 > 31#u32) := by
    intro h; have : 31 < e5.val := h; omega
  have hlog : Nat.log2 w.val = e5.val :=
    Nat.log2_eq_iff (by omega) |>.mpr ⟨hlo5, hhi5⟩
  refine ⟨e5, ?_, by rw [hlog]; omega, he5, hlo5, hhi5⟩
  have hbind : ∀ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ),
      (do let (x, y) ← ok (a, b); f x y) = f a b := fun _ _ _ => by rw [bind_ok]; rfl
  rw [hs1, hbind, h8, bind_ok, hs2, hbind, h4, bind_ok, hs3, hbind, h2, bind_ok, hs4, hbind,
    h1, bind_ok, hs5, bind_ok]
  simp [hnotgt]

theorem mantissa_of_refines (w : U64) (e : U32) (he : e.val ≤ 31)
    (hlo : 2 ^ e.val ≤ w.val) (hhi : w.val < 2 ^ (e.val + 1)) :
    ∃ r, swift.mantissa_of w e = ok r ∧
      r.val = SwiftSpec.mantissaOf w.val e.val ∧ r.val ≤ 3 := by
  unfold swift.mantissa_of SwiftSpec.mantissaOf
  by_cases hlt2 : e < 2#u32
  · have hlt2' : e.val < 2 := hlt2
    by_cases h0 : e = 0#u32
    · have h0' : e.val = 0 := by rw [h0]; rfl
      exact ⟨0#u32, by simp [h0], by simp [h0'], by decide⟩
    · have h1 : e.val = 1 := by
        have : e.val ≠ 0 := fun z => h0 (UScalar.eq_of_val_eq (by rw [z]; rfl))
        omega
      have hw2 : w ≥ 2#u64 := by
        show (2#u64).val ≤ w.val; rw [h1] at hlo; simpa using hlo
      obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := w) (y := 2#u64) hw2)
      have hd_le : d.val ≤ 1 := by rw [h1] at hhi; simp at hdv; omega
      refine ⟨UScalar.cast .U32 d, by simp [hlt2, h0, hw2, hd], ?_, ?_⟩
      · rw [cast_u64_u32 (by rw [u32_max_val, SwiftSpec.maxU32]; omega), hdv]
        simp [h1]
      · rw [cast_u64_u32 (by rw [u32_max_val, SwiftSpec.maxU32]; omega)]; omega
  · have hge2 : 2 ≤ e.val := Nat.not_lt.mp hlt2
    obtain ⟨sh, hsh, hshv, _⟩ := success (U32.sub_spec (x := e) (y := 2#u32) (by simp; omega))
    have hsh_eq : sh.val = e.val - 2 := by simpa using hshv
    obtain ⟨sr, hsr, hsrv, _⟩ := success (U64.ShiftRight_spec (x := w) (y := sh) (by
      rw [hsh_eq]; omega))
    have hmask : (sr &&& 3#u64).val = sr.val % 4 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod sr.val 2
    have hle : (sr &&& 3#u64).val ≤ U32.max := by rw [hmask, u32_max_val, SwiftSpec.maxU32]; omega
    refine ⟨UScalar.cast .U32 (sr &&& 3#u64), by simp only [hlt2, ↓reduceIte, hsh, hsr, lift, bind_ok], ?_, ?_⟩
    · rw [cast_u64_u32 hle, hmask, hsrv, hsh_eq, Nat.shiftRight_eq_div_pow, ite_eq_right (by omega)]
    · rw [cast_u64_u32 hle, hmask]; omega

theorem scale_bin_refines (w w_min w_max : U64) (hmin : 1 ≤ w_min.val) (hmax : w_max.val ≤ 2 ^ 32) :
    ∃ r, swift.scale_bin w w_min w_max = ok r ∧
      r.val = SwiftSpec.scaleBin w.val w_min.val w_max.val ∧
      r.val < SwiftSpec.scaleTableLen := by
  unfold swift.scale_bin SwiftSpec.scaleBin
  by_cases hle : w ≤ w_min
  · have hle' : w.val ≤ w_min.val := hle
    exact ⟨0#usize, by simp [hle], by simp [hle'], by decide⟩
  · have hgt_min : w_min.val < w.val := Nat.lt_of_not_ge hle
    by_cases hge : w ≥ w_max
    · have hge' : w_max.val ≤ w.val := hge
      obtain ⟨b, hb, hbv, _⟩ := success (Usize.sub_spec (x := swift.SWIFT_SCALE_TABLE_LEN) (y := 1#usize)
        (by simp [scale_table_len_val, SwiftSpec.scaleTableLen]))
      refine ⟨b, by simp only [hle, hge, ↓reduceIte, hb], ?_, ?_⟩
      · simp only [Nat.not_le.mpr hgt_min, hge', ↓reduceIte, hbv, scale_table_len_val]; rfl
      · simp only [hbv, scale_table_len_val, SwiftSpec.scaleTableLen]; decide
    · have hlt_max : w.val < w_max.val := Nat.lt_of_not_ge hge
      obtain ⟨e, he, hev, he31, hlo, hhi⟩ := octave_of_refines w (by omega) (by omega)
      obtain ⟨q, hq, hqv, hq3⟩ := mantissa_of_refines w e he31 hlo hhi
      obtain ⟨m4, hm4, hm4v⟩ := success (U32.mul_spec (x := 4#u32) (y := e) (by rw [u32_max_val, SwiftSpec.maxU32]; simp; omega))
      obtain ⟨p1, hp1, hp1v⟩ := success (U32.add_spec (x := 1#u32) (y := m4) (by rw [u32_max_val, SwiftSpec.maxU32]; simp [hm4v]; omega))
      obtain ⟨p2, hp2, hp2v⟩ := success (U32.add_spec (x := p1) (y := q) (by rw [u32_max_val, SwiftSpec.maxU32]; simp [hp1v, hm4v]; omega))
      refine ⟨UScalar.cast .Usize p2, by simp only [hle, hge, ↓reduceIte, he, hq, hm4, hp1, hp2, bind_ok], ?_, ?_⟩
      · rw [cast_u32_usize, hp2v, hp1v, hm4v, hqv, hev]
        simp [Nat.not_le.mpr hgt_min, Nat.not_le.mpr hlt_max]
      · rw [cast_u32_usize, hp2v, hp1v, hm4v]
        simp only [show (1#u32).val = 1 from rfl, show (4#u32).val = 4 from rfl, SwiftSpec.scaleTableLen]
        omega

theorem interior_rep_refines (idx : Usize) (hidx : idx.val < 128) :
    ∃ r, swift.interior_rep idx = ok r ∧
      r.val = SwiftSpec.interiorRep idx.val ∧ r.val < 2 ^ 32 := by
  unfold swift.interior_rep SwiftSpec.interiorRep
  obtain ⟨d, hd, hdv⟩ := success (Usize.div_spec idx (y := 4#usize) (by decide))
  obtain ⟨m, hm, hmv⟩ := success (Usize.rem_spec idx (y := 4#usize) (by decide))
  have hd_le : d.val ≤ 31 := by simp only [show (4#usize).val = 4 from rfl] at hdv; omega
  have hm_le : m.val ≤ 3 := by simp only [show (4#usize).val = 4 from rfl] at hmv; omega
  have he_val : (UScalar.cast .U32 d).val = idx.val / 4 := by
    rw [cast_usize_u32 (by rw [u32_max_val, SwiftSpec.maxU32]; omega), hdv]; rfl
  have hq_val : (UScalar.cast .U64 m).val = idx.val % 4 := by
    rw [cast_usize_u64, hmv]; rfl
  simp only [hd, hm, lift, bind_ok]
  by_cases h0 : UScalar.cast .U32 d = 0#u32
  · have h0' : idx.val / 4 = 0 := by rw [← he_val, h0]; rfl
    exact ⟨1#u64, by simp [h0], by simp [h0'], by decide⟩
  · have hne0 : idx.val / 4 ≠ 0 := fun z => h0 (UScalar.eq_of_val_eq (by rw [he_val, z]; rfl))
    by_cases h1 : UScalar.cast .U32 d = 1#u32
    · have h1' : idx.val / 4 = 1 := by rw [← he_val, h1]; rfl
      by_cases hqgt : UScalar.cast .U64 m > 1#u64
      · have hqgt' : 1 < idx.val % 4 := by rw [← hq_val]; exact hqgt
        obtain ⟨s, hs, hsv⟩ := success (U64.add_spec (x := 2#u64) (y := 1#u64) (by rw [u64_max_val]; decide))
        refine ⟨s, by rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left hqgt, bind_ok, hs], ?_, ?_⟩
        · rw [hsv]; simp [h1', min_eq_right (Nat.le_of_lt hqgt')]
        · rw [hsv]; decide
      · have hqle' : idx.val % 4 ≤ 1 := by rw [← hq_val]; exact Nat.not_lt.mp hqgt
        obtain ⟨s, hs, hsv⟩ := success (U64.add_spec (x := 2#u64) (y := UScalar.cast .U64 m)
          (by rw [u64_max_val, SwiftSpec.maxU64, hq_val]; simp; omega))
        refine ⟨s, by rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right hqgt, bind_ok, hs], ?_, ?_⟩
        · rw [hsv, hq_val]; simp [h1', min_eq_left hqle']
        · rw [hsv, hq_val]; simp only [show (2#u64).val = 2 from rfl]; omega
    · have hge2 : 2 ≤ idx.val / 4 := by
        have : idx.val / 4 ≠ 1 := fun z => h1 (UScalar.eq_of_val_eq (by rw [he_val, z]; rfl))
        omega
      obtain ⟨base, hbase, hbasev⟩ := success (U64.add_spec (x := 4#u64) (y := UScalar.cast .U64 m)
        (by rw [u64_max_val, SwiftSpec.maxU64, hq_val]; simp; omega))
      obtain ⟨sh, hsh, hshv, _⟩ := success (U32.sub_spec (x := UScalar.cast .U32 d) (y := 2#u32)
        (by rw [he_val]; simp; omega))
      have hsh_eq : sh.val = idx.val / 4 - 2 := by rw [hshv, he_val]; rfl
      obtain ⟨res, hres, hresv, _⟩ := success (U64.ShiftLeft_spec base sh (by
        rw [hsh_eq]; omega))
      have hbase_eq : base.val = 4 + idx.val % 4 := by rw [hbasev, hq_val]; rfl
      have hlt32 : (4 + idx.val % 4) * 2 ^ (idx.val / 4 - 2) < 2 ^ 32 := by
        have hp : 2 ^ (idx.val / 4 - 2) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : 4 + idx.val % 4 ≤ 7 := by omega
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h4 hp) (by decide)
      have hlt64 : (4 + idx.val % 4) * 2 ^ (idx.val / 4 - 2) < 2 ^ 64 :=
        hlt32.trans (by decide)
      refine ⟨res, by simp only [h0, h1, ↓reduceIte, hbase, hsh, hres, bind_ok], ?_, ?_⟩
      · rw [hresv, hbase_eq, hsh_eq, Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq,
          Nat.mod_eq_of_lt hlt64]
        simp [hne0, show idx.val / 4 ≠ 1 by omega]
      · rw [hresv, hbase_eq, hsh_eq, Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq,
          Nat.mod_eq_of_lt hlt64]
        exact hlt32

theorem bin_window_refines (b : Usize) (w_min w_max : U64)
    (hb : b.val < SwiftSpec.scaleTableLen) (hle : w_min.val ≤ w_max.val) (hmax : w_max.val ≤ 2 ^ 32) :
    ∃ r, swift.bin_window b w_min w_max = ok r ∧
      r.val = SwiftSpec.binWindow b.val w_min.val w_max.val ∧ r.val ≤ 2 ^ 32 := by
  unfold swift.bin_window SwiftSpec.binWindow
  by_cases h0 : b = 0#usize
  · have h0' : b.val = 0 := by rw [h0]; rfl
    exact ⟨w_min, by simp [h0], by simp [h0'], hle.trans hmax⟩
  · have hpos : 0 < b.val := by
      rcases Nat.eq_zero_or_pos b.val with e | e
      · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) h0
      · exact e
    obtain ⟨bp1, hbp1, hbp1v⟩ := success (Usize.add_spec (x := b) (y := 1#usize) (by
      have := usize_max_ge_u32; simp only [SwiftSpec.scaleTableLen] at hb; simp; omega))
    have hbp1_eq : bp1.val = b.val + 1 := by simpa using hbp1v
    by_cases htop : bp1 ≥ swift.SWIFT_SCALE_TABLE_LEN
    · have htop' : b.val + 1 ≥ SwiftSpec.scaleTableLen := by
        rw [← hbp1_eq, ← scale_table_len_val]; exact htop
      exact ⟨w_max, by simp only [h0, ↓reduceIte, hbp1, bind_ok, htop], by simp [show b.val ≠ 0 by omega, htop'], hmax⟩
    · have hmid : b.val + 1 < SwiftSpec.scaleTableLen := by
        rw [← hbp1_eq, ← scale_table_len_val]; exact Nat.lt_of_not_ge htop
      obtain ⟨bm1, hbm1, hbm1v, _⟩ := success (Usize.sub_spec (x := b) (y := 1#usize) (by simp; omega))
      have hbm1_eq : bm1.val = b.val - 1 := by simpa using hbm1v
      obtain ⟨rep, hrep, hrepv, _⟩ := interior_rep_refines bm1 (by
        simp only [SwiftSpec.scaleTableLen] at hmid; omega)
      obtain ⟨cl, hcl, hclv⟩ := clamp_u64_refines rep w_min w_max hle
      refine ⟨cl, by simp only [h0, ↓reduceIte, hbp1, htop, hbm1, hrep, hcl, bind_ok], ?_, ?_⟩
      · rw [hclv, hrepv, hbm1_eq]
        simp [show b.val ≠ 0 by omega, Nat.not_le.mpr hmid]
      · rw [hclv, SwiftSpec.clampNat]; omega

private theorem build_scale_table_loop_refines (w_min w_max flow_scale_ns : U64)
    (hle : w_min.val ≤ w_max.val) (hmax : w_max.val ≤ 2 ^ 32) :
    ∀ rem (entries : Aeneas.Std.Array U64 130#usize) (b : Usize),
      b.val + rem = SwiftSpec.scaleTableLen →
      (∀ i < b.val, (entries.val[i]?.getD 0#u64).val =
        SwiftSpec.scaleTableEntry i w_min.val w_max.val flow_scale_ns.val) →
      ∃ out, swift.build_scale_table_loop w_min w_max flow_scale_ns entries b = ok out ∧
        ∀ i < SwiftSpec.scaleTableLen,
          (out.val[i]?.getD 0#u64).val =
            SwiftSpec.scaleTableEntry i w_min.val w_max.val flow_scale_ns.val := by
  intro rem
  induction rem with
  | zero =>
    intro entries b hb hinv
    rw [swift.build_scale_table_loop.eq_def]
    have hnot : ¬ (b < swift.SWIFT_SCALE_TABLE_LEN) := by
      intro h; have : b.val < SwiftSpec.scaleTableLen := by simpa [scale_table_len_val] using h
      omega
    refine ⟨entries, by simp [hnot], ?_⟩
    intro i hi; exact hinv i (by omega)
  | succ r ih =>
    intro entries b hb hinv
    rw [swift.build_scale_table_loop.eq_def]
    have hlt : b < swift.SWIFT_SCALE_TABLE_LEN := by
      show b.val < swift.SWIFT_SCALE_TABLE_LEN.val
      rw [scale_table_len_val]; omega
    obtain ⟨w, hw, hwv, hw32⟩ := bin_window_refines b w_min w_max (by omega) hle hmax
    obtain ⟨val, hval, hvalv, _⟩ := flow_scale_exact_refines w w_min w_max flow_scale_ns
      hw32 (hle.trans hmax) hmax
    obtain ⟨entries', hentries', hentries'v⟩ := success (Aeneas.Std.Array.update_spec entries b val
      (by simp only [SwiftSpec.scaleTableLen] at hb; simp; omega))
    obtain ⟨b1, hb1, hb1v⟩ := success (Usize.add_spec (x := b) (y := 1#usize) (by
      have := usize_max_ge_u32; simp only [SwiftSpec.scaleTableLen] at hb; simp; omega))
    have hb1_eq : b1.val = b.val + 1 := by simpa using hb1v
    simp only [hlt, ↓reduceIte, hw, hval, hentries', hb1, bind_ok]
    apply ih entries' b1 (by omega)
    intro i hi
    by_cases heq : i = b.val
    · subst heq
      have hlen : entries.val.length = 130 := entries.property
      have hset : entries'.val = entries.val.set b.val val := by rw [hentries'v]; simp [Aeneas.Std.Array.set]
      rw [hset, List.getElem?_set_self (by simp only [SwiftSpec.scaleTableLen] at hb; omega)]
      simp only [Option.getD_some, hvalv, hwv, SwiftSpec.scaleTableEntry]
    · have hlt_b : i < b.val := by omega
      have hset : entries'.val = entries.val.set b.val val := by rw [hentries'v]; simp [Aeneas.Std.Array.set]
      rw [hset, List.getElem?_set_ne (by omega)]
      exact hinv i hlt_b

/-- `build_scale_table` populates every bin `b < 130` with `SwiftSpec.scaleTableEntry`. -/
theorem build_scale_table_refines (w_min w_max flow_scale_ns : U64)
    (hle : w_min.val ≤ w_max.val) (hmax : w_max.val ≤ 2 ^ 32) :
    ∃ table, swift.build_scale_table w_min w_max flow_scale_ns = ok table ∧
      ∀ b < SwiftSpec.scaleTableLen,
        (table.entries.val[b]?.getD 0#u64).val =
          SwiftSpec.scaleTableEntry b w_min.val w_max.val flow_scale_ns.val := by
  unfold swift.build_scale_table
  obtain ⟨out, hout, hspec⟩ := build_scale_table_loop_refines w_min w_max flow_scale_ns hle hmax
    SwiftSpec.scaleTableLen (Aeneas.Std.Array.repeat 130#usize 0#u64) 0#usize
    (by simp [SwiftSpec.scaleTableLen]) (by intro i hi; simp at hi)
  exact ⟨⟨out⟩, by simp [hout], hspec⟩

/-- `lookup_flow_scale` equals `SwiftSpec.flowScaleDelay` on any table built by `build_scale_table`. -/
theorem lookup_flow_scale_refines (table : swift.SwiftScaleTable) (w w_min w_max flow_scale_ns : U64)
    (hmin : 1 ≤ w_min.val) (hmax : w_max.val ≤ 2 ^ 32)
    (htable : ∀ b < SwiftSpec.scaleTableLen,
      (table.entries.val[b]?.getD 0#u64).val =
        SwiftSpec.scaleTableEntry b w_min.val w_max.val flow_scale_ns.val) :
    ∃ r, swift.lookup_flow_scale table w w_min w_max = ok r ∧
      r.val = SwiftSpec.flowScaleDelay w.val w_min.val w_max.val flow_scale_ns.val ∧
      r.val ≤ flow_scale_ns.val := by
  unfold swift.lookup_flow_scale SwiftSpec.flowScaleDelay
  obtain ⟨bin, hbin, hbinv, hbin_lt⟩ := scale_bin_refines w w_min w_max hmin hmax
  obtain ⟨v, hv, hvv⟩ := success (Aeneas.Std.Array.index_usize_spec table.entries bin
    (by simp only [SwiftSpec.scaleTableLen] at hbin_lt; simpa using hbin_lt))
  have hv_eq : v.val = SwiftSpec.scaleTableEntry bin.val w_min.val w_max.val flow_scale_ns.val := by
    have hlen : table.entries.val.length = 130 := table.entries.property
    have hget : table.entries.val[bin.val]? = some v := by
      rw [List.getElem?_eq_getElem (by simp only [SwiftSpec.scaleTableLen] at hbin_lt; omega)]
      congr 1; exact hvv.symm
    have := htable bin.val hbin_lt
    rwa [hget, Option.getD_some] at this
  have hle_fs : v.val ≤ flow_scale_ns.val := by
    rw [hv_eq, SwiftSpec.scaleTableEntry]
    unfold SwiftSpec.flowScaleExact
    by_cases h1 : flow_scale_ns.val = 0 ∨ SwiftSpec.binWindow bin.val w_min.val w_max.val ≥ w_max.val
    · rw [ite_eq_left h1]; exact Nat.zero_le _
    · rw [ite_eq_right h1]
      by_cases h2 : SwiftSpec.binWindow bin.val w_min.val w_max.val ≤ w_min.val
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        dsimp only
        by_cases h3 : SwiftSpec.sqrtScale w_max.val ≤ SwiftSpec.sqrtScale w_min.val ∨
            SwiftSpec.sqrtScale (SwiftSpec.binWindow bin.val w_min.val w_max.val) = 0 ∨
            SwiftSpec.sqrtScale w_max.val ≤ SwiftSpec.sqrtScale (SwiftSpec.binWindow bin.val w_min.val w_max.val)
        · rw [ite_eq_left h3]; exact Nat.zero_le _
        · rw [ite_eq_right h3]
          have hgt_min : w_min.val < SwiftSpec.binWindow bin.val w_min.val w_max.val := Nat.lt_of_not_ge h2
          have hs_le : SwiftSpec.sqrtScale w_min.val ≤ SwiftSpec.sqrtScale (SwiftSpec.binWindow bin.val w_min.val w_max.val) := by
            unfold SwiftSpec.sqrtScale
            exact Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ (Nat.le_of_lt hgt_min))
          have hden_pos : 0 < SwiftSpec.sqrtScale (SwiftSpec.binWindow bin.val w_min.val w_max.val) *
              (SwiftSpec.sqrtScale w_max.val - SwiftSpec.sqrtScale w_min.val) :=
            Nat.mul_pos (by omega) (by omega)
          have hnf_le : SwiftSpec.sqrtScale w_min.val *
              (SwiftSpec.sqrtScale w_max.val - SwiftSpec.sqrtScale (SwiftSpec.binWindow bin.val w_min.val w_max.val)) ≤
              SwiftSpec.sqrtScale (SwiftSpec.binWindow bin.val w_min.val w_max.val) *
              (SwiftSpec.sqrtScale w_max.val - SwiftSpec.sqrtScale w_min.val) :=
            Nat.mul_le_mul hs_le (by omega)
          rw [Nat.mul_assoc]
          exact (Nat.div_le_iff_le_mul_add_pred hden_pos).mpr (by
            have := Nat.mul_le_mul_left flow_scale_ns.val hnf_le
            rw [Nat.mul_comm _ flow_scale_ns.val]; omega)
  refine ⟨v, by simp [hbin, hv], ?_, hle_fs⟩
  rw [hv_eq, hbinv]

/-- `fabric_delay_target` refines `SwiftSpec.fabricDelayTarget` on any valid sender and table. -/
theorem fabric_delay_target_refines (sender : image.SwiftGenerator) (table : swift.SwiftScaleTable)
    (hmax_pkts : sender.max_cwnd_packets.val ≤ SwiftSpec.maxCwndPacketsBound)
    (hmin : 1 ≤ sender.min_cwnd_q16.val)
    (hsum : sender.base_target_ns.val + sender.hop_ns.val * sender.forward_hops.val +
      sender.flow_scale_ns.val ≤ SwiftSpec.maxU64)
    (htable : ∀ b < SwiftSpec.scaleTableLen,
      (table.entries.val[b]?.getD 0#u64).val =
        SwiftSpec.scaleTableEntry b sender.min_cwnd_q16.val
          (sender.max_cwnd_packets.val * SwiftSpec.Q16) sender.flow_scale_ns.val) :
    ∃ r, swift.fabric_delay_target sender table = ok r ∧
      r.val = SwiftSpec.fabricDelayTarget sender.base_target_ns.val sender.hop_ns.val
        sender.forward_hops.val sender.flow_scale_ns.val sender.fcwnd_q16.val
        sender.min_cwnd_q16.val (sender.max_cwnd_packets.val * SwiftSpec.Q16) := by
  unfold swift.fabric_delay_target SwiftSpec.fabricDelayTarget
  obtain ⟨w_max, hwmax, hwmaxv⟩ := success (U64.mul_spec (x := sender.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
    rw [q16_val, u64_max_val]
    have hb : SwiftSpec.maxCwndPacketsBound * SwiftSpec.Q16 ≤ SwiftSpec.maxU64 := by decide
    exact (Nat.mul_le_mul_right _ hmax_pkts).trans hb))
  have hwmax_le : w_max.val ≤ 2 ^ 32 := by
    rw [hwmaxv, q16_val]; simp only [SwiftSpec.maxCwndPacketsBound, SwiftSpec.Q16] at hmax_pkts ⊢; omega
  obtain ⟨fa, hfa, hfav, hfa_le⟩ := lookup_flow_scale_refines table sender.fcwnd_q16
    sender.min_cwnd_q16 w_max sender.flow_scale_ns hmin hwmax_le
    (by simpa [hwmaxv, q16_val] using htable)
  obtain ⟨ha, hha, hhav⟩ := success (U64.mul_spec (x := sender.hop_ns) (y := UScalar.cast .U64 sender.forward_hops)
    (by rw [cast_u32_u64, u64_max_val]; omega))
  obtain ⟨bh, hbh, hbhv⟩ := success (U64.add_spec (x := sender.base_target_ns) (y := ha)
    (by rw [hhav, cast_u32_u64, u64_max_val]; omega))
  obtain ⟨tot, htot, htotv⟩ := success (U64.add_spec (x := bh) (y := fa)
    (by rw [hbhv, hhav, cast_u32_u64, u64_max_val]; omega))
  refine ⟨tot, by simp only [hwmax, hfa, lift, hha, hbh, htot, bind_ok], ?_⟩
  rw [htotv, hbhv, hhav, cast_u32_u64, hfav, hwmaxv, q16_val]

end SwiftProof
