import Proof.DcqcnHost.Words
import Proof.DcqcnHost.AlphaMath

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

/-- The full product fits in 128 bits. Shifting a Q63 multiple back down
    never gives more than the original word, so narrowing is exact. -/
private theorem mul_shr63_eq (a b : U64) (ha : a.val ≤ alphaOne) :
    ∃ r, mul_shr63 a b = ok r ∧ r.val = a.val * b.val / alphaOne := by
  have prodBound : (UScalar.cast .U128 a).val * (UScalar.cast .U128 b).val ≤ U128.max := by
    rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq]
    exact wide_bound (u64_le a) (u64_le b) (Nat.zero_le _)
  obtain ⟨p, hp, hpv⟩ := success (U128.mul_spec prodBound)
  obtain ⟨q, hq, hqv, _⟩ := success (U128.ShiftRight_IScalar_spec p 63#i32 (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow, hpv, U64.cast_U128_val_eq, U64.cast_U128_val_eq] at hqv
  change q.val = a.val * b.val / alphaOne at hqv
  have narrow : q.val ≤ b.val := by
    rw [hqv]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ ha)
  refine ⟨UScalar.cast .U64 q, ?_, ?_⟩
  · simp only [mul_shr63, lift, bind_ok, hp, hq]
  · have hlt := narrow.trans (u64_le b)
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (hlt.trans_lt (by decide)), hqv]

/-- Induction on the remaining tick count gives termination as well as
    equality to the reference decay, including the early stop at zero. -/
private theorem decay_loop (c : Config) (k a n : U64) (hk : k.val = alphaOne - c.gQ63)
    (hg : c.gQ63 ≤ alphaOne) (ha : a.val ≤ alphaOne) :
    ∃ r, DcqcnController.alpha_through_loop k a n = ok r ∧ r.val = decay c n.val a.val := by
  induction hn : n.val generalizing n a with
  | zero =>
    have h : n = 0#u64 := UScalar.eq_imp _ _ hn
    refine ⟨a, ?_, rfl⟩
    rw [DcqcnController.alpha_through_loop.eq_1, h]
    rfl
  | succ m ih =>
    have hnz : n ≠ 0#u64 := by
      rw [ne_eq, UScalar.eq_equiv, hn]
      exact Nat.succ_ne_zero m
    rw [DcqcnController.alpha_through_loop.eq_1, ite_eq_left (bne_iff_ne.mpr hnz), decay]
    by_cases h : a = 0#u64
    · subst a
      exact ⟨0#u64, rfl, rfl⟩
    have haz : a.val ≠ 0 := fun e => h (UScalar.eq_imp _ _ e)
    rw [ite_eq_left (bne_iff_ne.mpr h), ite_eq_right haz]
    obtain ⟨a', hstep, ha'⟩ := mul_shr63_eq k a (hk.le.trans (Nat.sub_le _ _))
    have hstepval : a'.val = alphaStep c a.val false := by
      rw [ha', hk, alpha_step_eq]
      rfl
    obtain ⟨n', hsub, hn', _⟩ := success (U64.sub_spec (x := n) (y := 1#u64)
      (by change 1 ≤ n.val; omega))
    have hrem : n'.val = m := by rw [hn', hn]; rfl
    obtain ⟨r, hr, hrv⟩ := ih a' n' (hstepval.le.trans (alpha_step_le c _ false hg ha)) hrem
    refine ⟨r, ?_, ?_⟩
    · simp only [hstep, hsub, bind_ok, hr]
    · rw [hrv, hstepval]

/-- Callers pass a cut time strictly below an exclusive bound, or the
    predecessor of the bound. Both exclude the sentinel itself. The final
    inequality accounts for the ticks when the caller adds their counts. -/
theorem alpha_through_refines (s : DcqcnController) (t : U64)
    (ht : t.val < maxU64) (hi : 0 < s.config.alpha_interval_ns.val)
    (hg : s.config.g_q63.val ≤ alphaOne) (ha : s.alpha_q63.val ≤ alphaOne) :
    ∃ n r, s.alpha_through t = ok (n, r) ∧ r.config = s.config ∧
      (state r, n.val) = alphaThrough (cfg s.config) (state s) t.val ∧
      r.alpha_q63.val ≤ alphaOne ∧ s.next_alpha_ns.val + n.val ≤ r.next_alpha_ns.val := by
  unfold state DcqcnController.alpha_through alphaThrough
  simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv,
    UScalar.eq_equiv, max_val]
  by_cases h : t.val < s.next_alpha_ns.val
  · exact ⟨0#u64, s, by rw [ite_eq_left h], rfl, by rw [ite_eq_left (Or.inl h)]; rfl,
      ha, Nat.le_refl _⟩
  have htime := Nat.le_of_not_lt h
  have hsent : s.next_alpha_ns.val ≠ maxU64 := (htime.trans_lt ht).ne
  rw [ite_eq_right h, ite_eq_right hsent, ite_eq_right (not_or.mpr ⟨h, hsent⟩)]

  -- Count all instants through t, including an exact tie.
  obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec htime)
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec d (y := s.config.alpha_interval_ns) hi.ne'
  rw [hdv] at hqv
  have qle : q.val ≤ t.val - s.next_alpha_ns.val := hqv.le.trans (Nat.div_le_self _ _)
  have hqmax := (qle.trans (Nat.sub_le _ _)).trans_lt ht
  obtain ⟨n, hn, hnv⟩ := success (U64.add_spec (x := q) (y := 1#u64)
    (by rw [U64.max_eq]; exact hqmax))
  change n.val = q.val + 1 at hnv
  have hbudget : s.next_alpha_ns.val + n.val ≤ maxU64 := by omega

  -- The pending flag matters only on the first tick.
  obtain ⟨k, hk, hkv, _⟩ := success (U64.sub_spec (x := 9223372036854775808#u64)
    (y := s.config.g_q63) hg)
  change k.val = alphaOne - (cfg s.config).gQ63 at hkv
  obtain ⟨a, hmul, hav⟩ := mul_shr63_eq k s.alpha_q63 (hkv.le.trans (Nat.sub_le _ _))
  have hfirst := alpha_step_le (cfg s.config) s.alpha_q63.val s.alpha_pending hg ha
  have hstep : ∃ first : U64,
      (if s.alpha_pending then a + s.config.g_q63 else ok a) = ok first ∧
      first.val = alphaStep (cfg s.config) s.alpha_q63.val s.alpha_pending := by
    rw [alpha_step_eq, ← hkv, ← hav] at hfirst ⊢
    cases hp : s.alpha_pending
    · exact ⟨a, rfl, rfl⟩
    · rw [hp] at hfirst
      exact success (U64.add_spec (x := a) (y := s.config.g_q63)
        (hfirst.trans (by rw [U64.max_eq]; decide)))
  obtain ⟨first, hstep, hf⟩ := hstep
  obtain ⟨rem, hrem, hrv, _⟩ := success (U64.sub_spec (x := n) (y := 1#u64)
    (by change 1 ≤ n.val; omega))
  obtain ⟨last, hloop, hl⟩ := decay_loop (cfg s.config) k first rem hkv hg (hf.le.trans hfirst)

  -- Widen first, then saturate only when converting the new timer to u64.
  have hwide : (core.convert.num.FromU128U64.from n).val *
      (core.convert.num.FromU128U64.from s.config.alpha_interval_ns).val +
      (core.convert.num.FromU128U64.from s.next_alpha_ns).val ≤ U128.max := by
    simp only [core.convert.num.FromU128U64.from_val_eq]
    exact wide_bound (u64_le _) (u64_le _) (u64_le _)
  obtain ⟨p, hp, hpv⟩ := success (U128.mul_spec ((Nat.le_add_right _ _).trans hwide))
  rw [← hpv] at hwide
  obtain ⟨adv, hadv, hadvv⟩ := success (U128.add_spec hwide)
  obtain ⟨result, htry, hnext⟩ := try_from_saturates adv
  simp only [hadvv, hpv, core.convert.num.FromU128U64.from_val_eq] at hnext
  rw [Nat.add_comm _ s.next_alpha_ns.val] at hnext

  refine ⟨n, { s with alpha_q63 := last, alpha_pending := false,
                      next_alpha_ns := result.unwrap_or core.num.U64.MAX }, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [hd, hq, hn, alpha_one_eq, hk, hmul, hstep, hrem, hloop, lift,
      hp, hadv, htry, bind_ok]
  · simp only [hl, hf, hrv, hnext, hnv, hqv]
    rfl
  · exact hl.le.trans (decay_le _ _ _ hg (hf.le.trans hfirst))
  · exact (Nat.le_min.mpr ⟨hbudget,
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hi) _⟩).trans hnext.ge

end DcqcnHostProof
