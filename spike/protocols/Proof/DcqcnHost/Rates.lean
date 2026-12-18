import Proof.DcqcnHost.Bridge
import Proof.DcqcnHost.Cut

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

/-- Saturating before the cap is harmless because the cap fits in a word. -/
private theorem capped_add (x y cap : U64) :
    (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add x y) cap).val =
      min cap.val (x.val + y.val) := by
  rw [core.cmp.impls.OrdU64.min_val, sat_val, later]
  have := u64_le cap
  omega

theorem increase_fire_refines (s : DcqcnController) (t : U64)
    (hf : s.config.fast_recovery_steps.val < 2 ^ 32 - 1) :
    ∃ r, s.increase_fire t = ok r ∧ r.config = s.config ∧
      state r = increaseFire (cfg s.config) (state s) t.val := by
  simp only [DcqcnController.increase_fire, lift, bind_ok, UScalar.eq_equiv,
    gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv, ← apply_ite ok]
  generalize ht :
    (if s.stage.val = s.config.fast_recovery_steps.val then (_ : U64) else _) = target
  -- Both halves are rounded down separately and thus their sum fits in a word.
  obtain ⟨a, ea, va⟩ := UScalar.div_spec s.current_rate_bps (y := 2#u64) (by decide)
  obtain ⟨b, eb, vb⟩ := UScalar.div_spec target (y := 2#u64) (by decide)
  change a.val = s.current_rate_bps.val / 2 at va
  change b.val = target.val / 2 at vb
  have hab : a.val + b.val ≤ U64.max := by
    rw [U64.max_eq]
    have hc := U64.le_max s.current_rate_bps
    have htgt := U64.le_max target
    omega
  obtain ⟨rate, er, vr⟩ := success (U64.add_spec hab)
  simp only [ea, eb, er, bind_ok]
  by_cases h : s.stage.val ≤ s.config.fast_recovery_steps.val
  · have hs : s.stage.val + (1#u32).val ≤ U32.max := by
      simp [U32.max_eq]
      omega
    obtain ⟨stage, es, vs⟩ := success (U32.add_spec hs)
    simp only [h, ↓reduceIte, es, bind_ok]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [state, cfg, increaseFire, h, ↓reduceIte, sat_val, vr, va, vb, vs,
      ← ht, apply_ite UScalar.val, capped_add]
    rfl
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [state, cfg, increaseFire, h, ↓reduceIte, sat_val, vr, va, vb,
      ← ht, apply_ite UScalar.val, capped_add]
    rfl

theorem decrease_check_refines (s : DcqcnController) (t : U64)
    (ha : s.alpha_q63.val ≤ alphaOne) :
    ∃ r, s.decrease_check t = ok r ∧ r.config = s.config ∧
      state r = decreaseCheck (cfg s.config) (state s) t.val := by
  have hp : (core.convert.num.FromU128U64.from s.current_rate_bps).val *
      (core.convert.num.FromU128U64.from s.alpha_q63).val ≤ U128.max := by
    simp only [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    exact le_trans (Nat.mul_le_mul (u64_le s.current_rate_bps) ha) (by decide)
  obtain ⟨p, ep, vp⟩ := success (U128.mul_spec hp)
  simp only [core.convert.num.FromU128U64.from_val_eq] at vp
  obtain ⟨hi, ehi, vhi, _⟩ :=
    success (U128.ShiftRight_IScalar_spec p 64#i32 (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow] at vhi
  change hi.val = p.val / 2 ^ 64 at vhi
  -- The shift extracts the quotient. The low-word cast extracts the remainder.
  have high : (UScalar.cast .U64 hi).val = p.val / 2 ^ 64 := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, vhi, Nat.mod_eq_of_lt]
    have := U128.le_max p
    omega
  have carry : (core.convert.num.FromU64Bool.from (UScalar.cast .U64 p != 0#u64)).val =
      (if p.val % 2 ^ 64 = 0 then 0 else 1) := by
    simp [core.convert.num.FromU64Bool.from, UScalar.eq_equiv, apply_ite UScalar.val]
  obtain ⟨hfit, hcut⟩ := cut_identity s.current_rate_bps.val s.alpha_q63.val ha
  have limit : (UScalar.cast .U64 hi).val +
      (core.convert.num.FromU64Bool.from (UScalar.cast .U64 p != 0#u64)).val ≤
      s.current_rate_bps.val := by
    rw [high, carry, vp]
    exact hfit
  have bound := (U64.le_max s.current_rate_bps).trans_eq U64.max_eq.symm
  obtain ⟨d, ed, vd⟩ := success (U64.add_spec (le_trans limit bound))
  have hd : d.val ≤ s.current_rate_bps.val := vd ▸ limit
  obtain ⟨r, er, vr, _⟩ := success (U64.sub_spec hd)
  rw [vd, high, carry, vp, hcut] at vr
  simp only [DcqcnController.decrease_check, lift, bind_ok, ← apply_ite ok, ep, ehi, ed, er]
  refine ⟨_, rfl, rfl, ?_⟩
  simp [state, cfg, decreaseCheck, sat_val, vr, UScalar.eq_equiv, max_comm, apply_ite UScalar.val]
  cases s.config.clamp_target_rate <;> by_cases h : s.stage.val = 0 <;> simp [h]

end DcqcnHostProof
