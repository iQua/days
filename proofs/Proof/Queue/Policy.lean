import Proof.Time.Funs
import Proof.Words
import LeanGuard.Days.Semantics

namespace EcnProof

open Aeneas Aeneas.Std Result Protocols RustTime LeanGuard.Days Semantics

theorem mul_fits {x y : Nat} (hx : x ≤ U64.max) (hy : y ≤ U64.max) :
    x * y ≤ U128.max :=
  (Nat.mul_le_mul hx hy).trans (by rw [U64.max_eq, U128.max_eq]; decide)

theorem wide_product (a b : U64) :
    ∃ p, core.convert.num.FromU128U64.from a * core.convert.num.FromU128U64.from b = ok p ∧
      p.val = a.val * b.val := by
  have h : (core.convert.num.FromU128U64.from a).val *
      (core.convert.num.FromU128U64.from b).val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
    apply mul_fits <;> rw [U64.max_eq] <;> apply U64.le_max
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec h)
  rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq] at pv
  exact ⟨p, hp, pv⟩

def cfg (p : model.EcnRampPolicy) : Aqm.RampConfig :=
  ⟨p.capacity_bytes.val, p.kmin_bytes.val, p.kmax_bytes.val,
    p.pmax_numerator.val, p.pmax_denominator.val⟩

def span (c : Aqm.RampConfig) : Nat :=
  c.pmaxDenominator * (c.kmaxBytes - c.kminBytes)

/-- Euclid's algorithm on every pair of words, including (0, 0). -/
theorem gcd_refines (a b : U64) :
    ∃ r, ecn_ramp.gcd a b = ok r ∧ r.val = Nat.gcd a.val b.val := by
  unfold ecn_ramp.gcd
  induction hbval : b.val using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    subst n
    rw [ecn_ramp.gcd_loop.eq_1]
    by_cases hb : b = 0#u64
    · subst b
      refine ⟨a, rfl, ?_⟩
      exact (Nat.gcd_zero_right a.val).symm
    rw [ite_eq_left (bne_iff_ne.mpr hb)]
    have hn : b.val ≠ 0 := fun e => hb (UScalar.eq_imp _ _ e)
    obtain ⟨c, hc, cv⟩ := success (U64.rem_spec a hn)
    have lt : c.val < b.val := by
      rw [cv]
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
    obtain ⟨r, hr, rv⟩ := ih c.val lt b c rfl
    refine ⟨r, ?_, ?_⟩
    · simp only [hc, bind_ok, hr]
    · rw [rv, cv, Nat.gcd_comm b.val, ← Nat.gcd_rec, Nat.gcd_comm]

private theorem saturating_sub (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    Nat.zero_max, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- The span exists exactly when representable, even for a reversed interval. -/
theorem span_refines (p : model.EcnRampPolicy) :
    if span (cfg p) ≤ SplitMix.maxU64 then
      ∃ r, ecn_ramp.ecn_ramp_span p = ok (some r) ∧ r.val = span (cfg p)
    else ecn_ramp.ecn_ramp_span p = ok none := by
  let width := core.num.U64.saturating_sub p.kmax_bytes p.kmin_bytes
  have hs : p.pmax_denominator.val * width.val = span (cfg p) := by
    dsimp only [width, span, cfg]
    rw [saturating_sub]
  have h := U64.checked_mul_bv_spec p.pmax_denominator width
  simp only [ecn_ramp.ecn_ramp_span, lift, bind_ok]
  dsimp only [width] at h hs
  have max_eq : U64.max = SplitMix.maxU64 := by rw [U64.max_eq]; rfl
  split at h
  · rename_i r hm
    rw [hs, max_eq] at h
    rw [ite_eq_left h.1, hm]
    exact ⟨r, rfl, h.2.1⟩
  · rename_i hm
    rw [hs, max_eq] at h
    rw [ite_eq_right (Nat.not_le_of_gt h), hm]

theorem well_formed (c : Aqm.RampConfig) :
    c.wellFormed = true ↔ 0 < c.capacityBytes ∧ 1 ≤ c.kminBytes ∧
      c.kminBytes ≤ c.kmaxBytes ∧ c.kmaxBytes ≤ c.capacityBytes ∧
      0 < c.pmaxNumerator ∧ c.pmaxNumerator ≤ c.pmaxDenominator ∧
      Nat.gcd c.pmaxNumerator c.pmaxDenominator = 1 ∧
      (c.kminBytes ≠ c.kmaxBytes ∨ c.pmaxNumerator = c.pmaxDenominator) ∧
      span c ≤ SplitMix.maxU64 := by
  simp [Aqm.RampConfig.wellFormed, span, and_assoc]

/-- Exact admission for all five-word policies. A Rust error is an ordinary
    return. The reference has no error strings to compare. -/
theorem policy_check_refines (p : model.EcnRampPolicy) :
    if (cfg p).wellFormed then ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ())
    else ∃ e, ecn_ramp.ecn_ramp_policy_check p = ok (.Err e) := by
  obtain ⟨g, hg, gv⟩ := gcd_refines p.pmax_numerator p.pmax_denominator
  obtain ⟨o, ho, hn⟩ : ∃ o, ecn_ramp.ecn_ramp_span p = ok o ∧
      (core.option.Option.is_none o = true ↔ ¬ span (cfg p) ≤ SplitMix.maxU64) := by
    have hs := span_refines p
    split at hs
    · rename_i h
      obtain ⟨r, hr, _⟩ := hs
      exact ⟨_, hr, by simp [core.option.Option.is_none, h]⟩
    · rename_i h
      exact ⟨_, hs, by simp [core.option.Option.is_none, h]⟩
  by_cases hw : (cfg p).wellFormed = true
  · rw [ite_eq_left hw]
    rw [well_formed] at hw
    obtain ⟨cap, lo, hi, lim, num, den, coprime, step, fits⟩ := hw
    have nonempty := not_iff_not.mpr hn |>.mpr (not_not.mpr fits)
    simp only [cfg] at cap lo hi lim num den coprime step
    simp only [ecn_ramp.ecn_ramp_policy_check, hg, ho, bind_ok, ite_eq_right nonempty,
      show (0#u64).val = 0 from rfl, show (1#u64).val = 1 from rfl, bne_iff_ne, ne_eq,
      gt_iff_lt, UScalar.eq_equiv, UScalar.lt_equiv, gv, cap.ne', Nat.ne_of_gt lo,
      Nat.not_lt_of_ge hi, Nat.not_lt_of_ge lim, num.ne', Nat.not_lt_of_ge den, coprime]
    rcases step with h | h <;> simp [h]
  · rw [ite_eq_right hw]
    rw [well_formed] at hw
    simp only [span, cfg] at hw hn
    simp only [ecn_ramp.ecn_ramp_policy_check, hg, ho, bind_ok, bne_iff_ne, ne_eq,
      show (0#u64).val = 0 from rfl, show (1#u64).val = 1 from rfl,
      gt_iff_lt, UScalar.eq_equiv, UScalar.lt_equiv, gv]
    clear hg ho gv
    split_ifs <;> first | exact ⟨_, rfl⟩ | grind only

end EcnProof
