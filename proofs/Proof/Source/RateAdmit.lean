import Proof.Source.Bucket
import Proof.Source.Admit

/-! The validator's rate-source checks (`validate::source::rate`) accept
generators whose sender is consistent in the specification's sense, with
the token and credit premises of the tick theorem. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

theorem pos_of_ne (x : U64) (h : ¬ x = 0#u64) : 0 < x.val := by
  rcases Nat.eq_zero_or_pos x.val with e | e
  · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) h
  · exact e

theorem saturating128 (a b : U128) :
    (core.num.U128.saturating_sub a b).val = a.val - b.val := by
  have := U128.le_max a
  simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U128_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- The facts of an accepted credit arithmetic. -/
def CreditFacts (r : RateGenerator) (cr : validate.source.Credit) : Prop :=
  cr.scale.val = r.rate_denominator.val * 1000000000 ∧
  cr.tick.val = r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ∧
  cr.tick.val ≤ r.packet_size_bytes.val * 8 * cr.scale.val ∧
  r.packet_size_bytes.val * 8 * cr.scale.val - 1 + cr.tick.val ≤ U128.max

/-- The credit arithmetic either refuses or returns the scale and a tick's credit, at most one
full packet's credit per tick, with room for one more tick below a full packet. -/
theorem rate_credit_spec (r : RateGenerator) :
    ∃ res, validate.source.rate_credit r = ok res ∧
      ∀ cr, res = .Ok cr → CreditFacts r cr := by
  obtain ⟨scale, hscale, hsv⟩ := scale_spec r.rate_denominator
  obtain ⟨tick, htick, htv⟩ := tick_spec r.rate_numerator_bits_per_second r.pacing_interval_ns
  obtain ⟨o, ho, hov⟩ := cost_spec r.packet_size_bytes scale
  unfold validate.source.rate_credit
  simp only [hscale, htick, ho, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | none =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, by simp⟩
  | some cost =>
  simp only at hov
  simp only [bind_ok]
  by_cases hgt : tick > cost
  · simp only [hgt, ↓reduceIte]; exact ⟨_, rfl, by simp⟩
  simp only [hgt, ↓reduceIte, lift, bind_ok]
  have hsat : (core.num.U128.saturating_sub cost 1#u128).val = cost.val - 1 :=
    saturating128 cost 1#u128
  have m5 := U128.checked_add_bv_spec (core.num.U128.saturating_sub cost 1#u128) tick
  cases e5 : U128.checked_add (core.num.U128.saturating_sub cost 1#u128) tick with
  | none =>
    simp only [core.option.Option.is_none]
    exact ⟨_, rfl, by simp⟩
  | some room =>
  rw [e5] at m5
  simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, fun cr hcr => ?_⟩
  simp only [core.result.Result.Ok.injEq] at hcr
  subst hcr
  have hgt' : tick.val ≤ cost.val := by have : ¬ cost.val < tick.val := hgt; omega
  refine ⟨hsv, htv, ?_, ?_⟩
  · simp only; rw [← hov]; exact hgt'
  · have m5' := m5.1
    rw [hsat] at m5'
    simp only; rw [← hov]; exact m5'

theorem rate_credit_ok (r : RateGenerator) (cr : validate.source.Credit)
    (h : validate.source.rate_credit r = ok (.Ok cr)) : CreditFacts r cr := by
  obtain ⟨res, hres, hf⟩ := rate_credit_spec r
  rw [hres] at h
  simp only [ok.injEq] at h
  exact hf cr h

/-- The shape check: positive parameters, at most the total emitted, and the credit arithmetic. -/
theorem rate_shape_ok (r : RateGenerator) (bytes : U64) (cr : validate.source.Credit)
    (h : validate.source.rate_shape r bytes = ok (.Ok cr)) :
    0 < r.pacing_interval_ns.val ∧ 0 < r.packet_size_bytes.val ∧ 0 < r.total_bytes.val ∧
    0 < r.rate_numerator_bits_per_second.val ∧ 0 < r.rate_denominator.val ∧
    bytes.val ≤ r.total_bytes.val ∧
    cr.scale.val = r.rate_denominator.val * 1000000000 ∧
    cr.tick.val = r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ∧
    cr.tick.val ≤ r.packet_size_bytes.val * 8 * cr.scale.val ∧
    r.packet_size_bytes.val * 8 * cr.scale.val - 1 + cr.tick.val ≤ U128.max := by
  unfold validate.source.rate_shape at h
  by_cases h1 : r.pacing_interval_ns = 0#u64
  · simp [h1] at h
  by_cases h2 : r.packet_size_bytes = 0#u64
  · simp [h1, h2] at h
  by_cases h3 : r.total_bytes = 0#u64
  · simp [h1, h2, h3] at h
  by_cases h4 : r.rate_numerator_bits_per_second = 0#u64
  · simp [h1, h2, h3, h4] at h
  by_cases h5 : r.rate_denominator = 0#u64
  · simp [h1, h2, h3, h4, h5] at h
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h
  cases hg : validate.source.gcd r.rate_numerator_bits_per_second r.rate_denominator with
  | vis => simp [hg] at h
  | div => simp [hg] at h
  | ret gv =>
  replace hg : validate.source.gcd r.rate_numerator_bits_per_second r.rate_denominator =
    ok gv := hg
  simp only [hg, bind_ok] at h
  by_cases hc : gv = 1#u64
  case neg => simp [hc] at h
  by_cases hbt : bytes > r.total_bytes
  · simp [hc, hbt] at h
  have hbt' : bytes.val ≤ r.total_bytes.val := by
    have : ¬ r.total_bytes.val < bytes.val := hbt
    omega
  simp only [hc, hbt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨pos_of_ne _ h1, pos_of_ne _ h2, pos_of_ne _ h3, pos_of_ne _ h4, pos_of_ne _ h5, hbt',
    rate_credit_ok r cr h⟩

end SourceProof
