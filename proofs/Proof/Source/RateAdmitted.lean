import Proof.Source.RateAdmit
import Proof.Source.RateToken

/-! An admitted rate source: the sender its generator records is consistent in the
specification's sense, and a pending one carries the token and denominator premises of
`SourceProof.rate_refines`. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

variable {T0 T1 : Type} (pinst : core.ops.function.Fn T0 PayloadId (Option PacketDescriptor))
  (tinst : core.ops.function.Fn T1 (PayloadId × U64) Usize) (pk : T0) (tk : T1)

theorem rate_admitted (g : FlowGeneratorState) (r : RateGenerator) (stop : U64) (act : Bool)
    (n : U64) (h : validate.source.rate pinst tinst g r stop pk tk = ok (.Ok act))
    (hrem : validate.source.rate_remaining g r = ok (.Ok n)) :
    0 < r.rate_denominator.val ∧
    (rspec r).Consistent stop.val (sender g r) (next g.next_emission) ∧
    (rspec r).RemainingPackets g.bytes_emitted.val n.val ∧
    (act = true ↔ (g.next_emission.status = .Scheduled ∨ g.next_emission.status = .Blocked)) ∧
    (act = true → ∃ p, pinst.call pk g.next_emission.payload = ok (some p) ∧
      p.size_bytes.val = (rspec r).head g.bytes_emitted.val ∧ p.flow = g.flow ∧
      p.kind = .Data ∧ p.ecn_marked = false) := by
  unfold validate.source.rate at h
  cases hs : validate.source.rate_shape r g.bytes_emitted with
  | vis => simp [hs] at h
  | div => simp [hs] at h
  | ret o =>
  replace hs : validate.source.rate_shape r g.bytes_emitted = ok o := hs
  cases o with
  | Err e => simp [hs, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok cr =>
  obtain ⟨hI, hS, hT, hN, hD, hbt, hsc, htk, hle, hroom⟩ := rate_shape_ok r g.bytes_emitted cr hs
  obtain ⟨hsent, -, hR⟩ := rate_remaining_ok g r n hS hrem
  obtain ⟨rem, hsub, hremv, -⟩ := Protocols.success
    (U64.sub_spec (x := r.total_bytes) (y := g.bytes_emitted) hbt)
  simp only [hs, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hsub] at h
  cases hst : validate.source.rate_status g.next_emission.status rem with
  | vis => simp [hst] at h
  | div => simp [hst] at h
  | ret o =>
  replace hst : validate.source.rate_status g.next_emission.status rem = ok o := hst
  cases o with
  | Err e => simp [hst, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok a =>
  obtain ⟨ha, hpend, hfin⟩ := rate_status_ok g.next_emission.status rem a hst
  simp only [hst, hrem, bind_ok] at h
  have hq0 : (0 : ℚ) ≤ (r.credit_quanta.val : ℚ) / quanta r := by
    simp only [quanta]; positivity
  have hhead : (rspec r).head g.bytes_emitted.val =
      min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) := rfl
  cases a with
  | true =>
    cases htok : validate.source.rate_token pinst tinst g r cr rem pk tk with
    | vis => simp [htok] at h
    | div => simp [htok] at h
    | ret o =>
    replace htok : validate.source.rate_token pinst tinst g r cr rem pk tk = ok o := htok
    cases o with
    | Err e => simp [htok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok u =>
    simp only [htok, bind_ok, ↓reduceIte] at h
    simp at h; subst h
    obtain ⟨p, hp, he, hf, hk, hsz, hfits, hiff, hpst, ⟨j, hj⟩, -⟩ :=
      rate_token_ok pinst tinst pk tk g r cr rem hI htok
    have hpos : rem.val ≠ 0 := hpend hpst
    refine ⟨hD, ⟨hsent, hq0, ?_⟩, hR, ha, fun _ => ⟨p, hp, by rw [hsz, hremv, hhead], hf, hk, he⟩⟩
    have hready : (rspec r).ready (sender g r) = true ↔
        min r.packet_size_bytes.val rem.val * 8 * cr.scale.val ≤
          r.credit_quanta.val + cr.tick.val := by
      have hfit := fits_iff r hD (min r.packet_size_bytes.val rem.val) r.credit_quanta.val
      rw [← hsc, ← htk] at hfit
      rw [← hfit]
      simp [SourceSpec.Rate.ready, sender, hhead, hremv]
    rcases hpst with h1 | h1 <;> simp only [next, h1, status]
    · exact ⟨by simp only [sender, rspec_total]; omega, ⟨j, hj⟩, by simp [hready, ← hiff, h1]⟩
    · refine ⟨by simp only [sender, rspec_total]; omega, ⟨j, hj⟩, ?_⟩
      simp only [reduceCtorEq, false_iff]
      rw [hready, ← hiff, h1]; simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, status_eq, bind_ok] at h
    have hact : act = false ∧ (g.next_emission.status = .Stopped →
        stop.val < g.next_emission.departure_time_ns.val) := by
      by_cases hs : g.next_emission.status = .Stopped
      · by_cases hle : g.next_emission.departure_time_ns ≤ stop
        · simp [hs, status, hle] at h
        · simp [hs, status, hle] at h
          refine ⟨h, fun _ => ?_⟩
          have : ¬ g.next_emission.departure_time_ns.val ≤ stop.val := hle
          omega
      · have hne : decide (status g.next_emission.status = status .Stopped) = false := by
          simp only [decide_eq_false_iff_not]; exact fun e => hs (status_inj e)
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        simp at h
        exact ⟨h, fun e => absurd e hs⟩
    obtain ⟨rfl, hstop⟩ := hact
    have hna : ¬ (g.next_emission.status = .Scheduled ∨ g.next_emission.status = .Blocked) := by
      simpa using ha
    refine ⟨hD, ⟨hsent, hq0, ?_⟩, hR, ha, by simp⟩
    cases hs2 : g.next_emission.status with
    | Scheduled => exact absurd (Or.inl hs2) hna
    | Blocked => exact absurd (Or.inr hs2) hna
    | Finished =>
      simp only [next, hs2, status, sender, rspec_total]
      have := hfin.mp hs2; omega
    | Stopped =>
      simp only [next, hs2, status]
      exact hstop hs2

/-- An admitted rate source has counts that agree. -/
theorem rate_counted {g : FlowGeneratorState} {r : RateGenerator} {stop : U64} {act : Bool}
    (h : validate.source.rate pinst tinst g r stop pk tk = ok (.Ok act)) : Counted g r := by
  unfold validate.source.rate at h
  cases hs : validate.source.rate_shape r g.bytes_emitted with
  | vis => simp [hs] at h
  | div => simp [hs] at h
  | ret o =>
  replace hs : validate.source.rate_shape r g.bytes_emitted = ok o := hs
  cases o with
  | Err e => simp [hs, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  | Ok cr =>
  obtain ⟨-, -, -, -, -, hbt, -⟩ := rate_shape_ok r g.bytes_emitted cr hs
  obtain ⟨rem, hsub, hremv, -⟩ := Protocols.success (U64.sub_spec (x := r.total_bytes) (y := g.bytes_emitted) hbt)
  simp only [hs, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hsub] at h
  cases hst : validate.source.rate_status g.next_emission.status rem with
  | vis => simp [hst] at h
  | div => simp [hst] at h
  | ret o =>
  replace hst : validate.source.rate_status g.next_emission.status rem = ok o := hst
  cases o with
  | Err e => simp [hst, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok a =>
  simp only [hst, bind_ok] at h
  cases left : validate.source.rate_remaining g r with
  | vis => simp [left] at h
  | div => simp [left] at h
  | ret o =>
  replace left : validate.source.rate_remaining g r = ok o := left
  cases o with
  | Err e => simp [left, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok n => exact ⟨⟨n, left⟩, (rate_status_ok _ _ _ hst).2.2.trans (by omega)⟩

end SourceProof
