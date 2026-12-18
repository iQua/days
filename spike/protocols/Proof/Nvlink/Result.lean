import Proof.Nvlink.Port

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols
open RustNvlink.topos.rail LeanGuard.Days.Collective
open private Rail.nvlinkRateBps Rail.nvlinkDelayNs nvlinkMessageDelay nvlinkLoadMessageDelay
  from LeanGuard.Days.CollectiveWitness

theorem message_refines (s : ServerLocality) (bytes concurrency mtu : U64)
    (hr : s.profile.nvlink_rate_bps.val ≠ 0) :
    ∃ out, s.nvlink_message_delay_ns bytes concurrency mtu = ok out ∧
      out.map UScalar.val = nvlinkMessageDelay (rail s) bytes.val concurrency.val mtu.val := by
  simp only [ServerLocality.nvlink_message_delay_ns, lift, bind_ok, UScalar.eq_equiv,
    show (0#u64).val = 0 from rfl, nvlinkMessageDelay, Bool.or_eq_true, beq_iff_eq]
  by_cases hb : bytes.val = 0
  · simp [hb]
  by_cases hc : concurrency.val = 0
  · simp [hc]
  by_cases hm : mtu.val = 0
  · simp [hm]
  have hmul : (core.convert.num.FromU128U64.from bytes).val *
      (core.convert.num.FromU128U64.from concurrency).val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
    apply mul_fits <;> rw [U64.max_eq] <;> exact U64.le_max _
  obtain ⟨port, ep, vp⟩ := success (U128.mul_spec hmul)
  obtain ⟨out, eo, vo⟩ := port_and_switch_refines s port (core.cmp.impls.OrdU64.min bytes mtu) hr
  refine ⟨out, ?_, ?_⟩
  · simp only [hb, hc, hm, ite_false, ep, bind_ok, eo]
  · simp only [hb, hc, hm, or_self, ite_false]
    rw [vo, vp, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
      core.cmp.impls.OrdU64.min_val]
    rfl

theorem load_refines (s : ServerLocality) (bytes : U64) (row col : U128) (mtu : U64)
    (hr : s.profile.nvlink_rate_bps.val ≠ 0) :
    ∃ out, s.nvlink_load_message_delay_ns bytes row col mtu = ok out ∧
      out.map UScalar.val = nvlinkLoadMessageDelay (rail s) bytes.val row.val col.val mtu.val := by
  simp only [ServerLocality.nvlink_load_message_delay_ns, lift, bind_ok, UScalar.eq_equiv,
    show (0#u64).val = 0 from rfl, nvlinkLoadMessageDelay, Bool.or_eq_true, beq_iff_eq,
    UScalar.lt_equiv, core.convert.num.FromU128U64.from_val_eq, decide_eq_true_eq]
  by_cases hb : bytes.val = 0
  · simp [hb]
  by_cases hm : mtu.val = 0
  · simp [hm]
  by_cases hrb : row.val < bytes.val
  · simp [hrb]
  by_cases hcb : col.val < bytes.val
  · simp [hcb]
  obtain ⟨out, eo, vo⟩ := port_and_switch_refines s (core.cmp.impls.OrdU128.max row col)
    (core.cmp.impls.OrdU64.min bytes mtu) hr
  refine ⟨out, ?_, ?_⟩
  · simp only [hb, hm, hrb, hcb, ite_false, eo]
  · simp only [hb, hm, hrb, hcb, or_self, ite_false]
    rw [vo, core.cmp.impls.OrdU128.max_val, core.cmp.impls.OrdU64.min_val]
    rfl

/-- The folded-ring work term in CollectiveWitness.parseGroups. Its caller
    separately validates the step count and adds the start time for ungated roots. -/
theorem single_server_refines (s : ServerLocality) (steps bytes channels mtu : U64)
    (hr : s.profile.nvlink_rate_bps.val ≠ 0) :
    ∃ out, s.single_server_collective_delay_ns steps bytes channels mtu = ok out ∧
      out.map UScalar.val = (nvlinkMessageDelay (rail s) bytes.val channels.val mtu.val).bind
        (fun delay => limit (steps.val * delay)) := by
  obtain ⟨o, eo, vo⟩ := message_refines s bytes channels mtu hr
  simp only [ServerLocality.single_server_collective_delay_ns, eo, bind_ok,
    RustNvlink.core.option.Option.Insts.CoreOpsTry_traitTry.branch, ← vo]
  cases o with
  | none => exact ⟨none, by simp [residual_none], rfl⟩
  | some d =>
    refine ⟨steps.checked_mul d, by simp, ?_⟩
    have h := U64.checked_mul_bv_spec steps d
    cases e : steps.checked_mul d with
    | none =>
      rw [e] at h
      have hgt : maxU64 < steps.val * d.val := by rw [U64.max_eq] at h; exact h
      simp [limit, Nat.not_le.mpr hgt]
    | some x =>
      rw [e] at h
      have hle : steps.val * d.val ≤ maxU64 := by rw [U64.max_eq] at h; exact h.1
      simp [limit, hle, h.2.1]

end NvlinkProof
