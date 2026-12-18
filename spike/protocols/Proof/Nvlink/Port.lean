import Proof.Words
import Proof.Nvlink.Locality

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols
open RustNvlink.topos.rail LeanGuard.Days.Collective
open private ceilDiv from LeanGuard.Days.CollectiveWitness

def limit (n : Nat) : Option Nat := if n ≤ maxU64 then some n else none

/-- The residual of Option::branch has no value-carrying inhabitant.
    This is the only caller of the checked assume intrinsic. -/
theorem residual_none (T : Type) (o : Option Never) :
    RustNvlink.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      T o = ok (none : Option T) := by
  cases o with
  | none =>
    simp [RustNvlink.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      RustNvlink.core.intrinsics.assume, read_discriminant]
  | some v => cases v

private theorem narrow (x : U128) :
    ∃ r o, RustNvlink.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok r ∧
      RustNvlink.core.result.Result.ok r = ok o ∧ o.map UScalar.val = limit x.val := by
  unfold RustNvlink.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  simp only [gt_iff_lt, UScalar.lt_equiv, lift, bind_ok]
  split
  · rename_i h
    change maxU64 < x.val at h
    exact ⟨_, none, rfl, rfl, by simp [limit, Nat.not_le.mpr h]⟩
  · rename_i h
    change ¬ maxU64 < x.val at h
    refine ⟨_, some (UScalar.cast .U64 x), rfl, rfl, ?_⟩
    simp only [limit, ite_eq_left (Nat.le_of_not_gt h), Option.map_some, UScalar.cast_val_eq,
      UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (show x.val < 2 ^ 64 from by unfold maxU64 at h; omega)]

/-- A failed intermediate can be collapsed to None if it already forces
    the mathematical delay to exceed u64, since all later terms are nonnegative. -/
private def Represents (o : Option U128) (v : Nat) : Prop :=
  match o with
  | none => maxU64 < v
  | some x => x.val = v

private theorem add_represents (x y : U128) :
    Represents (x.checked_add y) (x.val + y.val) := by
  have h := U128.checked_add_bv_spec x y
  cases e : x.checked_add y with
  | none =>
    rw [e] at h
    exact Nat.lt_trans (show maxU64 < U128.max from by rw [U128.max_eq]; decide) h
  | some z =>
    rw [e] at h
    exact h.2.1

private theorem serialize (rate bytes : U128) (hr : rate.val ≠ 0) (hrmax : rate.val ≤ maxU64) :
    ∃ o, ServerLocality.port_and_switch_delay_ns.closure.Insts.CoreOpsFunctionFnTupleU128OptionU128.call
        rate bytes = ok o ∧
      Represents o (ceilDiv (bytes.val * 8000000000) rate.val) := by
  have hscale : (8#u128 * NANOS_PER_SECOND : Result U128) = ok 8000000000#u128 := by
    unfold NANOS_PER_SECOND
    rfl
  simp only [ServerLocality.port_and_switch_delay_ns.closure.Insts.CoreOpsFunctionFnTupleU128OptionU128.call,
    hscale, lift, bind_ok, core.option.Option.map]
  have h := U128.checked_mul_bv_spec bytes 8000000000#u128
  cases e : bytes.checked_mul 8000000000#u128 with
  | none =>
    rw [e] at h
    refine ⟨none, rfl, ?_⟩
    change U128.max < bytes.val * 8000000000 at h
    change maxU64 < (bytes.val * 8000000000 + rate.val - 1) / rate.val
    rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.not_le,
      ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero hr)]
    have hmax : rate.val * maxU64 ≤ U128.max := by
      rw [U128.max_eq]
      exact (Nat.mul_le_mul_right maxU64 hrmax).trans (by decide)
    exact Nat.not_le.mpr (hmax.trans_lt h)
  | some v =>
    rw [e] at h
    have hv : v.val = bytes.val * 8000000000 := h.2.1
    obtain ⟨q, eq, vq⟩ := success (core.num.U128.div_ceil.spec v rate hr)
    refine ⟨some q, ?_, ?_⟩
    · simp [ServerLocality.port_and_switch_delay_ns.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU128U128.call_once,
        eq]
    · change q.val = _
      rw [vq, hv, Nat.ceilDiv_eq_add_pred_div, ceilDiv]

theorem port_and_switch_refines (s : ServerLocality) (port : U128) (last : U64)
    (hr : s.profile.nvlink_rate_bps.val ≠ 0) :
    ∃ out, s.port_and_switch_delay_ns port last = ok out ∧
      out.map UScalar.val = limit (2 * s.profile.nvlink_delay_ns.val +
        ceilDiv (port.val * 8000000000) s.profile.nvlink_rate_bps.val +
        ceilDiv (last.val * 8000000000) s.profile.nvlink_rate_bps.val) := by
  let rate := core.convert.num.FromU128U64.from s.profile.nvlink_rate_bps
  let delay := core.convert.num.FromU128U64.from s.profile.nvlink_delay_ns
  let tailBytes := core.convert.num.FromU128U64.from last
  have vr : rate.val = s.profile.nvlink_rate_bps.val := core.convert.num.FromU128U64.from_val_eq _
  have vd : delay.val = s.profile.nvlink_delay_ns.val := core.convert.num.FromU128U64.from_val_eq _
  have vl : tailBytes.val = last.val := core.convert.num.FromU128U64.from_val_eq _
  have hrnz : rate.val ≠ 0 := vr ▸ hr
  have hrmax : rate.val ≤ maxU64 := by rw [vr]; exact U64.le_max _
  have hmul : (2#u128).val * delay.val ≤ U128.max := by
    have := U64.le_max s.profile.nvlink_delay_ns
    rw [vd, U128.max_eq, show (2#u128).val = 2 from rfl]
    omega
  obtain ⟨prop, ep, vp⟩ := success (U128.mul_spec hmul)
  rw [vd, show (2#u128).val = 2 from rfl] at vp
  obtain ⟨f, ef, vf⟩ := serialize rate port hrnz hrmax
  obtain ⟨t, et, vt⟩ := serialize rate tailBytes hrnz hrmax
  rw [vr] at vf
  rw [vr, vl] at vt
  dsimp [delay] at ep
  dsimp [rate] at ef
  dsimp [rate, tailBytes] at et
  simp only [ServerLocality.port_and_switch_delay_ns, lift, bind_ok, ep, ef, et,
    RustNvlink.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  cases f with
  | none =>
    simp only [Represents] at vf
    refine ⟨none, by simp only [bind_ok, residual_none], ?_⟩
    simp [limit]; omega
  | some first =>
    simp only [Represents] at vf
    simp only [bind_ok, ← vp, ← vf]
    have va := add_represents prop first
    cases ea : U128.checked_add prop first with
    | none =>
      rw [ea] at va
      simp only [Represents] at va
      refine ⟨none, by simp only [bind_ok, residual_none], ?_⟩
      simp [limit]; omega
    | some a =>
      rw [ea] at va
      simp only [Represents] at va
      simp only [bind_ok, ← va]
      cases t with
      | none =>
        simp only [Represents] at vt
        refine ⟨none, by simp only [bind_ok, residual_none], ?_⟩
        simp [limit]; omega
      | some tail =>
        simp only [Represents] at vt
        simp only [bind_ok, ← vt]
        have vb := add_represents a tail
        cases eb : a.checked_add tail with
        | none =>
          rw [eb] at vb
          simp only [Represents] at vb
          refine ⟨none, by simp only [bind_ok, residual_none], ?_⟩
          simp [limit, Nat.not_le.mpr vb]
        | some b =>
          rw [eb] at vb
          simp only [Represents] at vb
          obtain ⟨r, o, er, eo, vo⟩ := narrow b
          refine ⟨o, ?_, ?_⟩
          · simp only [bind_ok, er, eo]
          · rw [vo, vb]

end NvlinkProof
