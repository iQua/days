import Proof.Rail.Funs
import Proof.Nvlink.Spec
import Proof.Words

/-! Locality and the two NVLink delays: the shipped `ServerLocality` computes the
specification's server, pair and delay for every profile with a positive NVLink rate and
server size, including every refusal. -/

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols RustRail NvlinkSpec

/-- The specification's view of a rail profile. -/
def railOf (p : topos.rail.RailProfile) : Rail :=
  ⟨p.gpus.val, p.gpus_per_server.val, p.nvlink_rate_bps.val, p.nvlink_delay_ns.val,
    p.nvlink_delay_model matches .Load⟩

/-- The profile divides by its server size and its NVLink rate. Rail admission guarantees both
(`positive_of_admission`). -/
structure Positive (p : topos.rail.RailProfile) : Prop where
  rate : 0 < p.nvlink_rate_bps.val
  server : 0 < p.gpus_per_server.val

theorem usize_le_u64 (x : Usize) : x.val ≤ 2 ^ 64 - 1 := by
  have := x.hBounds
  have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp only [UScalarTy.Usize_numBits_eq] at *
  omega

/-- An optional `u64` as a natural number. -/
def vals : Option U64 → Option Nat := Option.map (·.val)

@[simp] theorem vals_none : vals none = none := rfl
@[simp] theorem vals_some (x : U64) : vals (some x) = some x.val := rfl

theorem server_of_refines (p : topos.rail.RailProfile) (hp : Positive p) (h : U64) :
    ∃ o, topos.rail.ServerLocality.server_of ⟨p⟩ h = ok o ∧ vals o = (railOf p).server h.val := by
  have hs : (core.convert.num.FromU64U32.from p.gpus_per_server).val ≠ 0 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; have := hp.server; omega
  obtain ⟨q, hq, qv⟩ := UScalar.div_spec h hs
  rw [core.convert.num.FromU64U32.from_val_eq] at qv
  unfold topos.rail.ServerLocality.server_of
  simp only [lift, bind_ok, Rail.server, railOf]
  by_cases lt : h.val < p.gpus.val
  · have lt' : h < core.convert.num.FromU64U32.from p.gpus := by
      show h.val < _; rw [core.convert.num.FromU64U32.from_val_eq]; exact lt
    refine ⟨some q, by simp [lt', hq], by simp [lt, qv]⟩
  · have ge : ¬ h < core.convert.num.FromU64U32.from p.gpus := by
      show ¬ h.val < _; rw [core.convert.num.FromU64U32.from_val_eq]; exact lt
    exact ⟨none, by simp [ge], by simp [lt]⟩

theorem same_server_refines (p : topos.rail.RailProfile) (hp : Positive p) (a b : U64) :
    topos.rail.ServerLocality.same_server ⟨p⟩ a b = ok ((railOf p).together a.val b.val) := by
  obtain ⟨oa, ha, va⟩ := server_of_refines p hp a
  obtain ⟨ob, hb, vb⟩ := server_of_refines p hp b
  unfold topos.rail.ServerLocality.same_server
  by_cases e : a = b
  · subst e; simp [Rail.together]
  · have ne : a.val ≠ b.val := fun h => e (UScalar.eq_of_val_eq h)
    simp only [e, ↓reduceIte, ha, hb, bind_ok, Rail.together, ← va, ← vb]
    have ne' : (a.val != b.val) = true := by simpa using ne
    cases oa with
    | none => simp
    | some x =>
      cases ob with
      | none => simp
      | some y =>
        by_cases xy : x = y
        · subst xy; simp [ne']
        · have : x.val ≠ y.val := fun h => xy (UScalar.eq_of_val_eq h)
          simp [xy, this]

/-! ## Saturated arithmetic agrees with exact arithmetic below `2^64` -/

/-- Two naturals that agree as `u64` results: equal below `2^64`, both at least `2^64`
otherwise. -/
def Agree (x y : Nat) : Prop := min x word = min y word

theorem u128_max : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]

theorem u128_MAX : (core.num.U128.MAX).val = 2 ^ 128 - 1 := by
  simp [core.num.U128.MAX, U128.rMax]

theorem u64_MAX : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem sat_add_val (x y : U128) :
    (core.num.U128.saturating_add x y).val = min (2 ^ 128 - 1) (x.val + y.val) := by
  simp only [core.num.U128.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U128_numBits_eq]
  have m : UScalar.max .U128 = 2 ^ 128 - 1 := by simp [u128_max]
  rw [m, Nat.mod_eq_of_lt (by omega)]

theorem agree_add {x y X Y : Nat} (hx : Agree x X) (hy : Agree y Y) :
    Agree (min (2 ^ 128 - 1) (x + y)) (X + Y) := by
  simp only [Agree, word] at *
  omega

private theorem nanos : (topos.rail.NANOS_PER_SECOND).val = 10 ^ 9 := by
  unfold topos.rail.NANOS_PER_SECOND; rfl

theorem ceil_eq (a b : Nat) : a ⌈/⌉ b = ceilDiv a b := by
  rw [Nat.ceilDiv_eq_add_pred_div, ceilDiv]

/-- Serialization: exact unless the bit times leave `u128`, when both sides are beyond `u64`. -/
theorem serialize_refines (p : topos.rail.RailProfile) (hp : Positive p) (b : U128) :
    ∃ s, topos.rail.ServerLocality.serialize_ns ⟨p⟩ b = ok s ∧
      Agree s.val ((railOf p).serialize b.val) := by
  have hr := hp.rate
  have rlt := p.nvlink_rate_bps.hBounds
  obtain ⟨k, hk, kv⟩ := success (U128.mul_spec (x := 8#u128) (y := topos.rail.NANOS_PER_SECOND)
    (by rw [nanos]; scalar_tac))
  rw [nanos] at kv
  unfold topos.rail.ServerLocality.serialize_ns
  simp only [hk, bind_ok, lift]
  have spec := U128.checked_mul_bv_spec b k
  split at spec <;> rename_i o ho <;> rw [ho]
  · obtain ⟨_, zv, -⟩ := spec
    have rv : (core.convert.num.FromU128U64.from p.nvlink_rate_bps).val = p.nvlink_rate_bps.val :=
      core.convert.num.FromU128U64.from_val_eq _
    obtain ⟨c, hc, cv⟩ := success (core.num.U128.div_ceil.spec o
      (core.convert.num.FromU128U64.from p.nvlink_rate_bps) (by rw [rv]; omega))
    refine ⟨c, by simp [hc], ?_⟩
    rw [cv, rv, zv, kv, ceil_eq]
    simp [Agree, Rail.serialize, railOf, scale, Nat.mul_comm]
  · refine ⟨core.num.U128.MAX, by simp, ?_⟩
    simp only [Agree, word, Rail.serialize, railOf]
    have big : 2 ^ 128 ≤ scale * b.val := by
      rw [kv, u128_max] at spec; simp [scale] at spec ⊢; omega
    have rr : p.nvlink_rate_bps.val < 2 ^ 64 := by simpa using rlt
    have q : 2 ^ 64 ≤ (scale * b.val) / p.nvlink_rate_bps.val := by
      rw [Nat.le_div_iff_mul_le hr]
      calc 2 ^ 64 * p.nvlink_rate_bps.val ≤ 2 ^ 64 * 2 ^ 64 := by
            exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ scale * b.val := by omega
    have c : (scale * b.val) / p.nvlink_rate_bps.val ≤ ceilDiv (scale * b.val) p.nvlink_rate_bps.val := by
      unfold ceilDiv; exact Nat.div_le_div_right (by omega)
    rw [u128_MAX]; omega

/-! ## The delays -/

/-- Two propagation delays plus both serializations, refused beyond `u64`. -/
theorem port_and_switch_refines (p : topos.rail.RailProfile) (hp : Positive p) (w : U128)
    (m : U64) :
    ∃ o, topos.rail.ServerLocality.port_and_switch_delay_ns ⟨p⟩ w m = ok o ∧
      vals o = fits ((railOf p).delay w.val m.val) := by
  have dv : (core.convert.num.FromU128U64.from p.nvlink_delay_ns).val = p.nvlink_delay_ns.val :=
    core.convert.num.FromU128U64.from_val_eq _
  have dlt := p.nvlink_delay_ns.hBounds
  obtain ⟨two, h2, v2⟩ := success (U128.mul_spec (x := 2#u128)
    (y := core.convert.num.FromU128U64.from p.nvlink_delay_ns) (by
      rw [dv]; simp [u128_max] at dlt ⊢; omega))
  obtain ⟨s1, hs1, a1⟩ := serialize_refines p hp w
  obtain ⟨s2, hs2, a2⟩ := serialize_refines p hp (core.convert.num.FromU128U64.from m)
  rw [core.convert.num.FromU128U64.from_val_eq] at a2
  have t1 := sat_add_val two s1
  have t2 := sat_add_val (core.num.U128.saturating_add two s1) s2
  have total : Agree (core.num.U128.saturating_add (core.num.U128.saturating_add two s1) s2).val
      ((railOf p).delay w.val m.val) := by
    rw [t2, t1]
    have e : Agree two.val (2 * (railOf p).prop) := by simp [Agree, v2, dv, railOf]
    exact agree_add (agree_add e a1) a2
  have mx : (core.convert.num.FromU128U64.from core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    rw [core.convert.num.FromU128U64.from_val_eq, u64_MAX]
  unfold topos.rail.ServerLocality.port_and_switch_delay_ns
  simp only [lift, bind_ok, h2, hs1, hs2]
  generalize (core.num.U128.saturating_add (core.num.U128.saturating_add two s1) s2) = t at total
  simp only [Agree, word] at total
  by_cases big : t > core.convert.num.FromU128U64.from core.num.U64.MAX
  · refine ⟨none, by simp [big], ?_⟩
    have : t.val ≥ 2 ^ 64 := by
      have : (core.convert.num.FromU128U64.from core.num.U64.MAX).val < t.val := big
      omega
    have nf : ¬ (railOf p).delay w.val m.val < word := by unfold word; omega
    simp [fits, nf]
  · have : t.val < 2 ^ 64 := by
      have : ¬ (core.convert.num.FromU128U64.from core.num.U64.MAX).val < t.val := big
      omega
    refine ⟨some (UScalar.cast .U64 t), by simp [big], ?_⟩
    have cv : (UScalar.cast .U64 t).val = t.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt this
    have e : (railOf p).delay w.val m.val = t.val := by omega
    have f : t.val < word := by unfold word; omega
    simp [fits, f, cv, e]

theorem min_u64 (a b : U64) : (core.cmp.impls.OrdU64.min a b).val = min a.val b.val :=
  core.cmp.impls.OrdU64.min_val a b

theorem max_u128 (a b : U128) : (core.cmp.impls.OrdU128.max a b).val = max a.val b.val :=
  core.cmp.impls.OrdU128.max_val a b

/-- The port model, for every input: `None` for a zero size, concurrency or MTU, or beyond
`u64`, else the specification's delay. -/
theorem message_delay_refines (p : topos.rail.RailProfile) (hp : Positive p) (b k mtu : U64) :
    ∃ o, topos.rail.ServerLocality.nvlink_message_delay_ns ⟨p⟩ b k mtu = ok o ∧
      vals o = (railOf p).portDelay b.val k.val mtu.val := by
  unfold topos.rail.ServerLocality.nvlink_message_delay_ns
  by_cases b0 : b = 0#u64
  · subst b0; exact ⟨none, by simp, by simp [Rail.portDelay]⟩
  by_cases k0 : k = 0#u64
  · subst k0; exact ⟨none, by simp [b0], by simp [Rail.portDelay]⟩
  by_cases m0 : mtu = 0#u64
  · subst m0; exact ⟨none, by simp [b0, k0], by simp [Rail.portDelay]⟩
  have bv := core.convert.num.FromU128U64.from_val_eq b
  have kv := core.convert.num.FromU128U64.from_val_eq k
  obtain ⟨w, hw, wv⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from b)
    (y := core.convert.num.FromU128U64.from k) (by
      rw [bv, kv, u128_max]
      have := b.hBounds; have := k.hBounds
      simp only [UScalarTy.U64_numBits_eq] at *
      calc b.val * k.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2 ^ 128 - 1 := by decide))
  obtain ⟨o, ho, ov⟩ := port_and_switch_refines p hp w (core.cmp.impls.OrdU64.min b mtu)
  refine ⟨o, by simp [b0, k0, m0, lift, hw, ho], ?_⟩
  have nb : b.val ≠ 0 := fun h => b0 (UScalar.eq_of_val_eq (by simpa using h))
  have nk : k.val ≠ 0 := fun h => k0 (UScalar.eq_of_val_eq (by simpa using h))
  have nm : mtu.val ≠ 0 := fun h => m0 (UScalar.eq_of_val_eq (by simpa using h))
  rw [ov, wv, bv, kv, min_u64]
  simp [Rail.portDelay, nb, nk, nm, Nat.mul_comm]

/-- The load model, for every input: `None` for a zero size or MTU, a load below the message,
or beyond `u64`, else the specification's delay. -/
theorem load_delay_refines (p : topos.rail.RailProfile) (hp : Positive p) (b : U64)
    (row col : U128) (mtu : U64) :
    ∃ o, topos.rail.ServerLocality.nvlink_load_message_delay_ns ⟨p⟩ b row col mtu = ok o ∧
      vals o = (railOf p).loadDelay b.val row.val col.val mtu.val := by
  unfold topos.rail.ServerLocality.nvlink_load_message_delay_ns
  have bv := core.convert.num.FromU128U64.from_val_eq b
  by_cases b0 : b = 0#u64
  · subst b0; exact ⟨none, by simp [lift], by simp [Rail.loadDelay]⟩
  by_cases m0 : mtu = 0#u64
  · subst m0; exact ⟨none, by simp [lift, b0], by simp [Rail.loadDelay]⟩
  have nb : b.val ≠ 0 := fun h => b0 (UScalar.eq_of_val_eq (by simpa using h))
  have nm : mtu.val ≠ 0 := fun h => m0 (UScalar.eq_of_val_eq (by simpa using h))
  by_cases r0 : row < core.convert.num.FromU128U64.from b
  · have : row.val < b.val := by have : row.val < _ := r0; rwa [bv] at this
    exact ⟨none, by simp [lift, b0, m0, bv, Nat.not_le.mpr this], by simp [Rail.loadDelay, this]⟩
  by_cases c0 : col < core.convert.num.FromU128U64.from b
  · have : col.val < b.val := by have : col.val < _ := c0; rwa [bv] at this
    have rb : b.val ≤ row.val := by have : ¬ row.val < _ := r0; rw [bv] at this; omega
    exact ⟨none, by simp [lift, b0, m0, bv, rb, Nat.not_le.mpr this],
      by simp [Rail.loadDelay, this]⟩
  have rb : ¬ row.val < b.val := by have : ¬ row.val < _ := r0; rwa [bv] at this
  have cb : ¬ col.val < b.val := by have : ¬ col.val < _ := c0; rwa [bv] at this
  obtain ⟨o, ho, ov⟩ := port_and_switch_refines p hp (core.cmp.impls.OrdU128.max row col)
    (core.cmp.impls.OrdU64.min b mtu)
  refine ⟨o, by simp [lift, b0, m0, bv, rb, cb, ho], ?_⟩
  rw [ov, max_u128, min_u64]
  simp [Rail.loadDelay, nb, nm, rb, cb]

end NvlinkProof
