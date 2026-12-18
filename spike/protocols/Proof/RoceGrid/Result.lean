import Proof.RoceGrid.Packets
import Proof.RoceGrid.Ticks

namespace RoceGridProof

open Aeneas Aeneas.Std Result Protocols RustRoceGrid.validate RustRoceGrid.image
open LeanGuard.Days.Roce

def restartBudget (r : RoceGenerator) (ticks packets : Nat) : Nat :=
  if r.window_bytes.val = 0 ∨ ticks = 0 then 0
  else min maxU64 (ticks + packets + (if r.window_parked then 1 else 0))

private theorem sat_add (x y : U64) :
    (core.num.U64.saturating_add x y).val = min maxU64 (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem restart_ticks_refines (r : RoceGenerator) (ticks : U64) :
    ∃ n, roce_restart_ticks r ticks = ok n ∧ n.val =
      restartBudget r ticks.val
        ((r.pacer.total_bytes.val - r.snd_una.val) ⌈/⌉ max r.pacer.mtu_bytes.val 1) := by
  let left := core.num.U64.saturating_sub r.pacer.total_bytes r.snd_una
  let size := core.cmp.impls.OrdU64.max r.pacer.mtu_bytes 1#u64
  have vs : size.val = max r.pacer.mtu_bytes.val 1 := by
    simp [size, core.cmp.impls.OrdU64.max_val]
  obtain ⟨q, hq, vq⟩ := success (core.num.U64.div_ceil.spec left size (by omega))
  have vl : left.val = r.pacer.total_bytes.val - r.snd_una.val := saturating_sub _ _
  rw [vl, vs] at vq
  unfold left size at hq
  have flag : (core.convert.num.FromU64Bool.from r.window_parked).val =
      if r.window_parked then 1 else 0 := by cases r.window_parked <;> rfl
  simp only [roce_restart_ticks, restartBudget, UScalar.eq_equiv, show (0#u64).val = 0 by rfl,
    lift, bind_ok, hq]
  by_cases hw : r.window_bytes.val = 0
  · simp [hw]
  by_cases ht : ticks.val = 0
  · simp [hw, ht]
  simp [hw, ht, sat_add, flag, vq]
  omega

/-- Each unacknowledged packet boundary has exactly one index and every
    index before the count starts a packet. -/
def countsRemaining (r : RoceGenerator) (n : Nat) : Prop :=
  (∀ i, i < n ↔ r.snd_una.val + i * r.pacer.mtu_bytes.val < r.pacer.total_bytes.val) ∧
  ∀ psn, remaining r psn ↔
    ∃! i, i < n ∧ psn = r.snd_una.val + i * r.pacer.mtu_bytes.val

/-- The reservation adds exactly the count of remaining boundaries plus
    an already parked window tick, subject to its guards and u64 saturation.
    This characterizes the static formula, independently of future traffic. -/
theorem restart_ticks_counts (r : RoceGenerator) (ticks : U64)
    (h : r.snd_una.val < r.pacer.total_bytes.val →
      0 < r.pacer.mtu_bytes.val ∧ boundary (senderConfig r) r.snd_una.val = true) :
    ∃ n packets, roce_restart_ticks r ticks = ok n ∧ countsRemaining r packets ∧
      n.val = restartBudget r ticks.val packets := by
  obtain ⟨n, hn, vn⟩ := restart_ticks_refines r ticks
  refine ⟨n, _, hn, ?_, vn⟩
  by_cases active : r.snd_una.val < r.pacer.total_bytes.val
  · obtain ⟨hm, hb⟩ := h active
    simp [boundary, senderConfig, Nat.ne_of_lt active] at hb
    replace hb := of_decide_eq_true hb
    rw [max_eq_left hm]
    have idx (i : Nat) : i <
        (r.pacer.total_bytes.val - r.snd_una.val) ⌈/⌉ r.pacer.mtu_bytes.val ↔
        r.snd_una.val + i * r.pacer.mtu_bytes.val < r.pacer.total_bytes.val := by
      rw [← Nat.not_le, ceilDiv_le_iff_le_mul hm, Nat.mul_comm]
      omega
    refine ⟨idx, ?_⟩
    intro psn
    constructor
    · rintro ⟨ha, hp, bp⟩
      simp [boundary, senderConfig, Nat.ne_of_lt hp] at bp
      replace bp := of_decide_eq_true bp
      have hd := Nat.sub_mod_eq_zero_of_mod_eq (bp.trans hb.symm)
      let i := (psn - r.snd_una.val) / r.pacer.mtu_bytes.val
      have hi : psn = r.snd_una.val + i * r.pacer.mtu_bytes.val := by
        have := Nat.mod_add_div' (psn - r.snd_una.val) r.pacer.mtu_bytes.val
        unfold i
        omega
      refine ⟨i, ⟨(idx i).mpr (hi ▸ hp), hi⟩, ?_⟩
      rintro j ⟨_, hj⟩
      exact Nat.mul_right_cancel hm (Nat.add_left_cancel (hj.symm.trans hi))
    · rintro ⟨i, ⟨hi, rfl⟩, _⟩
      refine ⟨Nat.le_add_right _ _, (idx i).mp hi, ?_⟩
      simp [boundary, senderConfig, hb]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt active)]
    simp only [countsRemaining, remaining, zero_ceilDiv]
    constructor
    · intro i
      omega
    · intro psn
      simp [ExistsUnique]
      omega

end RoceGridProof
