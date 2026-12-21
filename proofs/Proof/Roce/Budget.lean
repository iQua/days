import Proof.Roce.Ticks
import Proof.Roce.Packets

/-! Validation budgets on all machine words, including an unrepresentable
inclusive grid and the saturation of the restart allowance. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.validate RustTime.image
open LeanGuard.Days.Roce
open PfcControl.Grid (limit)

theorem sat_add (x y : U64) :
    (core.num.U64.saturating_add x y).val = min maxU64 (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, maxU64]
  have m : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max_eq]
  rw [m, Nat.mod_eq_of_lt (by omega)]

/-- The window allowance counts the unacknowledged prefix still available
for replay and the as-yet-unsent suffix, including a short final packet. -/
theorem restart_ticks_refines (r : RoceGenerator) (ticks : U64) :
    ∃ n, roce_restart_ticks r ticks = ok n ∧
      n.val = RoceSpec.extra r.window_bytes.val r.pacer.total_bytes.val r.snd_una.val
        r.pacer.mtu_bytes.val ticks.val r.window_parked := by
  simp only [roce_restart_ticks, RoceSpec.extra, UScalar.eq_equiv, show (0#u64).val = 0 by rfl]
  by_cases off : r.window_bytes.val = 0
  · simp [off]
  by_cases zero : ticks.val = 0
  · simp [off, zero]
  let mtu := core.cmp.impls.OrdU64.max r.pacer.mtu_bytes 1#u64
  have width : mtu.val = max r.pacer.mtu_bytes.val 1 := by
    simp [mtu, core.cmp.impls.OrdU64.max_val]
  obtain ⟨q, run, value⟩ := success (core.num.U64.div_ceil.spec
    (core.num.U64.saturating_sub r.pacer.total_bytes r.snd_una) mtu (by omega))
  dsimp only [mtu] at run
  simp only [off, zero, or_self, ite_false, lift, bind_ok, run]
  refine ⟨_, rfl, ?_⟩
  have flag : (core.convert.num.FromU64Bool.from r.window_parked).val = r.window_parked.toNat := by
    cases r.window_parked <;> rfl
  rw [sat_add, sat_add, value, saturating_sub, width, flag, Nat.ceilDiv_eq_add_pred_div]
  unfold RoceSpec.packets
  omega

/-- Every finite timestamp grid has at most 2^64 slots. -/
theorem slots_fit (start stop period : U64) :
    tickCount start.val stop.val period.val ≤ maxU64 + 1 := by
  unfold tickCount
  have := Nat.div_le_self (stop.val - start.val) period.val
  have := U64.le_max stop
  unfold maxU64
  split <;> omega

private theorem sum (start stop interval ticks replies : U64) :
    ∃ n, (do
        let slots ← ticks_from start stop interval
        let a ← lift (core.convert.num.FromU128U64.from ticks)
        let b ← lift (core.convert.num.FromU128U64.from replies)
        let ab ← a + b
        let total ← ab + slots
        let hi ← lift (core.convert.num.FromU128U64.from core.num.U64.MAX)
        if total > hi then ok none
        else
          let count ← lift (UScalar.cast .U64 total)
          ok (some count)) = ok n ∧
      n.map UScalar.val = limit (ticks.val + replies.val +
        RoceSpec.slots start.val stop.val interval.val) := by
  obtain ⟨slots, hs, vs⟩ := ticks_from_refines start stop interval
  have st := slots_fit start stop interval
  have ht := U64.le_max ticks
  have hr := U64.le_max replies
  unfold maxU64 at st
  obtain ⟨ab, ha, va⟩ := success (U128.add_spec
    (x := core.convert.num.FromU128U64.from ticks)
    (y := core.convert.num.FromU128U64.from replies) (by
      simp only [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
      omega))
  simp only [core.convert.num.FromU128U64.from_val_eq] at va
  obtain ⟨total, hb, vb⟩ := success (U128.add_spec (x := ab) (y := slots) (by
    rw [U128.max_eq, va, vs]
    omega))
  simp only [hs, ha, hb, lift, bind_ok, gt_iff_lt, UScalar.lt_equiv,
    core.convert.num.FromU128U64.from_val_eq, ← count_slots, ← va, ← vs, ← vb,
    show core.num.U64.MAX.val = PfcControl.maxWord by rfl, limit]
  split
  · rename_i h
    simp [Nat.not_le_of_lt h]
  · rename_i h
    simp [Nat.le_of_not_lt h, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    unfold PfcControl.maxWord at h
    omega

/-- Replacements count even when an old timer is removed in the same
transition. The return is absent exactly when the total exceeds u64. -/
theorem timer_installations_refines (stop : U64) (first : Option U64) (rto : U64)
    (due : Option U64) (ticks replies : U64) :
    ∃ n, roce_timer_installations stop first rto due ticks replies = ok n ∧
      n.map UScalar.val = limit (RoceSpec.installations (first.map UScalar.val)
        (due.map UScalar.val) stop.val rto.val ticks.val replies.val) := by
  simp only [roce_timer_installations, RoceSpec.installations, UScalar.eq_equiv,
    show (0#u64).val = 0 by rfl]
  by_cases off : rto.val = 0
  · cases first <;> simp [off, limit, PfcControl.maxWord]
  cases first with
  | none =>
    cases due <;> simp [off, core.option.Option.is_none, limit, PfcControl.maxWord]
  | some start =>
    cases due with
    | none =>
      by_cases zero : ticks.val = 0
      · simp [off, zero, core.option.Option.is_none, limit, PfcControl.maxWord]
      simpa [off, zero, core.option.Option.is_none] using sum start stop rto ticks replies
    | some deadline =>
      simpa [off, core.option.Option.is_none, core.cmp.impls.OrdU64.min_val, sat_add, lift]
        using sum (core.cmp.impls.OrdU64.min deadline
          (core.num.U64.saturating_add start rto)) stop rto ticks replies

end RoceProof
