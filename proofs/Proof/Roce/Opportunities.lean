import Proof.Roce.Ticks
import Proof.Roce.Packets

/-! A checkpoint cannot spend credit before its first admissible event.
The timer inventory and the saved window floor have different meanings. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.validate
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState pacerFor status restart_time_refines
  checked_word widen_product limit)

def checkedSlots (n : Nat) : core.result.Result U64 qp.SenderRefusal :=
  if maxU64 < n then .Err .Ticks else .Ok ⟨BitVec.ofNat 64 n⟩

theorem checked_slots_ok (n : Nat) (k : U64) :
    checkedSlots n = .Ok k ↔ k.val = n := by
  unfold checkedSlots
  split
  · rename_i h
    have hk : k.val ≤ maxU64 := U64.le_max k
    simp [show k.val ≠ n by omega]
  · rename_i h
    simp only [core.result.Result.Ok.injEq, UScalar.eq_equiv]
    change n % 2 ^ 64 = k.val ↔ k.val = n
    rw [Nat.mod_eq_of_lt (by unfold maxU64 at h; omega), eq_comm]

private theorem narrow (slots : U128) :
    (do
      let r ← RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from slots
      match r with
      | .Ok k => ok (core.result.Result.Ok k)
      | .Err _ => ok (core.result.Result.Err qp.SenderRefusal.Ticks)) =
      ok (checkedSlots slots.val) := by
  unfold RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  simp only [gt_iff_lt, UScalar.lt_equiv, checkedSlots,
    show (18446744073709551615#u128).val = maxU64 by rfl]
  split <;> simp only [lift, bind_ok]
  rfl

theorem not_blocked (k : GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus
      k .Blocked = ok (decide (status k ≠ .blocked)) := by
  cases k <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, status] <;> decide

def opportunityCount (g : FlowGeneratorState) (r : RoceGenerator) (gated : Bool)
    (stop : U64) (first : Option U64) : Nat :=
  RoceSpec.opportunities (senderConfig r) (senderState g r) g.next_emission.departure_time_ns.val
    stop.val (first.map UScalar.val) gated r.window_parked

/-- All armed, parked, gated and stopped cases, including restart overflow
and the unrepresentable count for a full-width unit grid. -/
theorem opportunities_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (gated : Bool) (stop : U64) (first : Option U64)
    (interval : 0 < r.pacer.pacing_interval_ns.val) :
    qp.opportunities g r gated stop first =
      ok (checkedSlots (opportunityCount g r gated stop first)) := by
  obtain ⟨n, hn, vn⟩ := roce_grid_ticks_refines stop g r
  cases armed : r.pacer_armed <;> simp only [qp.opportunities, armed, hn, bind_ok, not_blocked,
    opportunityCount, RoceSpec.opportunities, senderState, pacerFor, senderConfig]
  · have off : (if status g.next_emission.status = .stopped then Pacer.stopped else .parked)
        ≠ .armed := by split <;> decide
    simp only [Bool.false_eq_true, ite_false, off, decide_eq_true_eq]
    by_cases blocked : status g.next_emission.status = .blocked
    · simp only [blocked, ne_eq, not_true_eq_false, ite_false, ite_true]
      cases first with
      | none => rfl
      | some t =>
        obtain ⟨m, hm, vm⟩ := ticks_from_refines t stop r.pacer.pacing_interval_ns
        obtain ⟨next, he, ve⟩ := restart_time_refines r t (fun _ => interval)
        rw [count_slots] at vm
        simp only [Option.map_some, ge_iff_le, UScalar.le_equiv, hm, he, bind_ok,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        have immediate := narrow m
        rw [vm] at immediate
        cases gated <;> cases parked : r.window_parked <;>
          simp only [Bool.false_eq_true, false_and, false_or, true_or, true_and, ite_true,
            ite_false]
        all_goals try exact immediate
        all_goals try (split_ifs with h <;> try exact immediate)
        all_goals
          cases next with
          | none =>
            have high : stop.val < restartTime (senderConfig r) r.pacer.first_pacing_time_ns.val t.val := by
              simp [limit] at ve
              have : stop.val ≤ PfcControl.maxWord := U64.le_max stop
              omega
            simp only [senderConfig] at high
            rw [RoceSpec.slots, ite_eq_right (fun h => high.not_ge h.2)]
            rfl
          | some u =>
            obtain ⟨k, hk, vk⟩ := ticks_from_refines u stop r.pacer.pacing_interval_ns
            have eq : u.val = restartTime (senderConfig r) r.pacer.first_pacing_time_ns.val t.val := by
              simp only [limit, Option.map_some] at ve
              split at ve <;> simp_all only [Option.some.injEq, reduceCtorEq]
            rw [count_slots, eq] at vk
            simp only [hk, bind_ok]
            exact (narrow k).trans (by rw [vk]; rfl)
    · have z : n.val = 0 := by
        cases hk : g.next_emission.status <;>
          simp [gridStart, armed, hk, status] at vn blocked <;> exact vn
      simp only [ne_eq, blocked, not_false_eq_true, ite_true, ite_false]
      exact (narrow n).trans (by rw [z])
  · simp [gridStart, armed, count_slots] at vn
    simp only [ite_true]
    exact (narrow n).trans (by rw [vn])

theorem checked128 (n : Nat) :
    (UScalar.tryMkOpt .U128 n).isSome = decide (n ≤ maxU128) := by
  have eq := UScalar.tryMkOpt_eq .U128 n
  cases he : UScalar.tryMkOpt .U128 n with
  | some a =>
    rw [he] at eq
    have fit : n ≤ maxU128 := by rw [← eq.1]; exact U128.le_max _
    simp [fit]
  | none =>
    rw [he] at eq
    simp only [UScalar.inBounds, UScalarTy.U128_numBits_eq] at eq
    have over : ¬ n ≤ maxU128 := by unfold maxU128; omega
    simp [over]

theorem credit_room_refines (g : FlowGeneratorState) (r : RoceGenerator) (ticks : U64) :
    qp.credit_room r ticks =
      ok (RoceSpec.creditRoom (senderConfig r) (senderState g r) ticks.val) := by
  obtain ⟨p, hp, vp⟩ := widen_product r.controller.config.maximum_rate_bps
    r.pacer.pacing_interval_ns
  let k := core.convert.num.FromU128U64.from ticks
  have mul : U128.checked_mul p k = UScalar.tryMkOpt .U128 (ticks.val * p.val) := by
    rw [Nat.mul_comm, ← show k.val = ticks.val from core.convert.num.FromU128U64.from_val_eq _]
    exact checked_word _
  have add (a : U128) : U128.checked_add a r.pacer.credit_quanta =
      UScalar.tryMkOpt .U128 (a.val + r.pacer.credit_quanta.val) := checked_word _
  dsimp only [k] at mul
  simp only [qp.credit_room, lift, bind_ok, hp, mul, RoceSpec.creditRoom,
    tickCredit, senderState, senderConfig, ← vp]
  have result := UScalar.tryMkOpt_eq .U128 (ticks.val * p.val)
  cases ht : UScalar.tryMkOpt .U128 (ticks.val * p.val) with
  | none =>
    rw [ht] at result
    simp only [UScalar.inBounds, UScalarTy.U128_numBits_eq] at result
    have over : ¬ r.pacer.credit_quanta.val + ticks.val * p.val ≤ maxU128 := by unfold maxU128; omega
    simp [over]
  | some a =>
    rw [ht] at result
    simp only [add, core.option.Option.is_some, checked128, result.1,
      Nat.add_comm (ticks.val * p.val)]

end RoceProof
