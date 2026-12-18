import Proof.Roce.SenderRow
import Proof.Roce.Settle
import Proof.Roce.Floor
import Proof.RoceTick.Funs

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

private theorem checked {x y p : U128} (h : x * y = ok p) :
    U128.checked_mul x y = some p := by
  change Option.ofResult (x * y) = _
  rw [h]
  rfl

private theorem mul_constant (x : U64) (y : U128) (hy : y.val ≤ U64.max) :
    ∃ p, core.convert.num.FromU128U64.from x * y = ok p ∧ p.val = x.val * y.val := by
  have h : (core.convert.num.FromU128U64.from x).val * y.val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq]
    exact mul_fits (by rw [U64.max_eq]; exact U64.le_max x) hy
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec h)
  rw [core.convert.num.FromU128U64.from_val_eq] at pv
  exact ⟨p, hp, pv⟩

/-- Scalar's denominator-one scale and earned tick in the two word widths. -/
theorem tick_price (rate interval : U64) :
    RustRoceTick.scalar.pacing_credit_scale 1#u64 = ok (some 1000000000#u128) ∧
    ∃ x, RustRoceTick.scalar.pacing_tick_credit rate interval = ok (some x) ∧
      x.val = rate.val * interval.val := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, zv⟩ := mul_constant 1#u64 1000000000#u128 (by rw [U64.max_eq]; decide)
    have e : z = 1000000000#u128 := by rw [UScalar.eq_equiv, zv]; rfl
    simp only [RustRoceTick.scalar.pacing_credit_scale, lift, bind_ok, checked hz, e]
  obtain ⟨z, hz, zv⟩ := wide_product rate interval
  refine ⟨z, ?_, zv⟩
  simp only [RustRoceTick.scalar.pacing_tick_credit, lift, bind_ok, checked hz]

theorem cost_price (bytes : U64) :
    ∃ cost, RustRoceTick.scalar.paced_packet_cost bytes 1000000000#u128 = ok (some cost) ∧
      cost.val = packetCost bytes.val := by
  obtain ⟨bits, hb, bv⟩ := mul_constant bytes 8#u128 (by rw [U64.max_eq]; decide)
  change bits.val = bytes.val * 8 at bv
  have h : bits.val * (1000000000#u128).val ≤ U128.max := by
    change bits.val * 1000000000 ≤ U128.max
    rw [U128.max_eq]
    have := U64.le_max bytes
    omega
  obtain ⟨cost, hc, cv⟩ := success (U128.mul_spec h)
  refine ⟨cost, ?_, ?_⟩
  · simp only [RustRoceTick.scalar.paced_packet_cost, lift, bind_ok, checked hb]
    exact congrArg ok (checked hc)
  · rw [cv, bv, Nat.mul_assoc]
    rfl

theorem add64 (x y : U64) :
    if x.val + y.val ≤ maxU64 then
      ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val
    else U64.checked_add x y = none := by
  have h := U64.checked_add_bv_spec x y
  rw [show maxU64 = U64.max by rw [U64.max_eq]; rfl]
  cases ha : U64.checked_add x y with
  | none =>
    rw [ha] at h
    rw [ite_eq_right (Nat.not_le_of_gt h)]
  | some z =>
    rw [ha] at h
    rw [ite_eq_left h.1]
    exact ⟨z, rfl, h.2.1⟩

theorem add128 (x y : U128) :
    if x.val + y.val ≤ maxU128 then
      ∃ z, U128.checked_add x y = some z ∧ z.val = x.val + y.val
    else U128.checked_add x y = none := by
  have h := U128.checked_add_bv_spec x y
  rw [show maxU128 = U128.max by rw [U128.max_eq]; rfl]
  cases ha : U128.checked_add x y with
  | none =>
    rw [ha] at h
    rw [ite_eq_right (Nat.not_le_of_gt h)]
  | some z =>
    rw [ha] at h
    rw [ite_eq_left h.1]
    exact ⟨z, rfl, h.2.1⟩

open RustRoceTick.event in
theorem allocate (node count seq : U64) :
    let id := node.val + count.val * seq.val
    if seq.val < maxU64 ∧ id ≤ maxU64 then
      ∃ p, RustRoceTick.scalar.allocate_payload_id node count seq = ok (some p) ∧ p.val = id
    else RustRoceTick.scalar.allocate_payload_id node count seq = ok none := by
  unfold RustRoceTick.scalar.allocate_payload_id
  rw [show maxU64 = U64.max by rw [U64.max_eq]; rfl]
  dsimp only
  have hs := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at hs
  simp only [PayloadId.from_node_sequence, lift, bind_ok]
  cases h : U64.checked_add seq 1#u64 with
  | none =>
    rw [h] at hs
    rw [ite_eq_right (by omega)]
    simp only [RustRoceTick.core.option.Option.and_then, bind_ok, core.option.Option.map]
  | some s =>
    rw [h] at hs
    have hm := U64.checked_mul_bv_spec seq count
    rw [Nat.mul_comm seq.val] at hm
    simp only [RustRoceTick.core.option.Option.and_then,
      show PayloadId.from_node_sequence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
        (seq, count) s = ok (U64.checked_mul seq count) from rfl,
      bind_ok]
    cases h' : U64.checked_mul seq count with
    | none =>
      rw [h'] at hm
      rw [ite_eq_right (by omega)]
      simp only [bind_ok, core.option.Option.map]
    | some product =>
      rw [h'] at hm
      have ha := U64.checked_add_bv_spec product node
      simp only [
        PayloadId.from_node_sequence.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
        bind_ok]
      cases h'' : U64.checked_add product node with
      | none =>
        rw [h''] at ha
        rw [ite_eq_right (by omega)]
        rfl
      | some id =>
        rw [h''] at ha
        rw [ite_eq_left (by omega)]
        refine ⟨id, ?_, by omega⟩
        simp only [core.option.Option.map, RustRoceTick.P.Insts.CoreOpsFunctionFnOnceTupleU64PayloadId.call_once,
          PayloadId.constructor, bind_tc_ok]

end RoceTickProof
