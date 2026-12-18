import Proof.Constant.Funs
import Proof.Words

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar

/-- Only evaluated at fitting natural results of the word checks below. -/
def word (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

theorem word_eq {n : Nat} (h : n ≤ U64.max) : (word n).val = n := by
  rw [U64.max_eq] at h
  change n % (2 ^ 64) = n
  exact Nat.mod_eq_of_lt (by omega)

theorem added (x y : U64) :
    U64.checked_add x y =
      if x.val + y.val ≤ U64.max then some (word (x.val + y.val)) else none := by
  have spec := U64.checked_add_bv_spec x y
  cases eq : U64.checked_add x y with
  | none =>
    rw [eq] at spec
    rw [ite_eq_right (Nat.not_le_of_gt spec)]
  | some z =>
    rw [eq] at spec
    rw [ite_eq_left spec.1, Option.some.injEq, UScalar.eq_equiv, word_eq spec.1]
    exact spec.2.1

theorem allocated (node count seq : U64) :
    let id := node.val + count.val * seq.val
    allocate_payload_id node count seq =
      ok (if seq.val < U64.max ∧ id ≤ U64.max then some (word id) else none) := by
  dsimp only
  simp only [allocate_payload_id, PayloadId.from_node_sequence, lift, bind_ok,
    added seq, show (1#u64).val = 1 from rfl]
  by_cases room : seq.val + 1 ≤ U64.max
  · simp only [room, ite_true, RustConstant.core.option.Option.and_then,
      show PayloadId.from_node_sequence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
        (seq, count) (word (seq.val + 1)) = ok (U64.checked_mul seq count) from rfl,
      bind_ok]
    have product := U64.checked_mul_bv_spec seq count
    rw [Nat.mul_comm seq.val] at product
    cases mul : U64.checked_mul seq count with
    | none =>
      rw [mul] at product
      rw [ite_eq_right (by omega)]
      simp only [bind_ok, core.option.Option.map]
    | some x =>
      rw [mul] at product
      simp only [
        PayloadId.from_node_sequence.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
        added, product.2.1, Nat.add_comm _ node.val, bind_ok,
        show seq.val < U64.max by omega, true_and]
      split <;> simp only [core.option.Option.map, RustConstant.P.Insts.CoreOpsFunctionFnOnceTupleU64PayloadId.call_once,
        PayloadId.constructor, bind_tc_ok]
  · simp only [room, ite_false, ite_eq_right (show ¬ (seq.val < U64.max ∧
      node.val + count.val * seq.val ≤ U64.max) by omega)]
    simp only [RustConstant.core.option.Option.and_then, bind_ok, core.option.Option.map]

abbrev delayFn :=
  TransitionState.host_packet_arrival.closure.Insts.CoreOpsFunctionFnOnceTupleU64

abbrev stopFn :=
  TransitionState.host_packet_arrival.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool

theorem delay_refines (now interval : U64) (fit : now.val + interval.val ≤ U64.max) :
    delayFn.call_once (now, interval) () = ok (word (now.val + interval.val)) := by
  obtain ⟨v, add, val⟩ := Protocols.success (U64.add_spec fit)
  have hv : v = word (now.val + interval.val) := by
    rw [UScalar.eq_equiv, word_eq fit]
    exact val
  exact hv ▸ add

theorem stop_refines (next stop : U64) :
    stopFn.call_once stop next = ok (decide (next.val ≤ stop.val)) := by
  change ok (decide (next ≤ stop)) = _
  simp only [UScalar.le_equiv]

end ConstantProof
