import Proof.RoceInit.Funs
import Proof.Words
import LeanGuard.Days.Roce.Semantics

namespace RoceInitProof

open Aeneas Aeneas.Std Result Protocols RustRoceInit RustRoceInit.scenario.compile
open LeanGuard.Days.Roce

private theorem byte_list (a : ByteArray) : a.toList = a.data.toList := by
  suffices ∀ i r, ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i
    from by simpa [ByteArray.toList] using this 0 []
  intro i r
  induction i, r using ByteArray.toList.loop.induct a with
  | case1 i r h ih =>
    have hi : i < a.data.toList.length := by simpa
    rw [ByteArray.toList.loop, ite_eq_left h, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, h]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h, List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt h),
      List.append_nil]

/-- UTF-8 cloning is exact for every string in the Aeneas representation. -/
theorem to_owned_literal (s : String) (h : s.toByteArray.size ≤ U32.max) :
    Str.Insts.AllocBorrowToOwnedString.to_owned (toStr s h) = ok s := by
  simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, toStr, Slice.from_val, List.map_map,
    Function.comp_def, UScalar.val, BitVec.toNat, UInt8.ofNat_toNat, byte_list]
  simp [String.fromUTF8?, s.isValidUTF8]

/-- Widen before either multiplication. The interval can exceed u64,
    but both products and the rounded quotient fit u128. -/
theorem interval_refines (mtu rate : U64) (hr : rate.val ≠ 0) :
    ∃ bits cost q, core.convert.num.FromU128U64.from mtu * 8#u128 = ok bits ∧
      bits * 1000000000#u128 = ok cost ∧
      core.num.U128.div_ceil cost (core.convert.num.FromU128U64.from rate) = ok q ∧
      q.val = noccPacingIntervalNs mtu.val rate.val := by
  obtain ⟨bits, hb, vb⟩ := success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from mtu) (y := 8#u128) (by
      rw [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
      change mtu.val * 8 ≤ _
      have := U64.le_max mtu
      omega))
  rw [core.convert.num.FromU128U64.from_val_eq] at vb
  change bits.val = mtu.val * 8 at vb
  obtain ⟨cost, hc, vc⟩ := success (U128.mul_spec (x := bits) (y := 1000000000#u128) (by
    rw [vb, U128.max_eq]
    change mtu.val * 8 * 1000000000 ≤ _
    have := U64.le_max mtu
    omega))
  obtain ⟨q, hq, vq⟩ := success (core.num.U128.div_ceil.spec cost
    (core.convert.num.FromU128U64.from rate) (by
      rw [core.convert.num.FromU128U64.from_val_eq]
      exact hr))
  refine ⟨bits, cost, q, hb, hc, hq, ?_⟩
  rw [vq, Nat.ceilDiv_eq_add_pred_div, core.convert.num.FromU128U64.from_val_eq, vc, vb,
    Nat.mul_assoc]
  rfl

theorem interval_narrow (q : U128) :
    if maxU64 < q.val then
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from q = ok (.Err .PosOverflow)
    else ∃ n, U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from q = ok (.Ok n) ∧
      n.val = q.val := by
  simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, gt_iff_lt,
    UScalar.lt_equiv, show (18446744073709551615#u128).val = maxU64 by rfl, lift, bind_ok]
  split
  · rfl
  · rename_i fits
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by unfold maxU64 at fits; omega)]

private theorem checked_word (n : Nat) :
    Option.ofResult (UScalar.tryMk .U64 n) = UScalar.tryMkOpt .U64 n := by
  unfold UScalar.tryMk
  cases UScalar.tryMkOpt .U64 n <;> rfl

private theorem check_word (n : Nat) :
    if maxU64 < n then UScalar.tryMkOpt .U64 n = none
    else ∃ w, UScalar.tryMkOpt .U64 n = some w ∧ w.val = n := by
  have h := UScalar.tryMkOpt_eq .U64 n
  cases e : UScalar.tryMkOpt .U64 n with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U64_numBits_eq] at h
    rw [ite_eq_left (by unfold maxU64; omega)]
  | some w =>
    rw [e] at h
    have fit : n ≤ maxU64 := by rw [← h.1]; exact U64.le_max _
    rw [ite_eq_right (Nat.not_lt_of_le fit)]
    exact ⟨w, rfl, h.1⟩

private theorem sat_pred (n : U64) :
    (core.num.U64.saturating_sub n 1#u64).val = n.val - 1 := by
  have := U64.le_max n
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

def lastTick (t : TrafficKey) (interval count : Nat) : Nat :=
  t.initial_delay_ns.val + interval * (count - 1)

/-- The two checked operations are exactly one bounds test on the
    unbounded final timestamp, including the empty-input case. -/
theorem timeline_refines (t : TrafficKey) (interval packets : U64) :
    let run := core.option.Option.and_then
      roce_pacer.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64
      (U64.checked_mul interval (core.num.U64.saturating_sub packets 1#u64)) t
    let last := lastTick t interval.val packets.val
    if maxU64 < last then run = ok none
    else ∃ endTime, run = ok (some endTime) ∧ endTime.val = last := by
  have mul (x y : U64) : U64.checked_mul x y = UScalar.tryMkOpt .U64 (x.val * y.val) :=
    checked_word _
  have add (x y : U64) : U64.checked_add x y = UScalar.tryMkOpt .U64 (x.val + y.val) :=
    checked_word _
  simp only [mul, sat_pred, lastTick]
  have h := check_word (interval.val * (packets.val - 1))
  split at h
  · rename_i over
    rw [ite_eq_left (lt_of_lt_of_le over (Nat.le_add_left _ _)), h]
    rfl
  · obtain ⟨extent, he, ve⟩ := h
    simp only [he, core.option.Option.and_then,
      roce_pacer.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once, add, ve]
    have hc := check_word (t.initial_delay_ns.val + interval.val * (packets.val - 1))
    split at hc
    · rename_i over
      rw [ite_eq_left over, hc]
    · rename_i fits
      obtain ⟨w, hw, vw⟩ := hc
      rw [ite_eq_right fits]
      exact ⟨w, by rw [hw], vw⟩

end RoceInitProof
