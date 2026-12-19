import Proof.Pfc.Admission
import Proof.Time.Link

/-! Checked reaction and headroom computations.
Adapted from the campaign's QueueHeadroom proofs for the shared time extraction. -/

namespace PfcControl.Admission

open Aeneas Aeneas.Std Result
open Protocols (success)
open RustTime.validate

private theorem rounded (n : Nat) :
    (n + 7999999999) / 8000000000 = DaysExecutor.ceilDiv n 8000000000 := by
  unfold DaysExecutor.ceilDiv
  rw [Nat.add_div (by decide)]
  have bound := Nat.mod_lt n (show 0 < 8000000000 by decide)
  split_ifs <;> omega

/-- Every pair of u64 delays has a representable u128 sum. The two
    possible error results distinguish product and rounding overflow. -/
theorem line_rate_bytes_refines (rate propagation reverseDelay : U64) :
    let r := Reaction.mk rate.val propagation.val reverseDelay.val
    let n := r.numerator
    let run := pfc_line_rate_bytes rate propagation reverseDelay
    if U128.max < n then
      run = ok (.Err (toStr "PFC line-rate headroom product overflows u128"))
    else if U128.max < n + 7999999999 then
      run = ok (.Err (toStr "PFC headroom rounding overflows u128"))
    else ∃ line, run = ok (.Ok line) ∧ line.val = r.lineBytes := by
  let widen := core.convert.num.FromU128U64.from
  have wide (x : U64) : (widen x).val = x.val :=
    core.convert.num.FromU128U64.from_val_eq x
  have window := U128.checked_add_bv_spec (widen propagation) (widen reverseDelay)
  rw [wide, wide] at window
  dsimp only [Reaction.lineBytes, Reaction.numerator]
  unfold pfc_line_rate_bytes
  simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  cases sum : U128.checked_add (widen propagation) (widen reverseDelay) with
  | none =>
    rw [sum, U128.max_eq] at window
    have p := U64.le_max propagation
    have r := U64.le_max reverseDelay
    omega
  | some time =>
    rw [sum] at window
    have product := U128.checked_mul_bv_spec (widen rate) time
    rw [wide, window.2.1] at product
    simp only [bind_ok]
    cases mul : U128.checked_mul (widen rate) time with
    | none =>
      rw [mul] at product
      rw [ite_eq_left product]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | some n =>
      rw [mul] at product
      rw [ite_eq_right (Nat.not_lt.mpr product.1)]
      obtain ⟨delta, sub, val, _⟩ :=
        success (U128.sub_spec (x := 8000000000#u128) (y := 1#u128) (by decide))
      change delta.val = 7999999999 at val
      have round := U128.checked_add_bv_spec n delta
      rw [product.2.1, val] at round
      simp only [bind_ok, sub]
      cases add : U128.checked_add n delta with
      | none =>
        rw [add] at round
        rw [ite_eq_left round]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | some roundedN =>
        rw [add] at round
        rw [ite_eq_right (Nat.not_lt.mpr round.1)]
        obtain ⟨line, div, eq⟩ := success (U128.div_spec roundedN (y := 8000000000#u128)
          (by decide))
        refine ⟨line, by simp only [bind_ok, div], ?_⟩
        rw [eq, round.2.1]
        exact rounded _

theorem required_headroom_refines (frame : U64) (lineBytes : U128) :
    let n := reserve frame.val lineBytes.val
    let run := pfc_required_headroom_bytes frame lineBytes
    if U128.max < n then
      run = ok (.Err (toStr "PFC required headroom overflows u128"))
    else ∃ bytes, run = ok (.Ok bytes) ∧ bytes.val = n := by
  dsimp only [reserve]
  unfold pfc_required_headroom_bytes
  simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  by_cases zero : frame.val = 0
  · simp [zero]
  rw [ite_eq_right zero, ite_eq_right zero]
  obtain ⟨small, sub, val, _⟩ := success (U64.sub_spec (x := frame) (y := 1#u64)
    (by rw [show (1#u64).val = 1 from rfl]; omega))
  rw [show (1#u64).val = 1 from rfl] at val
  let widen := core.convert.num.FromU128U64.from
  have wide (x : U64) : (widen x).val = x.val :=
    core.convert.num.FromU128U64.from_val_eq x
  have first := U128.checked_add_bv_spec (widen small) lineBytes
  rw [wide, val] at first
  simp only [sub, lift, bind_ok]
  cases add : U128.checked_add (widen small) lineBytes with
  | none =>
    rw [add] at first
    rw [ite_eq_left (by omega)]
    simp [RustTime.core.option.Option.and_then, core.option.Option.ok_or]
  | some partialSum =>
    rw [add] at first
    have second := U128.checked_add_bv_spec partialSum (widen frame)
    rw [wide, first.2.1] at second
    simp only [RustTime.core.option.Option.and_then,
      pfc_required_headroom_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once,
      lift, bind_ok]
    cases add' : U128.checked_add partialSum (widen frame) with
    | none =>
      rw [add'] at second
      rw [ite_eq_left second]
      rfl
    | some n =>
      rw [add'] at second
      rw [ite_eq_right (Nat.not_lt.mpr second.1)]
      exact ⟨n, rfl, second.2.1⟩

/-- For the exact 64-byte reverse-link delay used by validation, the Rust
    result is the least whole number of bytes covering the reaction window. -/
theorem reaction_window_refines (controlled reverse : RustTime.image.LinkDescriptor)
    (delay : U64) (lineBytes : U128)
    (reverseTime : reverse.delay_ns 64#u64 = ok (.Ok delay))
    (line : pfc_line_rate_bytes controlled.rate_bps controlled.propagation_ns delay =
      ok (.Ok lineBytes)) :
    ∀ bytes : Nat, lineBytes.val ≤ bytes ↔
      (Reaction.mk controlled.rate_bps.val controlled.propagation_ns.val
        (DaysExecutor.linkDelayNs (TimeProof.link reverse) 64)).numerator ≤ 8000000000 * bytes := by
  have elapsed := TimeProof.delay_ns_refines reverse 64#u64
  simp only [TimeProof.Refines, reverseTime, show (64#u64).val = 64 from rfl] at elapsed
  split_ifs at elapsed <;> simp at elapsed
  have amount := line_rate_bytes_refines controlled.rate_bps controlled.propagation_ns delay
  simp only [line] at amount
  split_ifs at amount <;> simp at amount
  intro bytes
  rw [amount, elapsed, Reaction.lineBytes,
    ← ceilDiv_le_iff_le_mul (by decide : 0 < (8000000000 : Nat)), Nat.ceilDiv_eq_add_pred_div]
  rw [show ∀ n : Nat, n + 8000000000 - 1 = n + 7999999999 by intro n; omega]
  rw [rounded]

/-- Exact worst-case bound under the validator's model of two bounded
    frames and the intervening line-rate allowance. A crossing frame has
    positive size, so frame zero correctly requires no space. -/
theorem reserve_iff (frame lineBytes budget : Nat) :
    reserve frame lineBytes ≤ budget ↔
      ∀ threshold prev first wire last : Nat, prev < threshold → 0 < first →
        first ≤ frame → wire ≤ lineBytes → last ≤ frame →
          prev + first + wire + last ≤ threshold + budget := by
  unfold reserve
  constructor
  · intro enough threshold prev first wire last below positive bounded reaction final
    split at enough <;> omega
  · intro safe
    split
    · exact Nat.zero_le _
    · rename_i positive
      have maxCase := safe 1 0 frame lineBytes frame (by decide)
        (Nat.pos_of_ne_zero positive) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      omega

theorem minimum_headroom (frame : U64) (lineBytes headroom : U128)
    (run : pfc_required_headroom_bytes frame lineBytes = ok (.Ok headroom)) :
    ∀ budget : Nat, headroom.val ≤ budget ↔
      ∀ threshold prev first wire last : Nat, prev < threshold → 0 < first →
        first ≤ frame.val → wire ≤ lineBytes.val → last ≤ frame.val →
          prev + first + wire + last ≤ threshold + budget := by
  have amount := required_headroom_refines frame lineBytes
  simp only [run] at amount
  split_ifs at amount <;> simp at amount
  intro budget
  rw [amount, reserve_iff]

end PfcControl.Admission
