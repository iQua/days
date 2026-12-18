import Proof.QueueHeadroom.Funs
import Proof.Time.Result

namespace QueueHeadroomProof

open Aeneas Aeneas.Std Result
open Protocols (success)
open RustQueueHeadroom.validate
open LeanGuard.Days LeanGuard.Days.LinkReplay
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.admit from LeanGuard.Days.LinkReplay

def numerator (rate propagation reverseDelay : Nat) : Nat :=
  rate * (propagation + reverseDelay)

def required (frame lineBytes : Nat) : Nat :=
  if frame = 0 then 0 else frame - 1 + lineBytes + frame

private theorem rounded (n : Nat) :
    (n + 7999999999) / 8000000000 = DaysExecutor.ceilDiv n 8000000000 := by
  unfold DaysExecutor.ceilDiv
  rw [Nat.add_div (by decide)]
  have bound := Nat.mod_lt n (show 0 < 8000000000 by decide)
  split_ifs <;> omega

/-- Every pair of u64 delays has a representable u128 sum. The two
    possible error results distinguish product and rounding overflow. -/
theorem line_rate_bytes_refines (rate propagation reverseDelay : U64) :
    let n := numerator rate.val propagation.val reverseDelay.val
    let run := pfc_line_rate_bytes rate propagation reverseDelay
    if U128.max < n then
      run = ok (.Err (toStr "PFC line-rate headroom product overflows u128"))
    else if U128.max < n + 7999999999 then
      run = ok (.Err (toStr "PFC headroom rounding overflows u128"))
    else ∃ line, run = ok (.Ok line) ∧ line.val = DaysExecutor.ceilDiv n 8000000000 := by
  let widen := core.convert.num.FromU128U64.from
  have wide (x : U64) : (widen x).val = x.val :=
    core.convert.num.FromU128U64.from_val_eq x
  have window := U128.checked_add_bv_spec (widen propagation) (widen reverseDelay)
  rw [wide, wide] at window
  dsimp only [numerator]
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
    let n := required frame.val lineBytes.val
    let run := pfc_required_headroom_bytes frame lineBytes
    if U128.max < n then
      run = ok (.Err (toStr "PFC required headroom overflows u128"))
    else ∃ bytes, run = ok (.Ok bytes) ∧ bytes.val = n := by
  dsimp only [required]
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
    simp [RustQueueHeadroom.core.option.Option.and_then, core.option.Option.ok_or]
  | some partialSum =>
    rw [add] at first
    have second := U128.checked_add_bv_spec partialSum (widen frame)
    rw [wide, first.2.1] at second
    simp only [RustQueueHeadroom.core.option.Option.and_then,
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
      numerator controlled.rate_bps.val controlled.propagation_ns.val
        (DaysExecutor.linkDelayNs (TimeProof.link reverse) 64) ≤ 8000000000 * bytes := by
  have elapsed := TimeProof.delay_ns_refines reverse 64#u64
  simp only [TimeProof.Refines, reverseTime, show (64#u64).val = 64 from rfl] at elapsed
  split_ifs at elapsed <;> simp at elapsed
  have amount := line_rate_bytes_refines controlled.rate_bps controlled.propagation_ns delay
  simp only [line] at amount
  split_ifs at amount <;> simp at amount
  intro bytes
  rw [amount, elapsed, ← ceilDiv_le_iff_le_mul (by decide : 0 < (8000000000 : Nat)),
    Nat.ceilDiv_eq_add_pred_div]
  rw [show ∀ n : Nat, n + 8000000000 - 1 = n + 7999999999 by intro n; omega]
  rw [rounded]

/-- Exact worst-case bound under the validator's model of two bounded
    frames and the intervening line-rate allowance. A crossing frame has
    positive size, so frame zero correctly requires no space. -/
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
  rw [amount, required]
  constructor
  · intro enough threshold prev first wire last below positive bounded reaction final
    split at enough <;> omega
  · intro safe
    split
    · exact Nat.zero_le _
    · rename_i positive
      have maxCase := safe 1 0 frame.val lineBytes.val frame.val (by decide)
        (Nat.pos_of_ne_zero positive) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      omega

/-- A frame crossing XOFF emits PAUSE in LeanGuard. Within the bounded
    reaction window its PFC gate cannot reject a subsequent bounded frame.
    The remaining admission decision may still drop for other reasons. -/
theorem replay_gate_refines (m : Monitor) (frame : U64) (lineBytes headroom : U128)
    (packets : Packets) (q : Queue) (packet : Packet)
    (seed line id hop time rate depth first wire : Nat)
    (run : pfc_required_headroom_bytes frame lineBytes = ok (.Ok headroom))
    (enough : m.xoff + headroom.val ≤ m.capacity)
    (matching : m.frame = frame.val) (clear : m.asserted = false)
    (below : m.occupancy < m.xoff) (crosses : m.xoff ≤ m.occupancy + first)
    (bounded : first ≤ m.frame) (reaction : wire ≤ lineBytes.val)
    (last : packet.bytes ≤ m.frame) :
    let during := {m with occupancy := m.occupancy + first + wire, asserted := true}
    Semantics.Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ (m.occupancy + first) =
      (⟨m.xon, m.xoff, true⟩, some .pause) ∧
    LeanGuard.Days.LinkReplay.admit packets q packet seed line id hop time rate depth (some during) =
      LeanGuard.Days.LinkReplay.admit packets q packet seed line id hop time rate depth none := by
  have fits := (minimum_headroom frame lineBytes headroom run headroom.val).mp
    (Nat.le_refl _) m.xoff m.occupancy first wire packet.bytes below (by omega)
    (by omega) reaction (by omega)
  have gate : ¬m.occupancy + first + wire + packet.bytes > m.capacity := by omega
  constructor
  · simp [Semantics.Pfc.occupancyTransition, clear, crosses]
  · simp only [LeanGuard.Days.LinkReplay.admit, Option.any_some, Option.any_none,
      gate, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]

end QueueHeadroomProof
