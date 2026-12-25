import Proof.Roce.View
import Proof.Roce.Spec

/-! The size of a packet and the window of a sender, for every value of the machine words. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- Converting a failed unsigned operation to an option preserves the
distinction between exact success and overflow. -/
theorem checked_word {ty : UScalarTy} (n : Nat) :
    Option.ofResult (UScalar.tryMk ty n) = UScalar.tryMkOpt ty n := by
  unfold UScalar.tryMk
  cases UScalar.tryMkOpt ty n <;> rfl

/-- Any two word-sized natural numbers have a double-word product. -/
private theorem mul_fits {x y : Nat} (hx : x ≤ U64.max) (hy : y ≤ U64.max) :
    x * y ≤ U128.max :=
  (Nat.mul_le_mul hx hy).trans (by rw [U64.max_eq, U128.max_eq]; decide)

theorem packet_size_refines (r : RoceGenerator) (psn : U64)
    (h : psn.val ≤ r.pacer.total_bytes.val) :
    ∃ n, packet_size r psn = ok n ∧ n.val = packetSize (senderConfig r) psn.val := by
  obtain ⟨remain, he, hv, _⟩ := success (U64.sub_spec (x := r.pacer.total_bytes) (y := psn) h)
  simp only [packet_size, he, bind_ok, packetSize, senderConfig, UScalar.lt_equiv, hv]
  split
  · rename_i hlt
    exact ⟨_, rfl, (min_eq_left hlt.le).symm⟩
  · rename_i hge
    exact ⟨_, rfl, hv.trans (min_eq_right (Nat.le_of_not_gt hge)).symm⟩

theorem widen_product (x y : U64) :
    ∃ p, (core.convert.num.FromU128U64.from x * core.convert.num.FromU128U64.from y) = ok p ∧
      p.val = x.val * y.val := by
  obtain ⟨p, hp, vp⟩ := success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from x) (y := core.convert.num.FromU128U64.from y) (by
      simp only [core.convert.num.FromU128U64.from_val_eq]
      exact mul_fits (by rw [U64.max_eq]; exact U64.le_max x)
        (by rw [U64.max_eq]; exact U64.le_max y)))
  simp only [core.convert.num.FromU128U64.from_val_eq] at vp
  exact ⟨p, hp, vp⟩

/-- The extracted conversion and fallback saturate to the maximum word. -/
private theorem narrow (x : U128) :
    ∃ r, RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok r ∧
      (core.result.Result.unwrap_or r core.num.U64.MAX).val = min maxU64 x.val := by
  unfold RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  simp only [gt_iff_lt, UScalar.lt_equiv, lift, bind_ok]
  split
  · rename_i h
    change maxU64 < x.val at h
    refine ⟨_, rfl, ?_⟩
    rw [core.result.Result.unwrap_or_err, min_eq_left h.le]
    rfl
  · rename_i h
    change ¬ maxU64 < x.val at h
    refine ⟨_, rfl, ?_⟩
    rw [core.result.Result.unwrap_or_ok, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
      Nat.mod_eq_of_lt (by unfold maxU64 at h; omega), min_eq_right (Nat.le_of_not_gt h)]

/-- Behavior on the entire word domain, including a zero controller maximum
or a scaled window beyond the representable range. -/
def machineWindow (c : SenderConfig) (rate : Nat) : Option Nat :=
  if c.windowBytes = 0 then none
  else if c.variableWindow then
    some (max 1 (min maxU64 (c.windowBytes * rate / max c.maximumRateBps 1)))
  else some c.windowBytes

theorem window_all (r : RoceGenerator) (rate : U64) :
    ∃ w, window_bytes_at_rate r rate = ok w ∧
      w.map UScalar.val = machineWindow (senderConfig r) rate.val := by
  simp only [window_bytes_at_rate, machineWindow, senderConfig, UScalar.eq_equiv,
    show (0#u64).val = 0 by rfl, lift, bind_ok]
  by_cases disabled : r.window_bytes.val = 0
  · simp [disabled]
  by_cases variableWin : r.variable_window = true
  · obtain ⟨prod, hp, vp⟩ := widen_product r.window_bytes rate
    let divisor := core.convert.num.FromU128U64.from
      (core.cmp.impls.OrdU64.max r.controller.config.maximum_rate_bps 1#u64)
    have hd : divisor.val = max r.controller.config.maximum_rate_bps.val 1 := by
      unfold divisor
      rw [core.convert.num.FromU128U64.from_val_eq,
        core.cmp.impls.OrdU64.max_val]
      rfl
    obtain ⟨quot, hq, vq⟩ := success (U128.div_spec prod (y := divisor) (by rw [hd]; omega))
    obtain ⟨result, hr, vr⟩ := narrow quot
    dsimp only [divisor] at hq
    simp only [disabled, variableWin, ite_false, ite_true, hp, hq, hr, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map_some, core.cmp.impls.OrdU64.max_val, vr, vq, vp, hd, max_comm _ (1#u64).val]
    rfl
  · simp [disabled, variableWin]

def machineBound (r : RoceGenerator) : Bool :=
  (machineWindow (senderConfig r) r.controller.current_rate_bps.val).any
    (fun w => r.next_psn.val - r.snd_una.val ≥ w)

theorem window_bound_all (r : RoceGenerator) :
    window_bound r = ok (machineBound r) := by
  obtain ⟨w, hw, hw'⟩ := window_all r r.controller.current_rate_bps
  simp only [window_bound, window_bytes, machineBound, hw, bind_ok, ← hw']
  cases w with
  | none => rfl
  | some bytes =>
    have hs : (core.num.U64.saturating_sub r.next_psn r.snd_una).val =
        r.next_psn.val - r.snd_una.val := by
      have := U64.le_max r.next_psn
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
        BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
      exact Nat.mod_eq_of_lt (by omega)
    simp [core.option.Option.is_some_and,
      window_bound.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      lift, hs]

theorem branch {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then ok x else ok y) = ok (if p then x else y) := by
  split <;> rfl

/-- Exact domain of agreement with LeanGuard. A zero divisor makes Lean's
    quotient zero, while Rust divides by one before applying the floor of one. -/
def scales (c : SenderConfig) (rate : Nat) : Prop :=
  c.windowBytes ≠ 0 → c.variableWindow = true →
    c.windowBytes * rate / c.maximumRateBps ≤ maxU64 ∧
    (c.maximumRateBps = 0 → c.windowBytes * rate ≤ 1)

theorem window_agrees_iff (c : SenderConfig) (rate : Nat) :
    machineWindow c rate = window c rate ↔ scales c rate := by
  by_cases hw : c.windowBytes = 0
  · simp [machineWindow, window, scales, hw]
  by_cases hv : c.variableWindow = true
  · by_cases hm : c.maximumRateBps = 0
    · simp [machineWindow, window, scales, hw, hv, hm, maxU64]
    · have hd := max_eq_left (show 1 ≤ c.maximumRateBps by omega)
      simp [machineWindow, window, scales, hw, hv, hm, hd, maxU64]
      omega
  · simp [machineWindow, window, scales, hv, hw]

theorem scales_of_rate_le (r : RoceGenerator) (rate : U64)
    (h : rate.val ≤ r.controller.config.maximum_rate_bps.val) :
    scales (senderConfig r) rate.val := by
  intro _ _
  change r.window_bytes.val * rate.val / r.controller.config.maximum_rate_bps.val ≤ maxU64 ∧
    (r.controller.config.maximum_rate_bps.val = 0 → r.window_bytes.val * rate.val ≤ 1)
  constructor
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul h (U64.le_max _)
  · intro hz
    simp [Nat.eq_zero_of_le_zero (h.trans_eq hz)]

theorem window_at_rate_refines (r : RoceGenerator) (rate : U64)
    (h : scales (senderConfig r) rate.val) :
    ∃ w, window_bytes_at_rate r rate = ok w ∧
      w.map UScalar.val = window (senderConfig r) rate.val := by
  obtain ⟨w, hw, hval⟩ := window_all r rate
  exact ⟨w, hw, hval.trans ((window_agrees_iff _ _).mpr h)⟩

theorem window_refines (r : RoceGenerator)
    (h : scales (senderConfig r) r.controller.current_rate_bps.val) :
    ∃ w, window_bytes r = ok w ∧
      w.map UScalar.val = window (senderConfig r) r.controller.current_rate_bps.val := by
  exact window_at_rate_refines r _ h

/-- Agreement of binding decisions is weaker than equality of window sizes.
    The two possible differences are a zero divisor and saturation at the word limit. -/
def boundDomain (r : RoceGenerator) : Prop :=
  let c := senderConfig r
  let product := c.windowBytes * r.controller.current_rate_bps.val
  let outstanding := r.next_psn.val - r.snd_una.val
  c.windowBytes ≠ 0 → c.variableWindow = true →
    (c.maximumRateBps = 0 → 0 < outstanding → min maxU64 product ≤ outstanding) ∧
    (maxU64 ≤ outstanding → product / c.maximumRateBps ≤ outstanding)

theorem bound_agrees_iff (g : FlowGeneratorState) (r : RoceGenerator) :
    machineBound r =
      windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) ↔
      boundDomain r := by
  simp only [machineBound, windowBound, boundDomain, senderState]
  by_cases hw : (senderConfig r).windowBytes = 0
  · simp [machineWindow, window, hw]
  by_cases hv : (senderConfig r).variableWindow = true
  · by_cases hm : (senderConfig r).maximumRateBps = 0
    · simp [machineWindow, window, hw, hv, hm, maxU64]
      omega
    · have hd := max_eq_left (show 1 ≤ (senderConfig r).maximumRateBps by omega)
      simp [machineWindow, window, hw, hv, hm, hd, maxU64]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega
  · simp [machineWindow, window, hv, hw]

theorem window_bound_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (h : boundDomain r) :
    window_bound r =
      ok (windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r)) := by
  rw [window_bound_all, (bound_agrees_iff g r).mpr h]

theorem boundDomain_of_scales (r : RoceGenerator)
    (h : scales (senderConfig r) r.controller.current_rate_bps.val) :
    boundDomain r := by
  intro hw hv
  obtain ⟨hq, hz⟩ := h hw hv
  exact ⟨fun h₀ ho => (min_le_right _ _).trans ((hz h₀).trans ho), fun hm => hq.trans hm⟩

/-- A pair with bytes left to send is within the domain, if a variable window comes with a maximum rate. -/
theorem boundDomain_pending (r : RoceGenerator)
    (h : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    boundDomain r := by
  intro _ hv
  have ht : r.pacer.total_bytes.val ≤ maxU64 := U64.le_max _
  have hm : 0 < (senderConfig r).maximumRateBps := h hv
  constructor <;> intro <;> omega

end RoceProof
