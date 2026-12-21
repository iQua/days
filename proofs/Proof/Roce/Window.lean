import Proof.Pfc.GridTick
import Proof.Roce.Spec

namespace RoceProof

open PfcControl.Grid (senderConfig pacer senderState machineWindow window_all machineBound
  window_bound_all limit)

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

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

theorem boundDomain_pending (r : RoceGenerator)
    (h : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    boundDomain r := by
  intro _ hv
  have ht : r.pacer.total_bytes.val ≤ maxU64 := U64.le_max _
  have hm : 0 < (senderConfig r).maximumRateBps := h hv
  constructor <;> intro <;> omega

end RoceProof
