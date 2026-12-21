import Proof.Roce.Stability

/-! The credit guard uses the configured maximum even across controller
changes. It needs only the upper half of the two rate checks at entry. -/

namespace RoceProof

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.HostRole (Advanced)

def Capped (v : Config) (s : State) : Prop :=
  s.currentRateBps ≤ v.maximumRateBps ∧ s.targetRateBps ≤ v.maximumRateBps

variable {v : Config} {s : State} {r : RoceGenerator} {d : DcqcnController}

private theorem increase (h : Capped v s) (n : Nat) : Capped v (increaseFire v s n) := by
  simp only [Capped, increaseFire] at h ⊢
  split_ifs <;> omega

private theorem decrease (h : Capped v s) (minimum : v.minimumRateBps ≤ v.maximumRateBps)
    (n : Nat) : Capped v (decreaseCheck v s n) := by
  have cut : s.currentRateBps * (2 ^ 64 - s.alphaQ63) / 2 ^ 64 ≤ s.currentRateBps := by
    calc
      _ ≤ s.currentRateBps * 2 ^ 64 / 2 ^ 64 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := Nat.mul_div_cancel _ (by decide)
  simp only [Capped, decreaseCheck] at h ⊢
  split <;> omega

private theorem alpha (h : Capped v s) (n : Nat) : Capped v (alphaThrough v s n).1 := by
  unfold alphaThrough
  split <;> exact h

theorem Capped.advance (h : Capped v s) (minimum : v.minimumRateBps ≤ v.maximumRateBps)
    (n : Nat) (k : Counts) : Capped v (materialize v s n k).1 := by
  fun_induction materialize with
  | case1 => exact h
  | case2 _ _ _ _ ih => exact ih (increase h _)
  | case3 _ _ _ _ _ ih => exact ih (decrease (alpha h _) minimum _)

private theorem on_edge (h : Capped v s) (minimum : v.minimumRateBps ≤ v.maximumRateBps)
    (n : Nat) : Capped v (onFeedback v s n).1 ∧ Capped v (settle v s n).1 := by
  have step := h.advance minimum n {}
  have last := alpha step (n - 1)
  constructor
  · simp only [onFeedback]
    split_ifs <;> first | exact h | exact step | exact last
  · simp only [settle]
    split_ifs <;> first | exact h | exact step | exact last

theorem phase_capped {e : Event} {id : FlowId} {full halt : Bool}
    {row : Option DcqcnTransitionRecord} (ready : Ready r)
    (input : Capped (cfg r.controller.config) (state r.controller))
    (phase : Advanced e id full halt r.controller d row) :
    Capped (cfg d.config) (state d) := by
  obtain ⟨_, lo, hi⟩ := ready.rates
  rw [phase.1, phase.2.1]
  split
  · exact input
  · exact input.advance (lo.trans hi) _ _

theorem Acted.capped {g : FlowGeneratorState} {h : RoceAckHeader} {now : U64}
    {x y : DcqcnAdvance} {c : DcqcnController} (act : Acted g r h now x c d y)
    (ready : Ready r) (input : Capped (cfg r.controller.config) (state r.controller)) :
    Capped (cfg d.config) (state d) := by
  obtain ⟨_, lo, hi⟩ := ready.rates
  have edge := on_edge input (lo.trans hi) now.val
  have value : state d = (controlAt g r h now).1 := congrArg Prod.fst act.view
  rw [act.fixed, act.prior.config, value, controlAt, RoceSpec.control]
  split_ifs
  · exact input
  · exact edge.2
  · exact edge.1
  · exact input.advance (lo.trans hi) _ _

end RoceProof
