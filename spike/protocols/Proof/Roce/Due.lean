import Proof.Roce.Views
import LeanGuard.Days.Dcqcn.Semantics

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce RustRoce.image RustRoce.roce LeanGuard.Days

def controllerState (c : dcqcn.DcqcnController) : Dcqcn.State where
  alphaQ63 := c.alpha_q63.val
  currentRateBps := c.current_rate_bps.val
  targetRateBps := c.target_rate_bps.val
  nextAlphaNs := c.next_alpha_ns.val
  nextDecreaseNs := c.next_decrease_ns.val
  nextIncreaseNs := c.next_increase_ns.val
  stage := c.stage.val
  armed := c.armed
  alphaPending := c.alpha_pending
  decreasePending := c.decrease_pending
  increaseArmed := c.increase_armed

/-- The earliest rate-changing instant used in LeanGuard's RoCE controller join. -/
def controllerDue (c : dcqcn.DcqcnController) : Nat :=
  min (Dcqcn.increaseDue (controllerState c)) (Dcqcn.decreaseDue (controllerState c))

private theorem choose_min (x y : Nat) : (if x < y then x else y) = min x y := by
  split <;> omega

theorem due_refines (c : dcqcn.DcqcnController) :
    ∃ t, c.due_ns = ok t ∧ t.val = controllerDue c := by
  have hm : core.num.U64.MAX.val = Dcqcn.maxU64 := rfl
  simp only [dcqcn.DcqcnController.due_ns, branch, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [controllerDue, Dcqcn.increaseDue, Dcqcn.decreaseDue, controllerState,
    UScalar.lt_equiv, apply_ite UScalar.val, hm]
  exact choose_min _ _

end RoceProof
