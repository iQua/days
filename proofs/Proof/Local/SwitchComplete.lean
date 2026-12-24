import Proof.Local.SwitchPause

/-! # The end of a transmission at a switch

The handler `switch_tx_complete`, for every scheduler, with PFC and credits, without HPCC and spraying. The
lemmas of the arrival cover all but three of its functions. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State}

@[agree] theorem first_eligible_agree {at' q queue pfc} (T : Twin n A o g l) (kind : n.kind = .Switch) :
    Agree (Both Eq) (scalar.switch.TransitionState.pfc_first_eligible g at' (home n) q queue pfc)
      (scalar.switch.TransitionState.pfc_first_eligible l at' 0#usize q queue pfc) := by
  unfold scalar.switch.TransitionState.pfc_first_eligible
  walk

/-- The queue whose transmission ended, at the slot of either engine. -/
inductive Ended (n : Node) : scalar.switch.SwitchCompletion → scalar.switch.SwitchCompletion → Prop
  | mk {q r x k} : Ended n ⟨home n, q, r, x, k⟩ ⟨0#usize, q, r, x, k⟩

@[agree] theorem switch_completion_agree {p} (T : Twin n A o g l) (kind : n.kind = .Switch) :
    Agree (Both (Ended n))
      (scalar.switch.TransitionState.switch_completion g n p) (scalar.switch.TransitionState.switch_completion l n p) := by
  unfold scalar.switch.TransitionState.switch_completion
  walk <;> exact .mk

@[agree] theorem switch_tx_complete_agree {parent children} (T : Twin n A o g l) (first : l.packets = o.2.packets) (kind : n.kind = .Switch) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_tx_complete false g n parent children)
      (scalar.switch.TransitionState.switch_tx_complete false l n parent children) := by
  unfold scalar.switch.TransitionState.switch_tx_complete
  walk

section
variable {parent : event.Event} {children c c' : alloc.vec.Vec event.Event} {m : Node} {g' l' k k' : State}

/-- **A completion at switch `n` does the same on the state of its worker.** -/
theorem switch_tx_complete_same (P : Part n g l) (free : g.spray = none) (at' : n.kind = .Switch)
    (serial : scalar.switch.TransitionState.switch_tx_complete false g n parent children = ok (.Ok (), g', c))
    (local' : scalar.switch.TransitionState.switch_tx_complete false l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (fun _ => False) (g, l) g' l' :=
  (switch_tx_complete_agree (P.twin free _ fun _ h => h.elim) rfl at' _ _ serial local' _ _ rfl rfl).symm

/-- **A completion at another switch keeps the part of `n`**, also when `n` received the packet already. -/
theorem switch_tx_complete_elsewhere (P : Part n g l) (Q : Part m g k) (free : g.spray = none) (apart : Apart m n) (at' : m.kind = .Switch)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (serial : scalar.switch.TransitionState.switch_tx_complete false g m parent children = ok (.Ok (), g', c))
    (local' : scalar.switch.TransitionState.switch_tx_complete false k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (switch_tx_complete_same Q free at' serial local').2.keeps P free apart share fun _ h => h.elim

end

end LocalProof
