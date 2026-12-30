import Proof.Local.SwitchPause

/-! # The end of a transmission at a switch

The handler `switch_tx_complete`, for every scheduler, with PFC and credits, without HPCC. The
lemmas of the arrival cover all but three of its functions. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (waitingPackets)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-- A header has the class of its packet. -/
@[agree] theorem pfc_class_agree {a b : Packet} (T : Twin n A o g l) (kin : Kin a b) :
    Agree (Both Eq) (scalar.TransitionState.packet_pfc_class g a) (scalar.TransitionState.packet_pfc_class l b) := by
  unfold scalar.TransitionState.packet_pfc_class
  have order := fun f => @priority_kin f a b kin
  rw [show a.flow = b.flow from kin.2.1.symm]
  walk

@[agree] theorem scan_class_agree {p : event.PayloadId} (T : Twin n A o g l) : Agree (Both Eq)
    (scalar.switch.TransitionState.pfc_first_eligible.closure_2.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError.call g p)
    (scalar.switch.TransitionState.pfc_first_eligible.closure_2.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError.call l p) := by
  unfold scalar.switch.TransitionState.pfc_first_eligible.closure_2.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError.call
  have found := @read_kin n A o g l p T
  walk

theorem flow_class_kin {a b : Packet} (T : Twin n A o g l) (kin : Kin a b) :
    Agree (Both Eq) (scalar.flow_class g.image a.flow a.kind) (scalar.flow_class l.image b.flow b.kind) := by
  unfold scalar.flow_class
  have order := fun f => @priority_kin f a b kin
  rw [show a.flow = b.flow from kin.2.1.symm]
  walk

/-- The packet at the head of a queue waits there. -/
theorem front_waits {u : image.SwitchQueueState} {p : event.PayloadId}
    (head : alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head u.queue = ok (some p)) : p ∈ waitingPackets u :=
  head_waits head

/-- The switch that the worker looks at is its own. -/
theorem slot_own (T : Twin n A o g l) (kind : n.kind = .Switch) : Agree (Both fun a b => a.1 = home n ∧ b.1 = 0#usize ∧ a.2 = b.2 ∧ vec l.switch_states 0 = some b.2)
    (scalar.TransitionState.switch_slot_and_state g n) (scalar.TransitionState.switch_slot_and_state l n) := by
  unfold scalar.TransitionState.switch_slot_and_state
  walk

@[agree] theorem first_eligible_agree {at' q queue pfc} (T : Twin n A o g l) (kind : n.kind = .Switch) :
    Agree (Both fun a b => a = b ∧ Stands queue.queue a.1) (scalar.switch.TransitionState.pfc_first_eligible g at' (home n) q queue pfc)
      (scalar.switch.TransitionState.pfc_first_eligible l at' 0#usize q queue pfc) := by
  have same : Agree (Both Eq) (scalar.switch.TransitionState.pfc_first_eligible g at' (home n) q queue pfc) (scalar.switch.TransitionState.pfc_first_eligible l at' 0#usize q queue pfc) := by
    unfold scalar.switch.TransitionState.pfc_first_eligible
    have found : ∀ p, Agree _ (scalar.resident_packet g.packets p) (scalar.resident_packet l.packets p) := fun p => @read_kin n A o g l p T
    have order := fun a b => @flow_class_kin n A o g l a b T
    walk
  intro _ _ x y a b ea eb
  refine ⟨same _ _ x y _ _ ea eb, fun j p h => ?_⟩
  obtain ⟨_, _⟩ := a
  cases h; subst ea
  exact eligible_place x

/-- The queue whose transmission ended, at the slot of either engine. -/
inductive Ended (n : Node) : scalar.switch.SwitchCompletion → scalar.switch.SwitchCompletion → Prop
  | mk {q r x k} : Ended n ⟨home n, q, r, x, k⟩ ⟨0#usize, q, r, x, k⟩

@[agree] theorem switch_completion_agree {p} (T : Twin n A o g l) (free : ∀ p, ¬A.busy p) (kind : n.kind = .Switch) :
    Agree (Both (Ended n))
      (scalar.switch.TransitionState.switch_completion g n p) (scalar.switch.TransitionState.switch_completion l n p) := by
  unfold scalar.switch.TransitionState.switch_completion
  have own := slot_own T kind
  have read := fun p i => @read_idle n A o g l p _ _ T rfl rfl i
  walk <;> first
    | exact Ended.mk
    | exact T.at_rest free (by assumption) (by assumption) (head_waits (by assumption))
    | exact T.at_rest free (by assumption) (by assumption) (front_waits (by assumption))
    | exact T.at_rest free (by assumption) (by assumption) (data_waits (by assumption))

@[agree] theorem switch_tx_complete_agree {S : Bool} {parent children} (T : Twin n A o g l) (free : ∀ p, ¬A.busy p) (single : SwitchArm.saved g.packets parent.payload.val ≠ 0#u32 → sent (packets g parent.payload.val) = 1) (over : A.ends parent.payload.val) (first : l.packets = o.2.packets) (kind : n.kind = .Switch) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_tx_complete S g n parent children)
      (scalar.switch.TransitionState.switch_tx_complete S l n parent children) := by
  unfold scalar.switch.TransitionState.switch_tx_complete
  walk; exact single ‹_›

section
variable {S : Bool} {parent : event.Event} {children c c' : alloc.vec.Vec event.Event} {m : Node} {g' l' k k' : State}

/-- **A completion at switch `n` does the same on the state of its worker.** -/
theorem switch_tx_complete_same (P : Part n g l) (on : S = g.spray.isSome) (at' : n.kind = .Switch)
    (single : SwitchArm.saved g.packets parent.payload.val ≠ 0#u32 → sent (packets g parent.payload.val) = 1)
    (serial : scalar.switch.TransitionState.switch_tx_complete S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.switch.TransitionState.switch_tx_complete S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (.finishes parent.payload) (g, l) g' l' :=
  (switch_tx_complete_agree (P.twin (.finishes _) fun _ h => h.elim) (fun _ h => h) single rfl rfl at' on _ _ serial local' _ _ rfl rfl).symm

/-- **A completion at another switch keeps the part of `n`**, also when `n` received the packet already. -/
theorem switch_tx_complete_elsewhere (P : Part n g l) (Q : Part m g k) (on : S = g.spray.isSome) (apart : Apart m n) (at' : m.kind = .Switch)
    (single : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → sent (packets g p) = 1) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (serial : scalar.switch.TransitionState.switch_tx_complete S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.switch.TransitionState.switch_tx_complete S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (switch_tx_complete_same Q on at' (single _) serial local').2.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) single

end

end LocalProof
