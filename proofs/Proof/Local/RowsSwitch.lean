import Proof.Local.PauseRequests
import Proof.Local.RowsReady

/-! # Routing, scheduling and transmission completion at a switch -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {HPCC S : Bool} {R : Owed} {g k : State}

@[agree] theorem listed_class {monitored : Bool} {packet : image.PacketDescriptor} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.TransitionState.listed_class g monitored packet) (scalar.TransitionState.listed_class k monitored packet) := by
  unfold scalar.TransitionState.listed_class
  walk

@[agree] theorem observe_service_start {node : image.NodeDescriptor} {queue_slot : Std.Usize} {key : event.EventKey} {selected : image.PacketDescriptor} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.observe_service_start g node queue_slot key selected) (scalar.TransitionState.observe_service_start k node queue_slot key selected) := by
  unfold scalar.TransitionState.observe_service_start
  walk

@[agree] theorem packet_ingress {flow : image.FlowDescriptor} {packet : image.PacketDescriptor} {node : event.NodeId} {egress : Option event.LinkId} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.TransitionState.packet_ingress S g flow packet node egress) (scalar.TransitionState.packet_ingress S k flow packet node egress) := by
  unfold scalar.TransitionState.packet_ingress
  walk

@[agree] theorem packet_incoming_link {packet : image.PacketDescriptor} {node : event.NodeId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_incoming_link g packet node) (scalar.TransitionState.packet_incoming_link k packet node) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_step {packet : image.PacketDescriptor} {egress : event.LinkId} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.TransitionState.packet_step S g packet egress) (scalar.TransitionState.packet_step S k packet egress) := by
  unfold scalar.TransitionState.packet_step
  walk

@[agree] theorem pfc_order {state_slot : Std.Usize} {queue_slot : Std.Usize} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.pfc_order g state_slot queue_slot) (scalar.TransitionState.pfc_order k state_slot queue_slot) := by
  unfold scalar.TransitionState.pfc_order
  walk

@[agree] theorem routed_port {node : image.NodeDescriptor} {state_slot : Std.Usize} {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Tries fun a b => ∃ c, a = (state_slot, c) ∧ b = (state_slot, c)) (scalar.TransitionState.routed_port g node state_slot payload) (scalar.TransitionState.routed_port k node state_slot payload) := by
  unfold scalar.TransitionState.routed_port
  walk

@[agree] theorem switch_port {node : image.NodeDescriptor} {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Tries fun a b => ∃ c, a = (home node, c) ∧ b = (home node, c)) (scalar.TransitionState.switch_port g node payload) (scalar.TransitionState.switch_port k node payload) := by
  unfold scalar.TransitionState.switch_port
  walk

@[agree] theorem switch_sp_insertion_position {node : image.NodeDescriptor} {queue : image.SwitchQueueState} {ctrl : Option image.SwitchLinkControl} {priorities : Slice Std.U64} {incoming_flow : event.FlowId} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.TransitionState.switch_sp_insertion_position g node queue priorities incoming_flow) (scalar.TransitionState.switch_sp_insertion_position k node { queue with pfc := ctrl } priorities incoming_flow) := by
  unfold scalar.TransitionState.switch_sp_insertion_position
  walk

@[agree] theorem switch_arrival_place {node : image.NodeDescriptor} {queue : image.SwitchQueueState} {ctrl : Option image.SwitchLinkControl} {flow : event.FlowId} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.switch.TransitionState.arrival_place g node queue flow) (scalar.switch.TransitionState.arrival_place k node { queue with pfc := ctrl } flow) := by
  unfold scalar.switch.TransitionState.arrival_place
  walk

@[agree] theorem switch_eligible_packets {port : scalar.switch.SwitchPort} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.switch.TransitionState.eligible_packets HPCC g port) (scalar.switch.TransitionState.eligible_packets HPCC k port) := by
  unfold scalar.switch.TransitionState.eligible_packets
  walk

@[agree] theorem switch_emit_credit_return {state_slot : Std.Usize} {parent : event.Event} {plan : Option scalar.CreditReturnPlan} {suffix : scalar.pfc.egress.Suffix} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.switch.TransitionState.emit_credit_return g state_slot parent plan suffix children) (scalar.switch.TransitionState.emit_credit_return k state_slot parent plan suffix children) := by
  unfold scalar.switch.TransitionState.emit_credit_return
  walk

@[agree] theorem switch_observe_ramp {parent : event.Event} {state_slot : Std.Usize} {queue_slot : Std.Usize} {queue_bytes : Std.U64} {packet : image.PacketDescriptor} {choice : Option scalar.QueueAdmissionAction} (O : Owing R g k) :
    Follow (Calls fun x y => Owing R x y) (scalar.switch.TransitionState.observe_ramp g parent state_slot queue_slot queue_bytes packet choice) (scalar.switch.TransitionState.observe_ramp k parent state_slot queue_slot queue_bytes packet choice) := by
  unfold scalar.switch.TransitionState.observe_ramp
  walk

@[agree] theorem switch_observe_service {node : image.NodeDescriptor} {parent : event.Event} {queue_slot : Std.Usize} {packet : image.PacketDescriptor} {pfc_transition : Option mechanism_trace.PfcThresholdTransitionRecord} {row : Option mechanism_trace.MechanismTransitionRecord} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.switch.TransitionState.observe_service g node parent queue_slot packet pfc_transition row) (scalar.switch.TransitionState.observe_service k node parent queue_slot packet pfc_transition row) := by
  unfold scalar.switch.TransitionState.observe_service
  walk

@[agree] theorem switch_pfc_first_eligible {node : image.NodeDescriptor} {state_slot : Std.Usize} {queue_slot : Std.Usize} {queue : image.SwitchQueueState} {ctrl : Option image.SwitchLinkControl} {pfc : image.PfcQueueState} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.switch.TransitionState.pfc_first_eligible g node state_slot queue_slot queue pfc) (scalar.switch.TransitionState.pfc_first_eligible k node state_slot queue_slot { queue with pfc := ctrl } pfc) := by
  unfold scalar.switch.TransitionState.pfc_first_eligible
  walk

@[agree] theorem requests_follow {a b : alloc.vec.Vec image.SwitchQueueState}
    {F l p} (rows : FilterQueues F a b) :
    Follow (Calls Eq) (adaptive.pause_requests_loop a.deref l p 0#usize 0#usize)
      (adaptive.pause_requests_loop b.deref l p 0#usize 0#usize) := by
  have eq : a.val.map PfcControl.queuePfc = b.val.map PfcControl.queuePfc := by
    rw [rows.rows]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_mapIdx]
    cases h : a.val[i]? with
    | none => rfl
    | some q =>
      simp only [Option.map_some, PfcControl.queuePfc, filterLink, lessControl]
      cases i <;> rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  exact fun v run _ => ⟨v, (pause_requests_eq eq l p).symm.trans run, rfl⟩

@[agree] theorem switch_publish_switch_children {state_slot : Std.Usize} {parent : event.Event} {plan : Option scalar.PfcFramePlan} {suffix : scalar.pfc.egress.Suffix} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.switch.TransitionState.publish_switch_children g state_slot parent plan suffix children) (scalar.switch.TransitionState.publish_switch_children k state_slot parent plan suffix children) := by
  unfold scalar.switch.TransitionState.publish_switch_children
  walk

@[agree] theorem switch_credit_next_eligible {node : image.NodeDescriptor} {queue : image.SwitchQueueState} {ctrl : Option image.SwitchLinkControl} {credit : image.CreditQueueState} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.switch.TransitionState.switch_credit_next_eligible g node queue credit) (scalar.switch.TransitionState.switch_credit_next_eligible k node { queue with pfc := ctrl } credit) := by
  unfold scalar.switch.TransitionState.switch_credit_next_eligible
  walk

/-- Completion inspects the control constructor directly, including a combined port.
    Expose that constructor only when the two queue values differ. -/
theorem completion_queue {F v w} {c : Usize} (Q : FilterQueues F v w) :
    Follow (Calls fun x y => y = x ∨ ∃ q : image.SwitchQueueState, ∃ p t,
      x = { q with pfc := some (.Sack p) } ∧ y = { q with pfc := some (.Sack { p with live := t }) })
      (alloc.vec.Vec.index one v c) (alloc.vec.Vec.index one w c) := by
  intro q run _
  obtain ⟨_, step, rfl, _⟩ := queue Q _ run trivial
  refine ⟨_, step, ?_⟩
  have rel : Relinked q.pfc (filterLink F c.val q.pfc) := by
    unfold filterLink
    split
    · exact .less _ _
    · exact .inl rfl
  rcases rel with same | ⟨p, t, left, right⟩
  · left; rw [same]
  · right; exact ⟨q, p, t, by rw [← left], by rw [right]⟩

@[agree] theorem switch_completion {node : image.NodeDescriptor} {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.switch.TransitionState.switch_completion g node payload) (scalar.switch.TransitionState.switch_completion k node payload) := by
  unfold scalar.switch.TransitionState.switch_completion
  have := @completion_queue
  walk

@[agree] theorem switch_credit_claim_and_emit {node : image.NodeDescriptor} {parent : event.Event} {state_slot : Std.Usize} {queue_slot : Std.Usize} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.switch.TransitionState.switch_credit_claim_and_emit g node parent state_slot queue_slot children) (scalar.switch.TransitionState.switch_credit_claim_and_emit k node parent state_slot queue_slot children) := by
  unfold scalar.switch.TransitionState.switch_credit_claim_and_emit
  walk

@[agree] theorem switch_credit_return_arrival {node : image.NodeDescriptor} {parent : event.Event} {header : image.CreditReturnHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.switch.TransitionState.switch_credit_return_arrival g node parent header children) (scalar.switch.TransitionState.switch_credit_return_arrival k node parent header children) := by
  unfold scalar.switch.TransitionState.switch_credit_return_arrival
  walk

@[agree] theorem switch_tx_complete {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.switch.TransitionState.switch_tx_complete S g node parent children) (scalar.switch.TransitionState.switch_tx_complete S k node parent children) := by
  unfold scalar.switch.TransitionState.switch_tx_complete
  walk

end LocalProof.Rows
