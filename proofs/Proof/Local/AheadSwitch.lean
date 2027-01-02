import Proof.Local.PauseRequests
import Proof.Local.AheadBase

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem fifo_record_follow {kind : mechanism_trace.FifoTransitionKind} {key : event.EventKey} {node : event.NodeId} {queue_slot : Std.Usize} {queue : image.SwitchQueueState} {packet : image.PacketDescriptor} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.TransitionState.fifo_record g kind key node queue_slot queue packet) (scalar.TransitionState.fifo_record k kind key node queue_slot queue packet) := by
  unfold scalar.TransitionState.fifo_record
  walk

@[agree] theorem listed_class_follow {monitored : Bool} {packet : image.PacketDescriptor} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.TransitionState.listed_class g monitored packet) (scalar.TransitionState.listed_class k monitored packet) := by
  unfold scalar.TransitionState.listed_class
  walk

@[agree] theorem observe_service_start_follow {node : image.NodeDescriptor} {queue_slot : Std.Usize} {key : event.EventKey} {selected : image.PacketDescriptor} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.observe_service_start g node queue_slot key selected) (scalar.TransitionState.observe_service_start k node queue_slot key selected) := by
  unfold scalar.TransitionState.observe_service_start
  walk

@[agree] theorem packet_ingress_follow {flow : image.FlowDescriptor} {packet : image.PacketDescriptor} {node : event.NodeId} {egress : Option event.LinkId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.TransitionState.packet_ingress false g flow packet node egress) (scalar.TransitionState.packet_ingress false k flow packet node egress) := by
  unfold scalar.TransitionState.packet_ingress
  walk

@[agree] theorem packet_incoming_link_follow {packet : image.PacketDescriptor} {node : event.NodeId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_incoming_link g packet node) (scalar.TransitionState.packet_incoming_link k packet node) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_step_follow {packet : image.PacketDescriptor} {egress : event.LinkId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.TransitionState.packet_step false g packet egress) (scalar.TransitionState.packet_step false k packet egress) := by
  unfold scalar.TransitionState.packet_step
  walk

@[agree] theorem pfc_order_follow {state_slot : Std.Usize} {queue_slot : Std.Usize} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Calls Eq) (scalar.TransitionState.pfc_order g state_slot queue_slot) (scalar.TransitionState.pfc_order k state_slot queue_slot) := by
  unfold scalar.TransitionState.pfc_order
  walk

@[agree] theorem routed_port_follow {node : image.NodeDescriptor} {state_slot : Std.Usize} {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries fun a b => ∃ c, a = (state_slot, c) ∧ b = (state_slot, c)) (scalar.TransitionState.routed_port g node state_slot payload) (scalar.TransitionState.routed_port k node state_slot payload) := by
  unfold scalar.TransitionState.routed_port
  walk

@[agree] theorem switch_port_follow {node : image.NodeDescriptor} {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries fun a b => ∃ c, a = (home node, c) ∧ b = (home node, c)) (scalar.TransitionState.switch_port g node payload) (scalar.TransitionState.switch_port k node payload) := by
  unfold scalar.TransitionState.switch_port
  walk

@[agree] theorem switch_sp_insertion_position_follow {node : image.NodeDescriptor} {queue : image.SwitchQueueState} {priorities : Slice Std.U64} {incoming_flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.TransitionState.switch_sp_insertion_position g node queue priorities incoming_flow) (scalar.TransitionState.switch_sp_insertion_position k node queue priorities incoming_flow) := by
  unfold scalar.TransitionState.switch_sp_insertion_position
  walk

@[agree] theorem switch_arrival_place_follow {node : image.NodeDescriptor} {queue : image.SwitchQueueState} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.switch.TransitionState.arrival_place g node queue flow) (scalar.switch.TransitionState.arrival_place k node queue flow) := by
  unfold scalar.switch.TransitionState.arrival_place
  walk

@[agree] theorem switch_eligible_packets_follow {port : scalar.switch.SwitchPort} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.switch.TransitionState.eligible_packets true g port) (scalar.switch.TransitionState.eligible_packets true k port) := by
  unfold scalar.switch.TransitionState.eligible_packets
  walk

@[agree] theorem switch_emit_credit_return_follow {state_slot : Std.Usize} {parent : event.Event} {plan : Option scalar.CreditReturnPlan} {suffix : scalar.pfc.egress.Suffix} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.emit_credit_return g state_slot parent plan suffix children) (scalar.switch.TransitionState.emit_credit_return k state_slot parent plan suffix children) := by
  unfold scalar.switch.TransitionState.emit_credit_return
  walk

@[agree] theorem switch_observe_ramp_follow {parent : event.Event} {state_slot : Std.Usize} {queue_slot : Std.Usize} {queue_bytes : Std.U64} {packet : image.PacketDescriptor} {choice : Option scalar.QueueAdmissionAction} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Calls fun x y => Beside W net x y) (scalar.switch.TransitionState.observe_ramp g parent state_slot queue_slot queue_bytes packet choice) (scalar.switch.TransitionState.observe_ramp k parent state_slot queue_slot queue_bytes packet choice) := by
  unfold scalar.switch.TransitionState.observe_ramp
  walk

@[agree] theorem switch_observe_service_follow {node : image.NodeDescriptor} {parent : event.Event} {queue_slot : Std.Usize} {packet : image.PacketDescriptor} {pfc_transition : Option mechanism_trace.PfcThresholdTransitionRecord} {row : Option mechanism_trace.MechanismTransitionRecord} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.switch.TransitionState.observe_service g node parent queue_slot packet pfc_transition row) (scalar.switch.TransitionState.observe_service k node parent queue_slot packet pfc_transition row) := by
  unfold scalar.switch.TransitionState.observe_service
  walk

@[agree] theorem switch_pfc_first_eligible_follow {node : image.NodeDescriptor} {state_slot : Std.Usize} {queue_slot : Std.Usize} {queue : image.SwitchQueueState} {pfc : image.PfcQueueState} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.switch.TransitionState.pfc_first_eligible g node state_slot queue_slot queue pfc) (scalar.switch.TransitionState.pfc_first_eligible k node state_slot queue_slot queue pfc) := by
  unfold scalar.switch.TransitionState.pfc_first_eligible
  walk

@[agree] theorem requests_follow {a b : alloc.vec.Vec image.SwitchQueueState}
    {F l p} (rows : Queues F a b) :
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
      simp only [Option.map_some, PfcControl.queuePfc, thinControl]
      rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  exact fun v run _ => ⟨v, (pause_requests_eq eq l p).symm.trans run, rfl⟩

@[agree] theorem switch_publish_switch_children_follow {state_slot : Std.Usize} {parent : event.Event} {plan : Option scalar.PfcFramePlan} {suffix : scalar.pfc.egress.Suffix} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.publish_switch_children g state_slot parent plan suffix children) (scalar.switch.TransitionState.publish_switch_children k state_slot parent plan suffix children) := by
  unfold scalar.switch.TransitionState.publish_switch_children
  walk

@[agree] theorem switch_switch_credit_next_eligible_follow {node : image.NodeDescriptor} {queue : image.SwitchQueueState} {credit : image.CreditQueueState} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.switch.TransitionState.switch_credit_next_eligible g node queue credit) (scalar.switch.TransitionState.switch_credit_next_eligible k node queue credit) := by
  unfold scalar.switch.TransitionState.switch_credit_next_eligible
  walk

@[agree] theorem switch_switch_completion_follow {node : image.NodeDescriptor} {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.switch.TransitionState.switch_completion g node payload) (scalar.switch.TransitionState.switch_completion k node payload) := by
  unfold scalar.switch.TransitionState.switch_completion
  walk

@[agree] theorem switch_switch_credit_claim_and_emit_follow {node : image.NodeDescriptor} {parent : event.Event} {state_slot : Std.Usize} {queue_slot : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_credit_claim_and_emit g node parent state_slot queue_slot children) (scalar.switch.TransitionState.switch_credit_claim_and_emit k node parent state_slot queue_slot children) := by
  unfold scalar.switch.TransitionState.switch_credit_claim_and_emit
  walk

@[agree] theorem switch_switch_credit_return_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {header : image.CreditReturnHeader} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_credit_return_arrival g node parent header children) (scalar.switch.TransitionState.switch_credit_return_arrival k node parent header children) := by
  unfold scalar.switch.TransitionState.switch_credit_return_arrival
  walk

@[agree] theorem switch_switch_tx_complete_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_tx_complete false g node parent children) (scalar.switch.TransitionState.switch_tx_complete false k node parent children) := by
  unfold scalar.switch.TransitionState.switch_tx_complete
  walk

end LocalProof
