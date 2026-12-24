import Proof.Local.AheadLoops

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem finish_transmission_follow {node : event.NodeId} {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.finish_transmission g node payload) (scalar.TransitionState.finish_transmission k node payload) := by
  unfold scalar.TransitionState.finish_transmission
  walk

@[agree] theorem finish_transmission_mode_follow {node : event.NodeId} {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.finish_transmission_mode false g node payload) (scalar.TransitionState.finish_transmission_mode false k node payload) := by
  unfold scalar.TransitionState.finish_transmission_mode
  walk

@[agree] theorem flow_follow {id : event.FlowId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.flow g id) (scalar.TransitionState.flow k id) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem insert_packet_follow {packet : image.PacketDescriptor} {source_time_ns : Option Std.U64} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.insert_packet g packet source_time_ns) (scalar.TransitionState.insert_packet k packet source_time_ns) := by
  unfold scalar.TransitionState.insert_packet
  walk

@[agree] theorem link_follow {id : event.LinkId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.link g id) (scalar.TransitionState.link k id) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem route_target_follow {flow : image.FlowDescriptor} {kind : image.PacketKind} {next : Option event.LinkId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.route_target g flow kind next) (scalar.TransitionState.route_target k flow kind next) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem lp_behind_follow {flow : image.FlowDescriptor} {kind : image.PacketKind} {route : Slice event.LinkId} {position : Std.Usize} {egress : event.LinkId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.lp_behind g flow kind route position egress) (scalar.TransitionState.lp_behind k flow kind route position egress) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem mark_terminal_follow {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.mark_terminal g payload) (scalar.TransitionState.mark_terminal k payload) := by
  unfold scalar.TransitionState.mark_terminal
  walk

@[agree] theorem mark_terminal_mode_follow {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.mark_terminal_mode false g payload) (scalar.TransitionState.mark_terminal_mode false k payload) := by
  unfold scalar.TransitionState.mark_terminal_mode
  walk

@[agree] theorem next_lp_follow {flow : image.FlowDescriptor} {kind : image.PacketKind} {route : Slice event.LinkId} {egress : event.LinkId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.next_lp g flow kind route egress) (scalar.TransitionState.next_lp k flow kind route egress) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem node_follow {id : event.NodeId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.node g id) (scalar.TransitionState.node k id) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_follow {id : event.PayloadId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet g id) (scalar.TransitionState.packet k id) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_egress_link_follow {packet : image.PacketDescriptor} {node : event.NodeId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_egress_link g packet node) (scalar.TransitionState.packet_egress_link k packet node) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_remote_target_for_follow {packet : image.PacketDescriptor} {egress : event.LinkId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_remote_target_for g packet egress) (scalar.TransitionState.packet_remote_target_for k packet egress) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem packet_remote_target_for_mode_follow {packet : image.PacketDescriptor} {egress : event.LinkId} (A : Ahead W g k) :
    Follow (Calls Eq) (scalar.TransitionState.packet_remote_target_for_mode false g packet egress) (scalar.TransitionState.packet_remote_target_for_mode false k packet egress) := by
  obtain ⟨_, _, rfl, _⟩ := A.shape
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem set_source_time_follow {payload : event.PayloadId} {time_ns : Std.U64} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.set_source_time g payload time_ns) (scalar.TransitionState.set_source_time k payload time_ns) := by
  unfold scalar.TransitionState.set_source_time
  walk

@[agree] theorem source_packet_follow {payload : event.PayloadId} {time_ns : Std.U64} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.source_packet g payload time_ns) (scalar.TransitionState.source_packet k payload time_ns) := by
  unfold scalar.TransitionState.source_packet
  walk

@[agree] theorem source_position_follow {node : image.NodeDescriptor} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.source_position g node flow) (scalar.TransitionState.source_position k node flow) := by
  unfold scalar.TransitionState.source_position
  walk

@[agree] theorem start_transmission_follow {node : event.NodeId} {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.start_transmission g node payload) (scalar.TransitionState.start_transmission k node payload) := by
  unfold scalar.TransitionState.start_transmission
  walk

@[agree] theorem tick_owner_follow {node : image.NodeDescriptor} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.tick_owner g node flow) (scalar.TransitionState.tick_owner k node flow) := by
  unfold scalar.TransitionState.tick_owner
  walk

@[agree] theorem host_plan_tcp_attempts_follow {node : image.NodeDescriptor} {flow : event.FlowId} {now_ns : Std.U64} {request : scalar.tcp.Request} {retry : Option (Std.U64 × Std.U64)} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.plan_tcp_attempts g node flow now_ns request retry) (scalar.host.TransitionState.plan_tcp_attempts k node flow now_ns request retry) := by
  unfold scalar.host.TransitionState.plan_tcp_attempts
  walk

@[agree] theorem host_prepare_tcp_attempts_follow {node : image.NodeDescriptor} {flow : event.FlowId} {now_ns : Std.U64} {request : scalar.tcp.Request} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.prepare_tcp_attempts g node flow now_ns request) (scalar.host.TransitionState.prepare_tcp_attempts k node flow now_ns request) := by
  unfold scalar.host.TransitionState.prepare_tcp_attempts
  walk

@[agree] theorem host_start_compute_stage_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {timer : scalar.stage.Timer} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.start_compute_stage g node parent flow timer) (scalar.host.TransitionState.start_compute_stage k node parent flow timer) := by
  unfold scalar.host.TransitionState.start_compute_stage
  walk

@[agree] theorem host_start_roce_stage_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.start_roce_stage g node parent flow) (scalar.host.TransitionState.start_roce_stage k node parent flow) := by
  unfold scalar.host.TransitionState.start_roce_stage
  walk

@[agree] theorem host_activate_wrapped_stage_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.activate_wrapped_stage g node parent flow) (scalar.host.TransitionState.activate_wrapped_stage k node parent flow) := by
  unfold scalar.host.TransitionState.activate_wrapped_stage
  walk

@[agree] theorem host_dcqcn_receiver_follow {node : image.NodeDescriptor} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.host.TransitionState.dcqcn_receiver g node flow) (scalar.host.TransitionState.dcqcn_receiver k node flow) := by
  unfold scalar.host.TransitionState.dcqcn_receiver
  walk

@[agree] theorem host_deliver_follow {node : event.NodeId} {parent : event.Event} {packet : image.PacketDescriptor} {disposition : scalar.ArrivalDisposition} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.deliver false g node parent packet disposition) (scalar.host.TransitionState.deliver false k node parent packet disposition) := by
  unfold scalar.host.TransitionState.deliver
  walk

@[agree] theorem host_echoed_choice_follow {payload : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Calls Eq) (scalar.host.TransitionState.echoed_choice false g payload) (scalar.host.TransitionState.echoed_choice false k payload) := by
  unfold scalar.host.TransitionState.echoed_choice
  walk

@[agree] theorem host_emit_from_host_follow {origin : image.NodeDescriptor} {parent : event.Event} {emission : scalar.ChildEmission} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.emit_from_host g origin parent emission children) (scalar.host.TransitionState.emit_from_host k origin parent emission children) := by
  unfold scalar.host.TransitionState.emit_from_host
  walk

@[agree] theorem host_enqueue_source_packet_follow {node : image.NodeDescriptor} {packet : image.PacketDescriptor} {source_time_ns : Std.U64} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.enqueue_source_packet g node packet source_time_ns) (scalar.host.TransitionState.enqueue_source_packet k node packet source_time_ns) := by
  unfold scalar.host.TransitionState.enqueue_source_packet
  walk

@[agree] theorem host_has_selective_receiver_follow {node : image.NodeDescriptor} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.host.TransitionState.has_selective_receiver g node flow) (scalar.host.TransitionState.has_selective_receiver k node flow) := by
  unfold scalar.host.TransitionState.has_selective_receiver
  walk

@[agree] theorem host_has_selective_sender_follow {node : image.NodeDescriptor} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.host.TransitionState.has_selective_sender g node flow) (scalar.host.TransitionState.has_selective_sender k node flow) := by
  unfold scalar.host.TransitionState.has_selective_sender
  walk

@[agree] theorem host_issue_tcp_follow {node : image.NodeDescriptor} {parent : event.Event} {timer : Option image.TcpTimerState} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.issue_tcp g node parent timer children) (scalar.host.TransitionState.issue_tcp k node parent timer children) := by
  unfold scalar.host.TransitionState.issue_tcp
  walk

@[agree] theorem host_note_marked_choice_follow {packet : image.PacketDescriptor} {parent : event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.note_marked_choice false g packet parent) (scalar.host.TransitionState.note_marked_choice false k packet parent) := by
  unfold scalar.host.TransitionState.note_marked_choice
  walk

@[agree] theorem host_note_source_feedback_follow {node : image.NodeDescriptor} {packet : image.PacketDescriptor} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.note_source_feedback g node packet) (scalar.host.TransitionState.note_source_feedback k node packet) := by
  unfold scalar.host.TransitionState.note_source_feedback
  walk

@[agree] theorem host_note_plain_packet_follow {node : image.NodeDescriptor} {flow : image.FlowDescriptor} {packet : image.PacketDescriptor} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.note_plain_packet g node flow packet) (scalar.host.TransitionState.note_plain_packet k node flow packet) := by
  unfold scalar.host.TransitionState.note_plain_packet
  walk

@[agree] theorem host_push_stage_progress_follow {node : image.NodeDescriptor} {parent : event.Event} {cause : scalar.PendingCollectiveProgress} {ordinal : Std.U64} {activated : Bool} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.push_stage_progress g node parent cause ordinal activated) (scalar.host.TransitionState.push_stage_progress k node parent cause ordinal activated) := by
  unfold scalar.host.TransitionState.push_stage_progress
  walk

@[agree] theorem host_store_tick_follow {node : event.NodeId} {parent : event.Event} {packet : image.PacketDescriptor} {emitted : Bool} {terminal : Bool} {fresh : Option image.PacketDescriptor} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.store_tick false g node parent packet emitted terminal fresh) (scalar.host.TransitionState.store_tick false k node parent packet emitted terminal fresh) := by
  unfold scalar.host.TransitionState.store_tick
  walk

@[agree] theorem host_supersede_follow {node : event.NodeId} {token : event.PayloadId} {deadline_ns : Option Std.U64} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Calls fun x y => Beside W net x y) (scalar.host.TransitionState.supersede g node token deadline_ns) (scalar.host.TransitionState.supersede k node token deadline_ns) := by
  unfold scalar.host.TransitionState.supersede
  walk

@[agree] theorem host_tcp_initial_follow {node : image.NodeDescriptor} {now_ns : Std.U64} {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {position : Std.Usize} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.tcp_initial g node now_ns packet header position) (scalar.host.TransitionState.tcp_initial k node now_ns packet header position) := by
  unfold scalar.host.TransitionState.tcp_initial
  walk

end LocalProof
