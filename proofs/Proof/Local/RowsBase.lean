import Proof.Local.RowsReceivers

/-! # Packet, route and source operations with SACK replies in flight -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {S : Bool} {R : Owed} {g k : State}

@[agree] theorem finish_transmission {node : event.NodeId} {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.finish_transmission g node payload) (scalar.TransitionState.finish_transmission k node payload) := by
  unfold scalar.TransitionState.finish_transmission
  walk

@[agree] theorem finish_transmission_mode {node : event.NodeId} {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.finish_transmission_mode S g node payload) (scalar.TransitionState.finish_transmission_mode S k node payload) := by
  unfold scalar.TransitionState.finish_transmission_mode
  walk

@[agree] theorem insert_packet {packet : image.PacketDescriptor} {source_time_ns : Option Std.U64} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.insert_packet g packet source_time_ns) (scalar.TransitionState.insert_packet k packet source_time_ns) := by
  unfold scalar.TransitionState.insert_packet
  walk

@[agree] theorem mark_terminal {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.mark_terminal g payload) (scalar.TransitionState.mark_terminal k payload) := by
  unfold scalar.TransitionState.mark_terminal
  walk

@[agree] theorem mark_terminal_mode {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.mark_terminal_mode S g payload) (scalar.TransitionState.mark_terminal_mode S k payload) := by
  unfold scalar.TransitionState.mark_terminal_mode
  walk

@[agree] theorem source_packet {payload : event.PayloadId} {time_ns : Std.U64} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.source_packet g payload time_ns) (scalar.TransitionState.source_packet k payload time_ns) := by
  unfold scalar.TransitionState.source_packet
  walk

@[agree] theorem source_position {node : image.NodeDescriptor} {flow : event.FlowId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.source_position g node flow) (scalar.TransitionState.source_position k node flow) := by
  unfold scalar.TransitionState.source_position
  walk

@[agree] theorem start_transmission {node : event.NodeId} {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.start_transmission g node payload) (scalar.TransitionState.start_transmission k node payload) := by
  unfold scalar.TransitionState.start_transmission
  walk

@[agree] theorem host_plan_tcp_attempts {node : image.NodeDescriptor} {flow : event.FlowId} {now_ns : Std.U64} {request : scalar.tcp.Request} {retry : Option (Std.U64 × Std.U64)} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.plan_tcp_attempts g node flow now_ns request retry) (scalar.host.TransitionState.plan_tcp_attempts k node flow now_ns request retry) := by
  unfold scalar.host.TransitionState.plan_tcp_attempts
  walk

@[agree] theorem host_prepare_tcp_attempts {node : image.NodeDescriptor} {flow : event.FlowId} {now_ns : Std.U64} {request : scalar.tcp.Request} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.prepare_tcp_attempts g node flow now_ns request) (scalar.host.TransitionState.prepare_tcp_attempts k node flow now_ns request) := by
  unfold scalar.host.TransitionState.prepare_tcp_attempts
  walk

@[agree] theorem host_start_compute_stage {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {timer : scalar.stage.Timer} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.start_compute_stage g node parent flow timer) (scalar.host.TransitionState.start_compute_stage k node parent flow timer) := by
  unfold scalar.host.TransitionState.start_compute_stage
  walk

@[agree] theorem host_start_roce_stage {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.start_roce_stage g node parent flow) (scalar.host.TransitionState.start_roce_stage k node parent flow) := by
  unfold scalar.host.TransitionState.start_roce_stage
  walk

@[agree] theorem host_deliver {node : event.NodeId} {parent : event.Event} {packet : image.PacketDescriptor} {disposition : scalar.ArrivalDisposition} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.deliver S g node parent packet disposition) (scalar.host.TransitionState.deliver S k node parent packet disposition) := by
  unfold scalar.host.TransitionState.deliver
  walk

@[agree] theorem host_echoed_choice {payload : event.PayloadId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.host.TransitionState.echoed_choice S g payload) (scalar.host.TransitionState.echoed_choice S k payload) := by
  unfold scalar.host.TransitionState.echoed_choice
  walk

@[agree] theorem host_emit_from_host {origin : image.NodeDescriptor} {parent : event.Event} {emission : scalar.ChildEmission} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.emit_from_host g origin parent emission children) (scalar.host.TransitionState.emit_from_host k origin parent emission children) := by
  unfold scalar.host.TransitionState.emit_from_host
  walk

@[agree] theorem host_enqueue_source_packet {node : image.NodeDescriptor} {packet : image.PacketDescriptor} {source_time_ns : Std.U64} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.enqueue_source_packet g node packet source_time_ns) (scalar.host.TransitionState.enqueue_source_packet k node packet source_time_ns) := by
  unfold scalar.host.TransitionState.enqueue_source_packet
  walk

@[agree] theorem host_has_selective_receiver {node : image.NodeDescriptor} {flow : event.FlowId} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.host.TransitionState.has_selective_receiver g node flow) (scalar.host.TransitionState.has_selective_receiver k node flow) := by
  unfold scalar.host.TransitionState.has_selective_receiver
  walk

@[agree] theorem host_issue_tcp {node : image.NodeDescriptor} {parent : event.Event} {timer : Option image.TcpTimerState} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.issue_tcp g node parent timer children) (scalar.host.TransitionState.issue_tcp k node parent timer children) := by
  unfold scalar.host.TransitionState.issue_tcp
  walk

@[agree] theorem host_note_marked_choice {packet : image.PacketDescriptor} {parent : event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.note_marked_choice S g packet parent) (scalar.host.TransitionState.note_marked_choice S k packet parent) := by
  unfold scalar.host.TransitionState.note_marked_choice
  walk

@[agree] theorem host_note_source_feedback {node : image.NodeDescriptor} {packet : image.PacketDescriptor} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.note_source_feedback g node packet) (scalar.host.TransitionState.note_source_feedback k node packet) := by
  unfold scalar.host.TransitionState.note_source_feedback
  walk

@[agree] theorem host_note_plain_packet {node : image.NodeDescriptor} {flow : image.FlowDescriptor} {packet : image.PacketDescriptor} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.note_plain_packet g node flow packet) (scalar.host.TransitionState.note_plain_packet k node flow packet) := by
  unfold scalar.host.TransitionState.note_plain_packet
  walk

@[agree] theorem host_push_stage_progress {node : image.NodeDescriptor} {parent : event.Event} {cause : scalar.PendingCollectiveProgress} {ordinal : Std.U64} {activated : Bool} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.push_stage_progress g node parent cause ordinal activated) (scalar.host.TransitionState.push_stage_progress k node parent cause ordinal activated) := by
  unfold scalar.host.TransitionState.push_stage_progress
  walk

@[agree] theorem host_supersede {node : event.NodeId} {token : event.PayloadId} {deadline_ns : Option Std.U64} (O : Owing R g k) :
    Follow (Calls fun x y => Owing R x y) (scalar.host.TransitionState.supersede g node token deadline_ns) (scalar.host.TransitionState.supersede k node token deadline_ns) := by
  unfold scalar.host.TransitionState.supersede
  walk

@[agree] theorem host_tcp_initial {node : image.NodeDescriptor} {now_ns : Std.U64} {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {position : Std.Usize} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.tcp_initial g node now_ns packet header position) (scalar.host.TransitionState.tcp_initial k node now_ns packet header position) := by
  unfold scalar.host.TransitionState.tcp_initial
  walk

end LocalProof.Rows
