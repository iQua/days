import Proof.Local.AheadStage

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem host_activate_causes_follow {node : image.NodeDescriptor} {parent : event.Event} {causes : scalar.PendingCauses} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.activate_causes false g node parent causes children) (scalar.host.TransitionState.activate_causes false k node parent causes children) := by
  unfold scalar.host.TransitionState.activate_causes
  walk

@[agree] theorem host_dcqcn_tick_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {record : Option dcqcn.DcqcnTransitionRecord} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.dcqcn_tick g node parent packet position record children) (scalar.host.TransitionState.dcqcn_tick k node parent packet position record children) := by
  unfold scalar.host.TransitionState.dcqcn_tick
  walk

@[agree] theorem host_finish_compute_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {causes : scalar.PendingCauses} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.finish_compute g node parent flow causes) (scalar.host.TransitionState.finish_compute k node parent flow causes) := by
  unfold scalar.host.TransitionState.finish_compute
  walk

@[agree] theorem host_host_compute_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_compute_timer false g node parent flow children) (scalar.host.TransitionState.host_compute_timer false k node parent flow children) := by
  unfold scalar.host.TransitionState.host_compute_timer
  walk

@[agree] theorem host_host_dcqcn_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_dcqcn_pacing_timer false g node parent packet position children) (scalar.host.TransitionState.host_dcqcn_pacing_timer false k node parent packet position children) := by
  unfold scalar.host.TransitionState.host_dcqcn_pacing_timer
  walk

@[agree] theorem host_pair_go_back_n_follow {context : scalar.host.pair.Context} {generator : image.FlowGeneratorState} {next : Std.U64} {sourced : Std.U64} {rows : scalar.host.RoceRows} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ a0 a1 a2 l' a4, x = (a0, a1, a2, l', a4) ∧ y = (a0, a1, a2, thinLink F l', a4) ∧ Full F (linkRecords l')) (scalar.host.pair.go_back_n true context generator next sourced l rows) (scalar.host.pair.go_back_n true context generator next sourced (thinLink F l) rows) := by
  unfold scalar.host.pair.go_back_n
  walk

@[agree] theorem hpcc_gate_tick_follow {position : Std.Usize} {network : image.SimulationImage} {flow : event.FlowId} {generator : image.FlowGeneratorState} {sender : hpcc.HpccGenerator} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ a0 l', x = (a0, l') ∧ y = (a0, thinLink F l') ∧ Full F (linkRecords l')) (scalar.hpcc.gate_tick position network flow generator sender l) (scalar.hpcc.gate_tick position network flow generator sender (thinLink F l)) := by
  unfold scalar.hpcc.gate_tick
  walk

@[agree] theorem host_pair_hpcc_follow {context : scalar.host.pair.Context} {generator : image.FlowGeneratorState} {next : Std.U64} {sourced : Std.U64} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ a0 a1 a2 l', x = (a0, a1, a2, l') ∧ y = (a0, a1, a2, thinLink F l') ∧ Full F (linkRecords l')) (scalar.host.pair.hpcc context generator next sourced l) (scalar.host.pair.hpcc context generator next sourced (thinLink F l)) := by
  unfold scalar.host.pair.hpcc
  walk

@[agree] theorem selective_gate_tick_follow {parent : event.Event} {flow : event.FlowId} {position : Std.Usize} {generator : image.FlowGeneratorState} {sender : image.RoceGenerator} {selective : roce_selective.RoceSelectiveSenderState} {network : image.SimulationImage} {before : Option roce_selective.RoceSelectiveSenderView} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ a0 l', x = (a0, l') ∧ y = (a0, thinLink F l') ∧ Full F (linkRecords l')) (scalar.selective.gate_tick parent flow position generator sender selective l network before) (scalar.selective.gate_tick parent flow position generator sender selective (thinLink F l) network before) := by
  unfold scalar.selective.gate_tick
  walk

@[agree] theorem selective_tick_follow {generator : image.FlowGeneratorState} {sender : image.RoceGenerator} {selective : roce_selective.RoceSelectiveSenderState} {next : Std.U64} {sourced : Std.U64} {network : image.SimulationImage} {node : event.NodeId} {count : Std.U64} {parent : event.Event} {flow : event.FlowId} {position : Std.Usize} {before : Option roce_selective.RoceSelectiveSenderView} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ a0 a1 a2 a3 a4 l', x = (a0, a1, a2, a3, a4, l') ∧ y = (a0, a1, a2, a3, a4, thinLink F l') ∧ Full F (linkRecords l')) (scalar.selective.tick generator sender selective next sourced l network node count parent flow position before) (scalar.selective.tick generator sender selective next sourced (thinLink F l) network node count parent flow position before) := by
  unfold scalar.selective.tick
  walk

@[agree] theorem host_pair_selective_repeat_follow {context : scalar.host.pair.Context} {generator : image.FlowGeneratorState} {next : Std.U64} {sourced : Std.U64} {selective : Option roce_selective.HostSelectiveRoceState} {rows : scalar.host.RoceRows} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ a0 a1 a2 l' a4 a5, x = (a0, a1, a2, l', a4, a5) ∧ y = (a0, a1, a2, thinLink F l', a4, a5) ∧ Full F (linkRecords l')) (scalar.host.pair.selective_repeat context generator next sourced l selective rows) (scalar.host.pair.selective_repeat context generator next sourced (thinLink F l) selective rows) := by
  unfold scalar.host.pair.selective_repeat
  walk

@[agree] theorem host_pair_tick_follow {PAIR : Std.U8} {context : scalar.host.pair.Context} {generator : image.FlowGeneratorState} {next : Std.U64} {sourced : Std.U64} {selective : Option roce_selective.HostSelectiveRoceState} {rows : scalar.host.RoceRows} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ ∃ a0 a1 a2 l' a4 a5, x = (a0, a1, a2, l', a4, a5) ∧ y = (a0, a1, a2, thinLink F l', a4, a5) ∧ Full F (linkRecords l')) (scalar.host.pair.tick PAIR true context generator next sourced l selective rows) (scalar.host.pair.tick PAIR true context generator next sourced (thinLink F l) selective rows) := by
  unfold scalar.host.pair.tick
  walk

@[agree] theorem host_pair_pair_tick_follow {PAIR : Std.U8} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.pair.TransitionState.pair_tick PAIR true g node parent packet rows children) (scalar.host.pair.TransitionState.pair_tick PAIR true k node parent packet rows children) := by
  unfold scalar.host.pair.TransitionState.pair_tick
  walk

@[agree] theorem host_pair_host_pair_timer_follow {PAIR : Std.U8} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.pair.TransitionState.host_pair_timer PAIR true false g node parent packet children) (scalar.host.pair.TransitionState.host_pair_timer PAIR true false k node parent packet children) := by
  unfold scalar.host.pair.TransitionState.host_pair_timer
  walk

@[agree] theorem host_host_hpcc_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_hpcc_pacing_timer g node parent packet children) (scalar.host.TransitionState.host_hpcc_pacing_timer k node parent packet children) := by
  unfold scalar.host.TransitionState.host_hpcc_pacing_timer
  walk

@[agree] theorem host_finish_notify_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {causes : scalar.PendingCauses} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.finish_notify g node parent flow causes) (scalar.host.TransitionState.finish_notify k node parent flow causes) := by
  unfold scalar.host.TransitionState.finish_notify
  walk

@[agree] theorem host_host_notify_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_notify_timer false g node parent flow children) (scalar.host.TransitionState.host_notify_timer false k node parent flow children) := by
  unfold scalar.host.TransitionState.host_notify_timer
  walk

@[agree] theorem host_rate_tick_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.rate_tick g node parent packet position children) (scalar.host.TransitionState.rate_tick k node parent packet position children) := by
  unfold scalar.host.TransitionState.rate_tick
  walk

@[agree] theorem host_host_rate_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_rate_pacing_timer false g node parent packet position children) (scalar.host.TransitionState.host_rate_pacing_timer false k node parent packet position children) := by
  unfold scalar.host.TransitionState.host_rate_pacing_timer
  walk

@[agree] theorem host_host_roce_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_roce_pacing_timer true g node parent packet children) (scalar.host.TransitionState.host_roce_pacing_timer true k node parent packet children) := by
  unfold scalar.host.TransitionState.host_roce_pacing_timer
  walk

@[agree] theorem host_host_roce_selective_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_roce_selective_pacing_timer false g node parent packet children) (scalar.host.TransitionState.host_roce_selective_pacing_timer false k node parent packet children) := by
  unfold scalar.host.TransitionState.host_roce_selective_pacing_timer
  walk

@[agree] theorem host_host_roce_pacing_timer_dispatch_selective_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective false g node parent packet children) (scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective false k node parent packet children) := by
  unfold scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective
  walk

@[agree] theorem host_host_pacing_timer_follow {SELECTIVE : Bool} {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_pacing_timer true false SELECTIVE g node parent children) (scalar.host.TransitionState.host_pacing_timer true false SELECTIVE k node parent children) := by
  unfold scalar.host.TransitionState.host_pacing_timer
  walk

@[agree] theorem host_host_pacing_timer_selective_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_pacing_timer_selective false g node parent children) (scalar.host.TransitionState.host_pacing_timer_selective false k node parent children) := by
  unfold scalar.host.TransitionState.host_pacing_timer_selective
  walk

@[agree] theorem host_dispatch_host_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.dispatch_host_pacing_timer true false g node parent children) (scalar.host.TransitionState.dispatch_host_pacing_timer true false k node parent children) := by
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer
  walk

end LocalProof
