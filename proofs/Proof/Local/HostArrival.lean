import Proof.Local.TcpArrival

/-! # The other packets that arrive at a host

A CNP, data of DCQCN and RoCE, feedback of RoCE, a pause, a credit, the end of a stage, a packet without a
transport, and data and feedback of selective repeat. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet} {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-- A packet does not wait after a host with the same queue is stored. -/
macro "stays" : tactic => `(tactic| (
  apply Borrow.out (out := ‹_›) <;> first | assumption | rfl | exact ⟨_, rfl⟩ | exact ⟨_, rfl, by listed⟩ | exact ⟨rfl, by listed⟩))

@[agree] theorem cnp_arrival_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) (own : S = false ∨ owns o.1.image n p.flow = true) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.host.TransitionState.host_dcqcn_cnp_arrival S g n parent p) (scalar.host.TransitionState.host_dcqcn_cnp_arrival S l n parent p) := by
  unfold scalar.host.TransitionState.host_dcqcn_cnp_arrival
  have out : p.id.val ∉ (seats l.hosts 0).elim [] (·.1.queue.contents.map (·.val)) := out
  walk <;> first | assumption | stays

@[agree] theorem dcqcn_arrival_agree {position} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_dcqcn_data_arrival S g n parent p position children) (scalar.host.TransitionState.host_dcqcn_data_arrival S l n parent p position children) := by
  unfold scalar.host.TransitionState.host_dcqcn_data_arrival
  walk; stays

theorem roce_arrival_agree {header} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (out : p.id.val ∉ waiting l)
    (on : false = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_roce_data_arrival g n parent p header children) (scalar.host.TransitionState.host_roce_data_arrival l n parent p header children) := by
  unfold scalar.host.TransitionState.host_roce_data_arrival
  walk <;> first | listed | stays

/-- Both engines cancel the same timer. -/
@[agree] theorem supersede_agree {node payload t} (T : Twin n A o g l) : Agree (Twin n A o) (scalar.host.TransitionState.supersede g node payload t) (scalar.host.TransitionState.supersede l node payload t) := by
  unfold scalar.host.TransitionState.supersede
  cases t with
  | none => walk
  | some t =>
    exact Agree.call grew fun _ _ more => .ret (T.commit (Logged.refl T) more)

theorem roce_feedback_agree {header nack} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (out : p.id.val ∉ waiting l)
    (on : false = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_roce_feedback_arrival g n parent p header nack children) (scalar.host.TransitionState.host_roce_feedback_arrival l n parent p header nack children) := by
  unfold scalar.host.TransitionState.host_roce_feedback_arrival
  walk

@[agree] theorem pause_arrival_agree {header s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_pfc_remote_arrival g n parent header children) (scalar.host.TransitionState.host_pfc_remote_arrival l n parent header children) := by
  unfold scalar.host.TransitionState.host_pfc_remote_arrival scalar.pfc.reception.host
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk <;> stays

/-- The credits of a host are lent without its queue. -/
theorem lent_credit_queue {s : image.HostState} {u b} (run : image.HostState.credit_state_mut s = ok (u, b)) (v) : (b v).queue = s.queue := by
  cases s with
  | mk link waiting serving wake f1 f2 f3 f4 f5 f6 f7 pfc f8 f9 f10 f11 f12 =>
  rcases pfc with _ | ⟨a, b, _ | (_ | _ | _)⟩ <;> simp only [image.HostState.credit_state_mut, image.HostPfcState.credit_state_mut, bind_ok] at run <;> cases same run <;> rfl

@[agree] theorem credit_arrival_agree {header s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_credit_return_arrival g n parent header children) (scalar.host.TransitionState.host_credit_return_arrival l n parent header children) := by
  unfold scalar.host.TransitionState.host_credit_return_arrival
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk; exact lent_credit_queue ‹_› _

@[agree] theorem notify_arrival_agree {s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_notify_arrival S g n parent p children) (scalar.host.TransitionState.host_notify_arrival S l n parent p children) := by
  unfold scalar.host.TransitionState.host_notify_arrival
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk <;> first | listed | stays

theorem endpoint_eq {a b : event.NodeId} {f} (run : scalar.host.endpoint a b f = ok (.Ok ())) : a = b := by
  unfold scalar.host.endpoint at run
  simp only [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, bind_ok] at run
  split at run
  · exact of_decide_eq_true ‹_›
  · cases same run

@[agree] theorem source_feedback_agree {q} (T : Twin n A o g l) (out : q ∉ waiting l) :
    Agree (Step fun a b x y => a = b ∧ (a = true → owns o.1.image n p.flow = true) ∧ Twin n A o x y ∧ q ∉ waiting y ∧ y.packets = l.packets)
      (scalar.host.TransitionState.note_source_feedback g n p) (scalar.host.TransitionState.note_source_feedback l n p) := by
  unfold scalar.host.TransitionState.note_source_feedback
  walk <;> first | assumption | contradiction | stays | rfl

/-- `Q` holds if the flow of the packet starts at the host. So it holds for feedback without a transport. -/
@[agree] theorem plain_agree {flow q} {Q : Prop} (T : Twin n A o g l) (out : q ∉ waiting l) (start : n.id = flow.source → Q) (own : owns o.1.image n p.flow = true → Q) :
    Agree (Step fun a b x y => a = b ∧ (a = .Delivered ∨ a = .Feedback) ∧ Twin n A o x y ∧ q ∉ waiting y ∧ y.packets = l.packets ∧ (p.kind = .Feedback → Q))
      (scalar.host.TransitionState.note_plain_packet g n flow p) (scalar.host.TransitionState.note_plain_packet l n flow p) := by
  unfold scalar.host.TransitionState.note_plain_packet
  have back : p.kind = .Feedback → image.PacketKind.is_data p.kind = ok true → Q := fun h => by rw [h]; simp [image.PacketKind.is_data]
  walk <;> first | assumption | stays | rfl | exact back ‹_› ‹_› | exact start (endpoint_eq ‹_›) | exact own (‹_ → owns _ _ _ = _› rfl)

@[agree] theorem dcqcn_receiver_agree {flow} (T : Twin n A o g l) : Agree (Both Eq) (scalar.host.TransitionState.dcqcn_receiver g n flow) (scalar.host.TransitionState.dcqcn_receiver l n flow) := by
  unfold scalar.host.TransitionState.dcqcn_receiver
  walk

@[agree] theorem has_receiver_agree {flow} (T : Twin n A o g l) : Agree (Both Eq) (scalar.host.TransitionState.has_selective_receiver g n flow) (scalar.host.TransitionState.has_selective_receiver l n flow) := by
  unfold scalar.host.TransitionState.has_selective_receiver
  walk

@[agree] theorem selective_data_agree {header} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_roce_selective_data_arrival S g n parent p header children) (scalar.host.TransitionState.host_roce_selective_data_arrival S l n parent p header children) := by
  unfold scalar.host.TransitionState.host_roce_selective_data_arrival
  walk <;> first | listed | stays

@[agree] theorem selective_feedback_agree (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Alongside n A o x y) (scalar.host.TransitionState.selective_feedback g n parent p children) (scalar.host.TransitionState.selective_feedback l n parent p children) := by
  unfold scalar.host.TransitionState.selective_feedback
  walk

@[agree] theorem selective_arrival_agree {echo} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) (own : S = false ∨ owns o.1.image n p.flow = true) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_roce_selective_feedback_arrival S g n parent p echo children) (scalar.host.TransitionState.host_roce_selective_feedback_arrival S l n parent p echo children) := by
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival
  walk; exact out

end LocalProof
