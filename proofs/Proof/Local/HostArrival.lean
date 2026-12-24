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
  apply Borrow.out (out := ‹_›) <;> first | assumption | rfl | exact ⟨_, rfl⟩ | exact ⟨_, rfl, by listed⟩))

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

/-- Both engines read the same packet, if it waits. -/
@[agree] theorem resident_same {ps ps' : Packets} {q} (alike : Waits ps ps' q) : Agree Eq (scalar.resident_packet ps q) (scalar.resident_packet ps' q) := by
  unfold scalar.resident_packet
  refine Agree.call alike ?_
  rintro _ _ ⟨x, y, rfl, rfl, same, -⟩
  have one : ∀ x : scalar.ResidentPacket, core.option.Option.map scalar.resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor (some x) () = ok (some x.descriptor) :=
    fun x => by simp [core.option.Option.map, scalar.resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once]
  rw [one, one, same]
  walk

/-- The class of it. -/
@[agree] theorem resident_class_same {ps ps' : Packets} {net q} (alike : Waits ps ps' q) : Agree Eq (scalar.resident_class net ps q) (scalar.resident_class net ps' q) := by
  unfold scalar.resident_class
  walk

section scan
variable {T : Type} {F : core.ops.function.Fn T event.PayloadId Fetch} {c c' : T} {left right : Slice event.PayloadId}

/-- The scan returns the same, errors included. -/
theorem scan_same (alike : ∀ p ∈ left.val ++ right.val, Agree Eq (F.call c p) (F.call c' p)) {paused} : Agree Eq (scalar.pfc.scan F left right paused c) (scalar.pfc.scan F left right paused c') := by
  have one : ∀ {part : Slice event.PayloadId} {base i}, (∀ p ∈ part.val, Agree Eq (F.call c p) (F.call c' p)) →
      Agree Eq (scalar.pfc.scan_slice_loop F part base paused c i) (scalar.pfc.scan_slice_loop F part base paused c' i) := fun {part base i} same => by
    refine scalar.pfc.scan_slice_loop.fixpoint_induct F part base paused c (fun f => ∀ i, Agree Eq (f i) _) Agree.loop₁ (fun f ih i => ?_) i
    rw [scalar.pfc.scan_slice_loop]
    walk; exact member_slice ‹_›
  unfold scalar.pfc.scan scalar.pfc.scan_slice
  have front := @one left; have back := @one right
  walk <;> simp_all

@[agree] theorem receive_host_agree {M P : Type} {G : core.ops.function.FnMut M Unit (Option Usize)}
    {K : core.ops.function.Fn P event.FlowId (core.result.Result U8 scalar.ExecutionError)} {port header stop gens pairs next prio}
    (alike : ∀ p ∈ left.val ++ right.val, Agree Eq (F.call c p) (F.call c' p)) :
    Agree (fun x y => x = y ∧ x.1.terminal = parent.payload) (scalar.pfc.resume.Port.receive_host F G K port parent header stop (left, right) c gens pairs next prio children)
      (scalar.pfc.resume.Port.receive_host F G K port parent header stop (left, right) c' gens pairs next prio children) := by
  unfold scalar.pfc.resume.Port.receive_host
  have := @scan_same _ F c c' left right alike
  walk
end scan

/-- The receipt names the frame that arrived. -/
theorem stored_terminal {S P : Type} {I : scalar.pfc.reception.Controllers S} {J : scalar.pfc.reception.Parked P} {step : scalar.pfc.resume.HostStep} {sets parked pending cursor r a b c d}
    (run : scalar.pfc.reception.HostStep.store I J step sets parked pending cursor = ok (r, a, b, c, d)) : r.terminal = step.terminal := by
  unfold scalar.pfc.reception.HostStep.store at run
  obtain ⟨_, _, run⟩ := bound run; obtain ⟨⟨_, _⟩, _, run⟩ := bound run; obtain ⟨⟨_, _⟩, _, run⟩ := bound run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl
  · cases same run; rfl

/-- Records are outside the relation. -/
@[agree] theorem append_agree {a b c : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} : Agree (fun _ _ => True) (alloc.vec.Vec.append alloc.alloc.Global a b) (alloc.vec.Vec.append alloc.alloc.Global c b) :=
  fun _ _ _ _ => trivial

@[agree] theorem receive_pause_agree {header s} (T : Twin n A o g l) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun a b x y => a = b ∧ (A a.terminal.val ∧ picked s a.terminal.val = none) ∧ Twin n A o x.1 y.1 ∧ x.1.spray = s ∧ a.terminal.val ∉ waiting y.1 ∧ x.2 = y.2) (scalar.host.TransitionState.receive_pause g n parent header children) (scalar.host.TransitionState.receive_pause l n parent header children) := by
  unfold scalar.host.TransitionState.receive_pause scalar.pfc.reception.host
  walk
  iterate 2 · rw [stored_terminal ‹_›]; simp_all
  · rw [stored_terminal ‹_›]; simp_all; stays
  · exact waits_queue T rfl rfl ‹_› _ (member_slices ‹_› ‹_›)

@[agree] theorem pause_arrival_agree {header s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_pfc_remote_arrival g n parent header children) (scalar.host.TransitionState.host_pfc_remote_arrival l n parent header children) := by
  unfold scalar.host.TransitionState.host_pfc_remote_arrival scalar.pfc.reception.Receipt.finish
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk; exact ‹_ ∉ waiting (_, _).1›

@[agree] theorem receive_credit_agree {header} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y) (scalar.host.TransitionState.receive_credit g n header) (scalar.host.TransitionState.receive_credit l n header) := by
  unfold scalar.host.TransitionState.receive_credit
  have := @resident_same
  walk
  exact waits_queue T rfl rfl ‹_› _ ‹_›

@[agree] theorem restart_parked_agree {ready positions records} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2) (scalar.host.TransitionState.restart_parked g n parent ready positions records children) (scalar.host.TransitionState.restart_parked l n parent ready positions records children) := by
  unfold scalar.host.TransitionState.restart_parked
  walk

@[agree] theorem credit_arrival_agree {header s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_credit_return_arrival g n parent header children) (scalar.host.TransitionState.host_credit_return_arrival l n parent header children) := by
  unfold scalar.host.TransitionState.host_credit_return_arrival
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk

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
