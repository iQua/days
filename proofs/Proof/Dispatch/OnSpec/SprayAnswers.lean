import Proof.Dispatch.OnSpec.SprayEnters

/-! # What the arrival of a packet at a host must do to the sprayer

`arrival_hears` finds the congestion note in the call for a packet that tells of congestion. `arrival_copies` finds the copy of the choice in the
call for a data packet whose receiver replies. After the copy the call forgets no choice and makes no other copy, so the reply keeps its choice. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

variable {asks : Asks} {x y : scalar.TransitionState} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor}
  {value : U32} {old children : alloc.vec.Vec event.Event}

/-! ## Congestion -/

/-- **The host acts on the congestion that `packet` tells of.** This is the condition of the shipped code: a notification of DCQCN always counts, the CE mark
    of a TCP acknowledgment only if the flow uses DCTCP, a reply of selective recovery with `ce_echo` in a run that has such senders, and a plain
    feedback packet with the CE mark. -/
def ActsOn (x : scalar.TransitionState) (packet : image.PacketDescriptor) : Prop := match packet.kind with
  | .DcqcnCnp _ => True
  | .RoceSelectiveAck header => header.ce_echo = true ∧ x.has_selective_roce = true
  | .RoceSelectiveNack header => header.ce_echo = true ∧ x.has_selective_roce = true
  | .TcpAck _ => packet.ecn_marked = true ∧ ∃ flow, x.flow packet.flow = ok (.Ok flow) ∧ flow.dctcp = true
  | .Feedback => packet.ecn_marked = true
  | _ => False

theorem ActsOn.congested (h : ActsOn x packet) : Congested packet := by
  unfold ActsOn at h
  unfold Congested
  cases kind : packet.kind <;> rw [kind] at h <;> first | exact h.elim | trivial | exact h.1

/-- The call from `x` to `y` notes congestion once for the flow of `packet` on the path of `value`, from `z` to `w`. Before the note the sprayer does not
    change. -/
def Heard (now : U64) (asks : Asks) (packet : image.PacketDescriptor) (value : U32) (x y : scalar.TransitionState) : Prop :=
  ∃ z w, SprayRests x z ∧ z.spray_record_marked_feedback packet.flow now value = ok (.Ok (), w) ∧ SprayMoves now asks w y

theorem marked_note {r z w} (run : scalar.host.TransitionState.note_marked_choice true z packet parent = ok (r, w))
    (drawn : z.spray_packet_choice packet.id = ok (some value)) : z.spray_record_marked_feedback packet.flow parent.key.time_ns value = ok (r, w) := by
  unfold scalar.host.TransitionState.note_marked_choice at run
  rw [ite_eq_left rfl, drawn, bind_ok] at run
  exact run

/-- The rest of a call after its first step changes the sprayer by `SprayMoves`. -/
local macro "goes_on" w:ident : tactic => `(tactic| (
  have before : SprayMoves parent.key.time_ns asks $w $w := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk $w (parent.key.time_ns) asks))

theorem cnp_hears (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_dcqcn_cnp_arrival true x node parent packet = ok (.Ok (), y)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_dcqcn_cnp_arrival at run
  obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  refine ⟨x, w, ⟨rfl, rfl⟩, Moved.passed went ▸ marked_note first drawn, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2) _ run
  goes_on w

theorem ack_hears {header} (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value)) (mark : packet.ecn_marked = true)
    (run : scalar.host.TransitionState.host_tcp_ack_arrival true true x node parent packet header old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_tcp_ack_arrival at run
  rw [ite_eq_left rfl, ite_eq_left mark] at run
  obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  refine ⟨x, w, ⟨rfl, rfl⟩, Moved.passed went ▸ marked_note first drawn, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  goes_on w

theorem selective_hears (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_roce_selective_feedback_arrival true x node parent packet true old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  refine ⟨x, w, ⟨rfl, rfl⟩, Moved.passed went ▸ marked_note first drawn, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  goes_on w

/-- The packet is none of selective recovery. -/
def Common (packet : image.PacketDescriptor) : Prop := match packet.kind with
  | .RoceData _ | .RoceSelectiveAck _ | .RoceSelectiveNack _ => False
  | _ => True

/-- The handler of selective recovery does nothing with another packet. -/
theorem common_passes (common : Common packet) :
    scalar.host.TransitionState.host_remote_arrival_maybe_selective true x node parent packet old = ok (.Ok false, x, old) := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
  unfold Common at common
  split at common
  all_goals first
    | exact common.elim
    | (split <;> first | rfl | (exfalso; simp_all))

theorem marked_hears {b} (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (tells : (∃ header, header.ce_echo = true ∧ packet.kind = .RoceSelectiveAck header) ∨ ∃ header, header.ce_echo = true ∧ packet.kind = .RoceSelectiveNack header)
    (run : scalar.host.TransitionState.host_remote_arrival_maybe_selective true x node parent packet old = ok (.Ok b, y, children)) :
    b = true ∧ Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at run
  rcases tells with ⟨header, echo, kind⟩ | ⟨header, echo, kind⟩ <;>
  · rw [kind] at run
    dsimp only at run
    rw [echo] at run
    obtain ⟨⟨r, w, c⟩, first, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v =>
    cases Completion.same run
    exact ⟨rfl, selective_hears may drawn (Moved.passed went ▸ first)⟩

theorem profile_dctcp {n e : event.NodeId} {flow : event.FlowId} {b : Bool} (run : scalar.tcp.arrival_profile n e flow true = ok (.Ok b)) : b = true := by
  unfold scalar.tcp.arrival_profile at run
  obtain ⟨d, _, run⟩ := Completion.bound run
  obtain ⟨one, is, run⟩ := Completion.bound run
  obtain ⟨i, both, run⟩ := Completion.bound run
  cases Completion.same is
  cases Completion.same both
  split at run
  · rename_i zero
    exfalso
    have := congrArg (fun v : U64 => v.bv) zero
    simp only [UScalar.bv_or] at this
    exact absurd (BitVec.or_eq_zero_iff.mp this).2 (by decide)
  · obtain ⟨_, _, run⟩ := Completion.bound run
    split at run <;> cases Completion.same run
    rfl

/-- **The look at a selective packet passes a common packet**, and the state is the same. What follows starts with the flow of the packet. -/
theorem looked {rest : scalar.TransitionState → alloc.vec.Vec event.Event → Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event)}
    {a : core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event}
    {broken : _ → scalar.TransitionState → alloc.vec.Vec event.Event → Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event)}
    (common : Common packet)
    (run : (if x.has_selective_roce = true then
        Std.bind (scalar.host.TransitionState.host_remote_arrival_maybe_selective true x node parent packet old) (uncurry fun r => uncurry fun z c =>
          Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => match cf with
            | .Continue b => if b = true then ok (.Ok (), z, c) else rest z c
            | .Break residual => broken residual z c)
      else rest x old) = ok a) : rest x old = ok a := by
  split at run
  · rw [common_passes common, bind_ok] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases Completion.same went
    simpa using run
  · exact run

/-- A TCP acknowledgment reaches its handler. -/
theorem ack_arrives {HPCC : Bool} {header} (there : x.packet parent.payload = ok (.Ok packet)) (kind : packet.kind = .TcpAck header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true x node parent old = ok (.Ok (), y, children)) :
    ∃ f b, x.flow packet.flow = ok (.Ok f) ∧ scalar.tcp.arrival_profile node.id f.source f.id f.dctcp = ok (.Ok b) ∧
      scalar.host.TransitionState.host_tcp_ack_arrival true b x node parent packet header old = ok (.Ok (), y, children) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  simp only [kind] at run
  have run := looked (by unfold Common; rw [kind]; trivial) run
  obtain ⟨r, flowed, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  rw [Moved.passed went] at flowed
  dsimp only at run
  obtain ⟨r, profile, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  rw [Moved.passed went] at profile
  refine ⟨f, b, flowed, profile, ?_⟩
  cases b <;> simpa using run

/-- A notification of DCQCN reaches its handler. -/
theorem cnp_arrives {HPCC : Bool} {header} (there : x.packet parent.payload = ok (.Ok packet)) (kind : packet.kind = .DcqcnCnp header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true x node parent old = ok (.Ok (), y, children)) :
    scalar.host.TransitionState.host_dcqcn_cnp_arrival true x node parent packet = ok (.Ok (), y) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  simp only [kind] at run
  have run := looked (by unfold Common; rw [kind]; trivial) run
  obtain ⟨r, flowed, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  rw [Moved.passed went] at flowed
  dsimp only at run
  obtain ⟨r, _, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  obtain ⟨⟨r, w⟩, told, run⟩ := Completion.bound run
  cases Completion.same run
  exact told

/-- Plain feedback with the CE mark notes its choice. -/
theorem feedback_hears {HPCC : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (kind : packet.kind = .Feedback)
    (mark : packet.ecn_marked = true) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true x node parent old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  simp only [kind] at run
  have run := looked (by unfold Common; rw [kind]; trivial) run
  obtain ⟨r, flowed, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue f =>
  rw [Moved.passed went] at flowed
  dsimp only at run
  obtain ⟨⟨r, z⟩, plain, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  dsimp only at run
  obtain ⟨b, same', run⟩ := Completion.bound run
  cases Completion.same same'
  rw [ite_eq_left rfl, ite_eq_left mark] at run
  have rests := Moved.scalar.host.TransitionState.note_plain_same _ _ _ _ _ plain
  obtain ⟨⟨r, w⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  refine ⟨z, w, rests, Moved.passed went ▸ marked_note first ((Moved.scalar.host.TransitionState.choice_same rests.2 _).trans drawn), ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  goes_on w

/-- A reply of selective recovery with `ce_echo` notes its choice. -/
theorem echo_hears {HPCC : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (on : x.has_selective_roce = true)
    (tells : (∃ header, header.ce_echo = true ∧ packet.kind = .RoceSelectiveAck header) ∨ ∃ header, header.ce_echo = true ∧ packet.kind = .RoceSelectiveNack header)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true x node parent old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  dsimp only at run
  rw [ite_eq_left on] at run
  obtain ⟨⟨r, w, c⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue b =>
  rw [Moved.passed went] at first
  obtain ⟨rfl, heard⟩ := marked_hears may drawn tells first
  cases Completion.same run
  exact heard

/-- **The arrival of a packet that tells of congestion notes this congestion**, for the flow of the packet and the path of its choice. -/
theorem arrival_hears {HPCC : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (heeds : ActsOn x packet)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true x node parent old = ok (.Ok (), y, children)) :
    Heard parent.key.time_ns asks packet value x y := by
  unfold ActsOn at heeds
  cases kind : packet.kind <;> rw [kind] at heeds <;> try exact heeds.elim
  case RoceSelectiveAck header => exact echo_hears may there heeds.2 (.inl ⟨header, heeds.1, kind⟩) drawn run
  case RoceSelectiveNack header => exact echo_hears may there heeds.2 (.inr ⟨header, heeds.1, kind⟩) drawn run
  case DcqcnCnp header => exact cnp_hears may drawn (cnp_arrives there kind run)
  case Feedback => exact feedback_hears may there kind heeds drawn run
  case TcpAck header =>
    obtain ⟨mark, f', there', dctcp⟩ := heeds
    obtain ⟨f, b, flowed, profile, run⟩ := ack_arrives there kind run
    cases Completion.same (there'.symm.trans flowed)
    rw [dctcp] at profile
    cases profile_dctcp profile
    exact ack_hears may drawn mark run

/-- The same of the call of the dispatcher. -/
theorem dispatch_hears {HPCC : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (heeds : ActsOn x packet)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true false).dispatch_into x node .HostRemoteArrival parent old =
      ok (.Ok (), y, children)) : Heard parent.key.time_ns asks packet value x y := by
  change Std.bind _ _ = _ at run
  obtain ⟨_, _, run⟩ := Completion.bound run
  rw [ite_eq_right (by decide)] at run
  obtain ⟨⟨r, z, c, _⟩, run, eq⟩ := Completion.bound run
  cases Completion.same eq
  unfold scalar.TransitionState.dispatch_selected at run
  obtain ⟨probe, _, run⟩ := Completion.bound run
  dsimp only at run
  obtain ⟨⟨r', z', c'⟩, arrived, eq⟩ := Completion.bound run
  cases Completion.same eq
  obtain ⟨z, w, rests, rest⟩ := arrival_hears (x := { x with stage_probe := probe }) may there heeds drawn arrived
  exact ⟨z, w, .trans (y := { x with stage_probe := probe }) ⟨rfl, rfl⟩ rests, rest⟩

/-! ## The choice of a reply -/

/-- Nothing is permitted: no copy, no note and no drop. -/
def silent : Asks := ⟨fun _ _ => False, fun _ _ => False, False⟩

/-- **The receiver replies to `packet`.** A TCP receiver replies to each segment. A receiver of selective recovery and one of DCQCN reply if the shipped
    function of the receiver decides so in the state `x`. -/
inductive Replies (x : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.Event) (packet : image.PacketDescriptor) : Prop
  | tcp {header} (kind : packet.kind = .TcpData header)
  | selective {header state index back receiver receiver' put arrival} (kind : packet.kind = .RoceData header) (on : x.has_selective_roce = true)
      (test : scalar.host.TransitionState.has_selective_receiver x node packet.flow = ok (.Ok true))
      (host : x.host_parts_mut node = ok (.Ok (state, index), back))
      (serves : scalar.selective.find_receiver_mut state.roce_selective packet.flow = ok (some receiver, put))
      (arrives : scalar.selective.arrive receiver packet header = ok (.Ok arrival, receiver')) (wants : arrival.outcome.reply ≠ none)
  | dcqcn {position state back receivers receiver put count reply rest} (kind : packet.kind = .Data)
      (serves : scalar.host.TransitionState.dcqcn_receiver x node packet.flow = ok (.Ok (some position)))
      (host : x.host_state_mut node = ok (.Ok state, back)) (has : state.dcqcn_receivers = some receivers)
      (own : Slice.index_mut_usize receivers position = ok (receiver, put))
      (nodes : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count)
      (wants : scalar.dcqcn.notify node.id (core.result.Result.unwrap_or count core.num.U64.MAX) a packet receiver state.received_packets state.next_payload_seq
        state.sourced_packets state.in_service state.tx_ready_pending = ok (.Ok (some reply), rest))

/-- The call from `x` to `y` stores a reply to `packet` and gives it the choice `value`. After that it drops no choice and copies none. -/
def Copied (now : U64) (asks : Asks) (node : image.NodeDescriptor) (packet : image.PacketDescriptor) (value : U32) (x y : scalar.TransitionState) : Prop :=
  ∃ reply u z w, ReplyTo packet reply ∧ NextNumber x node reply.id ∧ SprayMoves now asks x u ∧
    u.insert_packet reply (some now) = ok (.Ok (), z) ∧ z.install_spray_choice reply.id value = ok w ∧ SprayMoves now silent w y

theorem reply_sent {reply ready} (run : scalar.host.TransitionState.send_reply true x node parent reply (some value) ready old = ok (.Ok (), y, children)) :
    ∃ z w, x.insert_packet reply (some parent.key.time_ns) = ok (.Ok (), z) ∧ z.install_spray_choice reply.id value = ok w ∧
      SprayMoves parent.key.time_ns silent w y := by
  unfold scalar.host.TransitionState.send_reply at run
  obtain ⟨⟨r, z⟩, insert, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨w, reply'⟩, both, run⟩ := Completion.bound run
  obtain ⟨w', copy, eq⟩ := Completion.bound both
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Completion.same eq)
  refine ⟨z, w', Moved.passed went ▸ insert, copy, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns silent w' a.2.1) _ run
  have before : SprayMoves parent.key.time_ns silent w' w' := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk w' (parent.key.time_ns) silent

theorem segment_copies {DCTCP : Bool} {header} (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_tcp_data_arrival true DCTCP x node parent packet header old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_tcp_data_arrival at run
  obtain ⟨echoed, read, run⟩ := Completion.bound run
  unfold scalar.host.TransitionState.echoed_choice at read
  rw [ite_eq_left rfl, drawn] at read
  cases Completion.same read
  dsimp only at run
  obtain ⟨count, many, run⟩ := Completion.bound run
  obtain ⟨nodes, is, run⟩ := Completion.bound run
  obtain ⟨causes, _, run⟩ := Completion.bound run
  obtain ⟨⟨r, back⟩, host, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  cases r with
  | Err => cases Completion.same run
  | Ok p =>
  obtain ⟨state, index⟩ := p
  dsimp only [uncurry] at run
  obtain ⟨⟨o, index1⟩, _, run⟩ := Completion.bound run
  cases o with
  | none => cases Completion.same run
  | some position =>
  dsimp only [uncurry] at run
  obtain ⟨⟨receiver, put⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨r, receiver1⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨⟨r, pt, pt1, index2, causes1⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v' =>
  dsimp only at run
  obtain ⟨⟨r, i1, i2, i3⟩, replies, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue reply =>
  obtain ⟨answers, number⟩ := tcp_answers _ replies _ (Moved.passed went)
  dsimp only at run
  obtain ⟨⟨ready, b⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may
    (Moved.scalar.TransitionState.host_parts_mut x parent.key.time_ns asks x node .refl _ host _) _ delivered
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨⟨r, s, c⟩, sent, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨z, w, insert, copy, after⟩ := reply_sent (Moved.passed went ▸ sent)
  exact ⟨reply, u, z, w, answers, .parts host many is number, moved, insert, copy,
    Moved.scalar.host.TransitionState.activate_causes w _ silent _ _ _ _ _ _ after rfl _ run⟩

theorem selective_copies {header state index back receiver receiver' put arrival} (may : asks.drop) (drawn : x.spray_packet_choice packet.id = ok (some value))
    (host : x.host_parts_mut node = ok (.Ok (state, index), back))
    (serves : scalar.selective.find_receiver_mut state.roce_selective packet.flow = ok (some receiver, put))
    (arrives : scalar.selective.arrive receiver packet header = ok (.Ok arrival, receiver')) (wants : arrival.outcome.reply ≠ none)
    (run : scalar.host.TransitionState.host_roce_selective_data_arrival true x node parent packet header old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_roce_selective_data_arrival at run
  obtain ⟨echoed, read, run⟩ := Completion.bound run
  unfold scalar.host.TransitionState.echoed_choice at read
  rw [ite_eq_left rfl, drawn] at read
  cases Completion.same read
  dsimp only at run
  obtain ⟨count, many, run⟩ := Completion.bound run
  obtain ⟨nodes, is, run⟩ := Completion.bound run
  obtain ⟨full, _, run⟩ := Completion.bound run
  obtain ⟨causes, _, run⟩ := Completion.bound run
  rw [host, bind_ok] at run
  dsimp only [uncurry] at run
  rw [serves, bind_ok] at run
  dsimp only [uncurry] at run
  rw [arrives, bind_ok] at run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain rfl : arrival = v := by have := Moved.passed went; cases this; rfl
  dsimp only at run
  obtain ⟨⟨r, pt, pt1, index2, causes1⟩, _, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v' =>
  dsimp only at run
  obtain ⟨⟨r, i1, i2, i3, b1⟩, answered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨feedback, ready, record⟩ := v
  dsimp only [uncurry] at run
  obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may
    (Moved.scalar.TransitionState.host_parts_mut x parent.key.time_ns asks x node .refl _ host _) _ delivered
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨u', recorded, run⟩ := Completion.bound run
  have moved : SprayMoves parent.key.time_ns asks x u' := by
    cases record with
    | none => cases Completion.same recorded; exact moved
    | some => obtain ⟨_, _, recorded⟩ := Completion.bound recorded; cases Completion.same recorded; exact moved.still rfl rfl
  cases feedback with
  | none => exact absurd (selective_silent _ answered _ _ (Moved.passed went)) wants
  | some feedback =>
  have number := selective_feedback _ answered _ _ _ (Moved.passed went)
  dsimp only at run
  obtain ⟨reply, made, run⟩ := Completion.bound run
  obtain ⟨answers, own⟩ := selective_answers _ made
  obtain ⟨⟨r, s, c⟩, sent, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨z, w, insert, copy, after⟩ := reply_sent (Moved.passed went ▸ sent)
  exact ⟨reply, u', z, w, answers, .parts host many is (own ▸ number), moved, insert, copy,
    Moved.scalar.host.TransitionState.activate_causes w _ silent _ _ _ _ _ _ after rfl _ run⟩

theorem notified_copies {position state back receivers receiver put count reply rest} (may : asks.drop)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (host : x.host_state_mut node = ok (.Ok state, back)) (has : state.dcqcn_receivers = some receivers)
    (own : Slice.index_mut_usize receivers position = ok (receiver, put))
    (nodes : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count)
    (wants : scalar.dcqcn.notify node.id (core.result.Result.unwrap_or count core.num.U64.MAX) parent packet receiver state.received_packets state.next_payload_seq
      state.sourced_packets state.in_service state.tx_ready_pending = ok (.Ok (some reply), rest))
    (run : scalar.host.TransitionState.host_dcqcn_data_arrival true x node parent packet position old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_dcqcn_data_arrival at run
  obtain ⟨echoed, read, run⟩ := Completion.bound run
  unfold scalar.host.TransitionState.echoed_choice at read
  rw [ite_eq_left rfl, drawn] at read
  cases Completion.same read
  dsimp only at run
  rw [nodes, bind_ok] at run
  obtain ⟨many, is, run⟩ := Completion.bound run
  cases Completion.same is
  rw [host, bind_ok] at run
  dsimp only [uncurry] at run
  rw [has] at run
  dsimp only at run
  rw [own, bind_ok] at run
  dsimp only [uncurry] at run
  rw [wants, bind_ok] at run
  obtain ⟨r1, r2, r3, r4, r5⟩ := rest
  obtain ⟨reply, ready⟩ := reply
  obtain ⟨answers, number⟩ := cnp_answers _ wants _ _ rfl
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  dsimp only at run
  obtain ⟨⟨r, u⟩, delivered, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  have moved := Moved.scalar.host.TransitionState.deliver x _ asks _ _ _ _ _ _ may
    (Moved.scalar.TransitionState.host_state_mut x parent.key.time_ns asks x node .refl _ host _) _ delivered
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨z, w, insert, copy, after⟩ := reply_sent run
  exact ⟨reply, u, z, w, answers, .state host nodes rfl number, moved, insert, copy, after⟩

/-- **The call for a data packet copies the choice of this packet to the reply.** -/
theorem arrival_copies {HPCC : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (replies : Replies x node parent packet)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC true x node parent old = ok (.Ok (), y, children)) :
    Copied parent.key.time_ns asks node packet value x y := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  rw [there, bind_ok] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases Completion.same went
  cases replies with
  | tcp kind =>
    simp only [kind] at run
    have run := looked (by unfold Common; rw [kind]; trivial) run
    obtain ⟨r, flowed, run⟩ := Completion.bound run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue f =>
    obtain ⟨r, profile, run⟩ := Completion.bound run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue b =>
    dsimp only at run
    split at run <;> exact segment_copies may drawn run
  | selective kind on test host serves arrives wants =>
    dsimp only at run
    rw [ite_eq_left on] at run
    obtain ⟨⟨r, w, c⟩, first, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue b =>
    rw [Moved.passed went] at first
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at first
    rw [kind] at first
    dsimp only at first
    obtain ⟨r, _, first⟩ := Completion.bound first
    obtain ⟨cf, _, first⟩ := Completion.bound first
    cases cf with
    | Break => obtain ⟨_, err, first⟩ := Completion.bound first; cases Completion.same first; exact absurd rfl (Moved.failed err)
    | Continue f =>
    dsimp only at first
    obtain ⟨ne, _, first⟩ := Completion.bound first
    split at first
    · cases Completion.same first
    rw [test, bind_ok] at first
    obtain ⟨cf, went, first⟩ := Completion.bound first
    cases cf with
    | Break => cases Completion.same went
    | Continue has =>
    cases Completion.same went
    dsimp only at first
    rw [ite_eq_left rfl] at first
    · obtain ⟨⟨r, w', c'⟩, arrived, first⟩ := Completion.bound first
      dsimp only [uncurry] at first
      obtain ⟨cf, went, first⟩ := Completion.bound first
      cases cf with
      | Break => obtain ⟨_, err, first⟩ := Completion.bound first; cases Completion.same first; exact absurd rfl (Moved.failed err)
      | Continue v =>
      rw [Moved.passed went] at arrived
      cases Completion.same first
      cases Completion.same run
      exact selective_copies may drawn host serves arrives wants arrived
  | dcqcn kind serves host has own nodes wants =>
    simp only [kind] at run
    have run := looked (by unfold Common; rw [kind]; trivial) run
    obtain ⟨r, flowed, run⟩ := Completion.bound run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue f =>
    dsimp only at run
    rw [serves, bind_ok] at run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases Completion.same went
    dsimp only at run
    obtain ⟨r, _, run⟩ := Completion.bound run
    obtain ⟨cf, went, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue v =>
    exact notified_copies may drawn host has own nodes wants run

/-- The probe of the stage scan is not read: a host is the same without it. -/
theorem state_probed {probe r back} (run : x.host_state_mut node = ok (r, back)) :
    ∃ back', scalar.TransitionState.host_state_mut { x with stage_probe := probe } node = ok (r, back') := by
  unfold scalar.TransitionState.host_state_mut at run ⊢
  obtain ⟨slot, found, run⟩ := Completion.bound run
  rw [show scalar.TransitionState.local_state_slot { x with stage_probe := probe } node = ok slot from found, bind_ok]
  cases slot with
  | Err => cases Completion.same run; exact ⟨_, rfl⟩
  | Ok slot =>
  obtain ⟨⟨o, put⟩, lent, run⟩ := Completion.bound run
  dsimp only
  rw [lent, bind_ok]
  cases o with
  | none => cases Completion.same run; exact ⟨_, rfl⟩
  | some => cases Completion.same run; exact ⟨_, rfl⟩

theorem parts_probed {probe r back} (run : x.host_parts_mut node = ok (r, back)) :
    ∃ back', scalar.TransitionState.host_parts_mut { x with stage_probe := probe } node = ok (r, back') := by
  unfold scalar.TransitionState.host_parts_mut at run ⊢
  obtain ⟨slot, found, run⟩ := Completion.bound run
  rw [show scalar.TransitionState.local_state_slot { x with stage_probe := probe } node = ok slot from found, bind_ok]
  cases slot with
  | Err => cases Completion.same run; exact ⟨_, rfl⟩
  | Ok slot =>
  obtain ⟨⟨o, put⟩, lent, run⟩ := Completion.bound run
  dsimp only
  rw [lent, bind_ok]
  cases o with
  | none => cases Completion.same run; exact ⟨_, rfl⟩
  | some e =>
  obtain ⟨state, reads⟩ := e
  obtain ⟨⟨⟨_, _, _, _⟩, _⟩, h1, run⟩ := Completion.bound run
  obtain ⟨⟨_, _⟩, h2, run⟩ := Completion.bound run
  obtain ⟨⟨_, _⟩, h3, run⟩ := Completion.bound run
  obtain ⟨⟨_, _⟩, h4, run⟩ := Completion.bound run
  obtain ⟨⟨_, _⟩, h5, run⟩ := Completion.bound run
  obtain ⟨⟨_, _⟩, h6, run⟩ := Completion.bound run
  obtain ⟨⟨_, _⟩, h7, run⟩ := Completion.bound run
  cases Completion.same run
  simp only [uncurry, h1, h2, h3, h4, h5, h6, h7, bind_ok]
  exact ⟨_, rfl⟩

/-- The same of the call of the dispatcher. -/
theorem dispatch_copies {HPCC : Bool} (may : asks.drop) (there : x.packet parent.payload = ok (.Ok packet)) (replies : Replies x node parent packet)
    (drawn : x.spray_packet_choice packet.id = ok (some value))
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true false).dispatch_into x node .HostRemoteArrival parent old =
      ok (.Ok (), y, children)) : Copied parent.key.time_ns asks node packet value x y := by
  change Std.bind _ _ = _ at run
  obtain ⟨_, _, run⟩ := Completion.bound run
  rw [ite_eq_right (by decide)] at run
  obtain ⟨⟨r, z, c, _⟩, run, eq⟩ := Completion.bound run
  cases Completion.same eq
  unfold scalar.TransitionState.dispatch_selected at run
  obtain ⟨probe, _, run⟩ := Completion.bound run
  dsimp only at run
  obtain ⟨⟨r', z', c'⟩, arrived, eq⟩ := Completion.bound run
  cases Completion.same eq
  have replies : Replies { x with stage_probe := probe } node parent packet := by
    cases replies with
    | tcp kind => exact .tcp kind
    | selective kind on test host serves arrives wants =>
      obtain ⟨_, host⟩ := parts_probed (probe := probe) host
      exact .selective kind on test host serves arrives wants
    | dcqcn kind serves host has own nodes wants =>
      obtain ⟨_, host⟩ := state_probed (probe := probe) host
      exact .dcqcn kind serves host has own nodes wants
  obtain ⟨reply, u, z, w, answers, number, moves, rest⟩ := arrival_copies (x := { x with stage_probe := probe }) may there replies drawn arrived
  obtain ⟨state, back, count, host, many, number⟩ := number
  obtain ⟨_, host⟩ := state_probed (probe := x.stage_probe) host
  refine ⟨reply, u, z, w, answers, ⟨state, _, count, host, many, number⟩, ?_, rest⟩
  exact .trans (z := { x with stage_probe := probe }) (.step .refl (.still rfl rfl)) moves

end DispatchProof.OnSpec
