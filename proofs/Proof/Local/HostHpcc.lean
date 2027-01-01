import Proof.Local.HostPacing
import Proof.Local.HostReady

/-! # The handlers of a host in a run with HPCC

A run with HPCC has no sprayed flow and no pair with selective repeat; the validator refuses both. The host keeps the telemetry record of a packet
in its own state. So an arrival, a pacing timer and a timeout of an HPCC pair do the same on the state of the worker. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet} {S C : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-! ## The handlers of an HPCC pair -/

@[agree] theorem hpcc_arrival_agree {header} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (out : p.id.val ∉ waiting l) (on : false = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_hpcc_data_arrival g n parent p header children) (scalar.host.TransitionState.host_hpcc_data_arrival l n parent p header children) := by
  unfold scalar.host.TransitionState.host_hpcc_data_arrival
  walk <;> first | listed | stays

@[agree] theorem hpcc_reply_agree {header nack} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Alongside n A o x y)
      (scalar.host.TransitionState.hpcc_feedback g n parent p header nack children) (scalar.host.TransitionState.hpcc_feedback l n parent p header nack children) := by
  unfold scalar.host.TransitionState.hpcc_feedback
  walk

@[agree] theorem hpcc_feedback_agree {header nack} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (out : p.id.val ∉ waiting l) (on : false = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_hpcc_feedback_arrival g n parent p header nack children) (scalar.host.TransitionState.host_hpcc_feedback_arrival l n parent p header nack children) := by
  unfold scalar.host.TransitionState.host_hpcc_feedback_arrival
  walk

@[agree] theorem hpcc_expire_agree (T : Twin n A o g l) (token : Uncut g parent.payload) :
    Agree (Step fun a b x y => a = b ∧ Alongside n A o x y)
      (scalar.host.timeout.TransitionState.hpcc_expire g n parent children) (scalar.host.timeout.TransitionState.hpcc_expire l n parent children) := by
  unfold scalar.host.timeout.TransitionState.hpcc_expire
  have := @token_agree n A o
  walk

@[agree] theorem hpcc_timeout_agree (T : Twin n A o g l) (token : Uncut g parent.payload) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.host_hpcc_timeout g n parent children) (scalar.host.timeout.TransitionState.host_hpcc_timeout l n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_hpcc_timeout
  walk

/-! ## The dispatchers -/

/-- The timer token of an HPCC pair. -/
def paces (k : image.PacketKind) : Bool := match k with | .HpccPacingTimer => true | _ => false

theorem paces_token {k : image.PacketKind} (h : paces k = true) : token k = true := by cases k <;> first | rfl | cases h

/-- A packet with a telemetry record. -/
def carries (k : image.PacketKind) : Bool := match k with | .HpccData _ | .HpccAck _ | .HpccNack _ => true | _ => false

/-- The handler for a packet of an HPCC pair, or for any other packet. -/
def hears (SPRAY : Bool) (n : Node) (parent : event.Event) (p : Packet) (x : State) (flow : image.FlowDescriptor) (children : alloc.vec.Vec event.Event) : Result Out :=
  match p.kind with
    | .HpccData header => ending flow.target flow n x children (scalar.host.TransitionState.host_hpcc_data_arrival x n parent p header children)
    | .HpccAck header => ending flow.source flow n x children (scalar.host.TransitionState.host_hpcc_feedback_arrival x n parent p header false children)
    | .HpccNack header => ending flow.source flow n x children (scalar.host.TransitionState.host_hpcc_feedback_arrival x n parent p header true children)
    | _ => sorted SPRAY x n parent flow p children

theorem arrival_hpcc {x : State} (plain : x.has_selective_roce = false) : scalar.host.TransitionState.host_remote_arrival true S C x n parent children = (do
    let r ← scalar.TransitionState.packet x parent.payload
    match r with
    | .Err e => ok (.Err e, x, children)
    | .Ok p => sacked (hears S n parent p) S C x n parent p children) := by
  unfold scalar.host.TransitionState.host_remote_arrival
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨⟨id, flow, size, ecn, kind⟩⟩ | e := r
  swap
  · forms
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue _)) _ = _
  rw [bind_ok]
  change (if x.has_selective_roce = true then _ else _) = _
  rw [ite_eq_right (plain ▸ Bool.false_ne_true)]
  peels C hears sorted plainly ending

theorem timeout_hpcc (x : State) :
    scalar.host.timeout.TransitionState.host_retransmission_timeout true S false x n parent children = (do
      let r ← packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets parent.payload
      if r.any (paces ·.descriptor.kind) then scalar.host.timeout.TransitionState.host_hpcc_timeout x n parent children
      else if r.any (token ·.descriptor.kind) then scalar.host.timeout.TransitionState.host_roce_timeout x n parent children
      else scalar.host.timeout.TransitionState.host_tcp_timeout S x n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_retransmission_timeout
  congr 1; funext r
  rcases r with _ | ⟨⟨id, flow, size, ecn, kind⟩, t, m, d⟩
  · simp [core.option.Option.map]
  · cases kind <;> simp [core.option.Option.map, token, paces, scalar.host.timeout.TransitionState.host_retransmission_timeout.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ResidentPacketPacketKind.call_once]

/-- No host uses selective repeat, so the worker does not either. -/
theorem Twin.alone (T : Twin n A o g l) (which : Chosen n g) (alone : g.has_selective_roce = false) : l.has_selective_roce = false := by
  rw [T.selective]
  cases here : selects g.image n with
  | false => rfl
  | true => exact nomatch alone.symm.trans (which.flag here)

theorem hears_agree {w : image.FlowDescriptor} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l) (key : p.id = parent.payload)
    (on : false = o.1.spray.isSome) (bare : control p.kind = true → picked g.spray p.id.val = none) (look : scalar.TransitionState.flow g p.flow = ok (.Ok w)) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (hears false n parent p g w children) (hears false n parent p l w children) := by
  have usual := sorted_agree (children := children) T host mine here out key on nofun bare look
  obtain ⟨id, flow, size, ecn, kind⟩ := p
  unfold hears ending
  cases kind
  all_goals first | exact usual | (clear usual look bare; walk)

/-- **A packet arrives at a host in a run with HPCC.** -/
theorem remote_arrival_hpcc (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l) (which : Chosen n g)
    (alone : g.has_selective_roce = false) (on : false = o.1.spray.isSome) (plain : Plain g l parent.payload) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_remote_arrival true false C g n parent children) (scalar.host.TransitionState.host_remote_arrival true false C l n parent children) := by
  rw [arrival_hpcc alone, arrival_hpcc (T.alone which alone)]
  have found : Agree (fun a b => Both (fun a b => a = b ∧ a.id = parent.payload) a b ∧ scalar.TransitionState.packet l parent.payload = ok b)
      (scalar.TransitionState.packet g parent.payload) (scalar.TransitionState.packet l parent.payload) := fun a b one two => ⟨arrived_agree T mine a b one two, two⟩
  refine Agree.call found ?_
  rintro (p | e) (p' | e') ⟨alike, two⟩
  rotate_left
  · exact .right fun _ => .right
  · exact .left fun _ => .left
  · exact .left fun _ => .left
  obtain ⟨rfl, key⟩ := alike _ _ rfl rfl
  obtain ⟨y, here, rfl⟩ := read T.lstore two
  have mine' : A y.descriptor.id.val := key ▸ mine
  have out' : y.descriptor.id.val ∉ waiting l := key ▸ out
  have here' : packets l y.descriptor.id.val ≠ none := by rw [key]; exact fun gone => nomatch here.symm.trans gone
  exact sacked_agree T host mine' here' out' on fun _ look => hears_agree T host mine' here' out' key on (key ▸ plain y here) look

/-- If the serial engine has a packet of the kind `f` for the payload, the worker has a packet for it. Then both engines answer in the same way whether the packet is of this kind. -/
theorem kinds_agree {f : image.PacketKind → Bool} (T : Twin n A o g l) (blind : ∀ h h', f (.RoceTrimmed h) = f (.RoceData h')) (known : ∀ x, packets g parent.payload.val = some x → f x.descriptor.kind = true → packets l parent.payload.val ≠ none) :
    Agree (fun a b => a.any (f ·.descriptor.kind) = b.any (f ·.descriptor.kind) ∧
        (b.any (f ·.descriptor.kind) = true → ∀ x, packets g parent.payload.val = some x → f x.descriptor.kind = true))
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy g.packets parent.payload)
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy l.packets parent.payload) := by
  intro a b one two
  cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ T.store _).symm.trans one)
  cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ T.lstore _).symm.trans two)
  clear one two
  have copy := (T.held parent.payload.val).copy
  simp only [packets, StoreProof.specOf, StoreProof.storeView_eq] at copy known ⊢
  generalize StoreProof.storeMap _ g.packets _ = a at *
  generalize StoreProof.storeMap _ l.packets _ = b at *
  rcases b with _ | b
  · rcases a with _ | a
    · exact ⟨rfl, nofun⟩
    · have no : f a.descriptor.kind ≠ true := fun h => known _ rfl h rfl
      exact ⟨by simpa using no, nofun⟩
  · obtain ⟨_, h, C⟩ := copy _ rfl
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(C.kind blind).symm, fun is x here => by cases here; exact (C.kind blind).symm.trans is⟩

/-- **A retransmission timer expires at a host in a run with HPCC.** `known`: the worker has the timer token of a pair if the serial engine has it. -/
theorem timeout_hpcc_agree (T : Twin n A o g l) (host : n.kind = .Host) (which : Chosen n g) (alone : g.has_selective_roce = false)
    (known : ∀ x, packets g parent.payload.val = some x → token x.descriptor.kind = true → packets l parent.payload.val ≠ none) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout true false g n parent children)
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout true false l n parent children) := by
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout
  rw [alone, T.alone which alone]
  simp only [Bool.false_eq_true, ite_false]
  rw [timeout_hpcc, timeout_hpcc]
  refine Agree.call (fun a b x y => And.intro (kinds_agree T (fun _ _ => rfl) (fun x h is => known x h (paces_token is)) a b x y) (kinds_agree T (fun _ _ => rfl) (fun x h is => known x h is) a b x y)) ?_
  intro a b ⟨⟨pace, paced⟩, tok, tokened⟩
  rw [pace, tok]
  split
  · have token : Uncut g parent.payload := fun x here => token_plain (paces_token (paced ‹_› x here))
    walk
  split
  · have token : Uncut g parent.payload := fun x here => token_plain (tokened ‹_› x here)
    walk
  · walk

end LocalProof
