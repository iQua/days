import Proof.Local.HostPacing
import Proof.Local.HostReady

/-! # The handlers of a host in a run with HPCC

A run with HPCC has no sprayed flow and no pair with selective repeat; the validator refuses both. The host keeps the telemetry record of a packet
in its own state. So an arrival, a pacing timer and a timeout of an HPCC pair do the same on the state of the worker. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet} {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event}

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

@[agree] theorem hpcc_expire_agree (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Alongside n A o x y)
      (scalar.host.timeout.TransitionState.hpcc_expire g n parent children) (scalar.host.timeout.TransitionState.hpcc_expire l n parent children) := by
  unfold scalar.host.timeout.TransitionState.hpcc_expire
  have := @token_agree n A o
  walk

@[agree] theorem hpcc_timeout_agree (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.host_hpcc_timeout g n parent children) (scalar.host.timeout.TransitionState.host_hpcc_timeout l n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_hpcc_timeout
  walk

/-! ## The dispatchers -/

/-- The timer token of an HPCC pair. -/
def paces (k : image.PacketKind) : Bool := match k with | .HpccPacingTimer => true | _ => false

/-- A packet with a telemetry record. -/
def carries (k : image.PacketKind) : Bool := match k with | .HpccData _ | .HpccAck _ | .HpccNack _ => true | _ => false

/-- The handler for a packet of an HPCC pair. -/
def hears (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out := do
  let r ← scalar.TransitionState.flow x p.flow
  match r with
  | .Err e => ok (.Err e, x, children)
  | .Ok flow => match p.kind with
    | .HpccData header => ending flow.target flow n x children (scalar.host.TransitionState.host_hpcc_data_arrival x n parent p header children)
    | .HpccAck header => ending flow.source flow n x children (scalar.host.TransitionState.host_hpcc_feedback_arrival x n parent p header false children)
    | .HpccNack header => ending flow.source flow n x children (scalar.host.TransitionState.host_hpcc_feedback_arrival x n parent p header true children)
    | _ => ok (.Ok (), x, children)

theorem arrival_hpcc {x : State} (plain : x.has_selective_roce = false) : scalar.host.TransitionState.host_remote_arrival true S x n parent children = (do
    let r ← scalar.TransitionState.packet x parent.payload
    match r with
    | .Err e => ok (.Err e, x, children)
    | .Ok p => if carries p.kind then hears x n parent p children else arrive S x n parent p children) := by
  unfold scalar.host.TransitionState.host_remote_arrival
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨⟨id, flow, size, ecn, kind⟩⟩ | e := r
  swap
  · forms
  forms
  rw [plain]
  forms
  cases kind <;> simp only [carries, Bool.false_eq_true, ite_false, ite_true] <;> first | (unfold arrive plainly ending; peel) | (unfold hears ending; peel)

theorem pacing_hpcc (x : State) : scalar.host.TransitionState.host_pacing_timer true S false x n parent children = (do
    let r ← scalar.TransitionState.packet x parent.payload
    match r with
    | .Err e => ok (.Err e, x, children)
    | .Ok p =>
      if paces p.kind then scalar.host.TransitionState.host_hpcc_pacing_timer x n parent p children
      else if token p.kind then scalar.host.TransitionState.host_roce_pacing_timer true x n parent p children
      else tick S false x n parent p children) := by
  unfold scalar.host.TransitionState.host_pacing_timer
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨id, flow, size, ecn, kind⟩ | e := r
  · forms
    cases kind <;> simp only [paces, tick, token, notice] <;> forms <;> peel
  · forms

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

theorem hears_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (out : p.id.val ∉ waiting l) (on : false = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (hears g n parent p children) (hears l n parent p children) := by
  obtain ⟨id, flow, size, ecn, kind⟩ := p
  unfold hears ending
  cases kind <;> walk

/-- **A packet arrives at a host in a run with HPCC.** -/
theorem remote_arrival_hpcc (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l) (which : Chosen n g)
    (alone : g.has_selective_roce = false) (on : false = o.1.spray.isSome) (plain : Plain g l parent.payload) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_remote_arrival true false g n parent children) (scalar.host.TransitionState.host_remote_arrival true false l n parent children) := by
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
  dsimp only
  split
  · exact hears_agree T host mine' out' on
  · exact arrive_agree T host mine' here' out' key on nofun (key ▸ plain y here)

/-- **A pacing timer expires at a host in a run with HPCC.** The call owns the packet of the timer, unless it is the token of a pair. -/
theorem pacing_hpcc_agree (T : Twin n A o g l) (host : n.kind = .Host) (which : Chosen n g) (alone : g.has_selective_roce = false) (out : parent.payload.val ∉ waiting l)
    (on : false = o.1.spray.isSome)
    (mine : ∀ x, packets g parent.payload.val = some x → token x.descriptor.kind = false → paces x.descriptor.kind = false →
      A parent.payload.val ∧ A.first parent.payload.val ∧ picked g.spray parent.payload.val = none) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.dispatch_host_pacing_timer true false g n parent children) (scalar.host.TransitionState.dispatch_host_pacing_timer true false l n parent children) := by
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer
  rw [alone, T.alone which alone]
  simp only [Bool.false_eq_true, ite_false]
  rw [pacing_hpcc, pacing_hpcc]
  rintro ⟨_, _⟩ ⟨_, _⟩ one two
  obtain ⟨p | _, readG, one⟩ := bound one
  swap
  · cases same one; exact .left
  obtain ⟨p' | _, readL, two⟩ := bound two
  swap
  · cases same two; exact .right
  have near : Near p p' := token_agree T _ _ readG readL _ _ rfl rfl
  have kind : p'.kind = p.kind := by obtain ⟨_, rfl, _⟩ := near; rfl
  dsimp only at one two
  rw [kind] at two
  cases pace : paces p.kind <;> simp only [pace, Bool.false_eq_true, ite_false, ite_true] at one two
  swap
  · obtain ⟨_, rfl, _⟩ := near
    exact pair_timer_agree (K := 2#u8) (H := true) T host _ _ one two
  cases tok : token p.kind <;> simp only [tok, Bool.false_eq_true, ite_false, ite_true] at one two
  swap
  · obtain ⟨_, rfl, _⟩ := near
    exact pair_timer_agree (K := 0#u8) (H := true) T host _ _ one two
  refine tick_agree T host near (fun _ => ?_) out on _ _ one two
  obtain ⟨_, here, rfl⟩ := read T.store readG
  have ⟨own, first, bare⟩ := mine _ here tok pace
  have ⟨eq, key⟩ := arrived_agree T own _ _ readG readL _ _ rfl rfl
  exact ⟨eq, key, own, first, bare⟩

/-- If the serial engine has a packet of the kind `f` for the payload, the worker has a packet for it. Then both engines answer in the same way whether the packet is of this kind. -/
theorem kinds_agree {f : image.PacketKind → Bool} (T : Twin n A o g l) (known : ∀ x, packets g parent.payload.val = some x → f x.descriptor.kind = true → packets l parent.payload.val ≠ none) :
    Agree (fun a b => a.any (f ·.descriptor.kind) = b.any (f ·.descriptor.kind))
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy g.packets parent.payload)
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy l.packets parent.payload) := by
  intro a b one two
  cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ T.store _).symm.trans one)
  cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ T.lstore _).symm.trans two)
  clear one two
  have copy := (T.held parent.payload.val).copy
  simp only [packets, StoreProof.specOf, StoreProof.storeView_eq] at copy known
  generalize StoreProof.storeMap _ g.packets _ = a at *
  generalize StoreProof.storeMap _ l.packets _ = b at *
  rcases b with _ | b
  · rcases a with _ | a
    · rfl
    · have no : f a.descriptor.kind ≠ true := fun h => known _ rfl h rfl
      simpa using no
  · obtain ⟨_, h, C⟩ := copy _ rfl
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, eq, _⟩ := C.near
    have kind := congrArg image.PacketDescriptor.kind eq
    simp only [StoreProof.entryOf] at kind
    simp only [Option.any_some, kind]

/-- **A retransmission timer expires at a host in a run with HPCC.** `known`: the worker has the timer token of a pair if the serial engine has it. -/
theorem timeout_hpcc_agree (T : Twin n A o g l) (host : n.kind = .Host) (which : Chosen n g) (alone : g.has_selective_roce = false)
    (known : ∀ x, packets g parent.payload.val = some x → token x.descriptor.kind = true ∨ paces x.descriptor.kind = true → packets l parent.payload.val ≠ none) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout true false g n parent children)
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout true false l n parent children) := by
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout
  rw [alone, T.alone which alone]
  simp only [Bool.false_eq_true, ite_false]
  rw [timeout_hpcc, timeout_hpcc]
  refine Agree.call (fun a b x y => And.intro (kinds_agree T (fun x h is => known x h (.inr is)) a b x y) (kinds_agree T (fun x h is => known x h (.inl is)) a b x y)) ?_
  intro a b ⟨pace, tok⟩
  rw [pace, tok]
  walk

end LocalProof
