import Proof.Dispatch.HostTurn
import Proof.Dispatch.OnSpec.HostService
import Proof.Dispatch.OnSpec.PairSteps

/-! # The turn of a sender at the card of its host

If the card takes a sender, the sender builds its next packet, and the packet leaves at once. `SenderTurn` says that the
packet and the new state of the sender are those of its specification (`PairFrames`), that the next round of the card starts
behind the sender, that the credits of the link pay for the packet, and which timers the host sets. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}

/-- The two look-ups of the engine find the same record. -/
theorem looks_record {flow : event.FlowId} {found} (look : scalar.selective.find_sender sel flow = ok found) :
    recordFor sel flow = found := recordFor_of look

/-! ## The credits of the packet -/

private theorem swift_size {config : SwiftSpec.SenderConfig} {s : SwiftSpec.SenderState} {now : Nat} {x}
    (run : SwiftSpec.send config s now = .ok x) :
    x.2.1.bytes = SwiftSpec.packetSize config.mtuBytes config.totalBytes s.nextPsn := by
  unfold SwiftSpec.send at run
  dsimp only at run
  split_ifs at run <;> cases run <;> rfl

/-- **The packet that a sender builds is the one that the card has priced.** So the credits pay for all of it. -/
theorem PairFrames.fits {c : scalar.host.pair.Context} {link : image.LinkDescriptor} {next sourced : U64} {o : Shipment}
    {credit : image.CreditEgressState} (stands : PairStands sel g)
    (does : PairFrames c link sel next sourced g o) (enough : (needs credit g sel).any (· ≤ credit.available_credits.val) = true) :
    o.packet.size_bytes.val ≤ credit.available_credits.val * credit.unit_bytes.val := by
  obtain ⟨n, priced, enough⟩ : ∃ n : U64, scalar.credit.next_units 0#u64 credit g sel = ok (.Ok n) ∧ n.val ≤ credit.available_credits.val := by
    unfold needs at enough
    split at enough
    · next n is => exact ⟨n, Result.match.isOk.mp is, by simpa using enough⟩
    · simp at enough
  obtain ⟨found, look⟩ := record_search_ends sel g.flow
  have record := looks_record look
  cases does with
  | @goBackN r _ _ _ packet kind none' _ step =>
    obtain rfl := record.symm.trans none'
    have price := (CreditProof.go_back_n_price kind look priced).fits enough
    have size : packet.bytes.val = CreditSpec.nextBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val r.next_psn.val :=
      congrArg (·.2.bytes) step.step
    rw [show o.packet = _ from step.data]
    exact size.trans_le price
  | @selective r s _ _ _ _ packet kind some' _ step plain =>
    obtain rfl := record.symm.trans some'
    obtain ⟨ordinal, finds, price⟩ := CreditProof.selective_price kind look priced
    have price := price.fits enough
    cases stands with
    | goBackN no => cases some'.symm.trans no
    | hpcc h => cases kind.symm.trans h.kind
    | swift h => cases kind.symm.trans h.kind
    | nscc _ _ control => cases control.symm.trans plain
    | selective is _ h =>
      cases kind.symm.trans h.kind
      cases some'.symm.trans is
      obtain ⟨ordinal', finds', value⟩ := SelectiveProof.next_ordinal_refines (ackSize := LeanGuard.Days.RoceSelective.minAckSizeBytes) h.inv h.cursor
      cases same (finds.symm.trans finds')
      have sent := step.step
      unfold LeanGuard.Days.RoceSelective.onFrame LeanGuard.Days.RoceSelective.send at sent
      rw [← value] at sent
      cases ordinal with
      | none => simp at sent
      | some k =>
        have size : packet.bytes.val = CreditSpec.nextBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val (k.val * r.pacer.mtu_bytes.val) := by
          have := congrArg (Option.map (·.2.1.bytes)) sent
          simp only [Option.map_some, Option.some.injEq] at this
          rw [show packet.bytes.val = (RoceProof.emission packet).bytes from rfl, ← this]
          split_ifs <;> rfl
        rw [show o.packet = _ from step.data]
        exact size.trans_le price
  | nscc kind some' _ _ call =>
    obtain rfl := record.symm.trans some'
    obtain ⟨ordinal, finds, price⟩ := CreditProof.selective_price kind look priced
    obtain ⟨packet, ord, made, chosen, _, sized⟩ := Sizes.selective_frame call
    cases same (finds.symm.trans chosen)
    have size : o.packet.size_bytes = packet.bytes :=
      congrArg (·.size_bytes) (same made).symm
    rw [size, Sizes.ordinal_size sized]
    exact price.fits enough
  | @hpcc q kind _ step =>
    obtain ⟨_, _, packet, wire, step⟩ := step []
    have wire' : q.pacer.mtu_bytes.val + q.int_wire_bytes.val ≤ U64.max := by
      cases stands with
      | hpcc h => cases kind.symm.trans h.kind; have := h.flow.wire; rw [U64.max_eq]; exact this
      | goBackN _ h => cases kind.symm.trans h.kind
      | selective _ _ h => cases kind.symm.trans h.kind
      | nscc k => cases kind.symm.trans k
      | swift h => cases kind.symm.trans h.kind
    have more : q.next_psn.val < q.pacer.total_bytes.val := by
      have filled : 0 < HpccSpec.packetPayloadBytes q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val :=
        Nat.lt_of_lt_of_eq step.filled (congrArg (·.2.bytes) step.step)
      unfold HpccSpec.packetPayloadBytes at filled
      omega
    have price := (CreditProof.hpcc_price kind more wire' priced).fits enough
    obtain ⟨_, _, data⟩ := step.data
    have size : wire.val = CreditSpec.nextBytes q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val + q.int_wire_bytes.val :=
      congrArg (·.2.wire) step.step
    rw [show o.packet = _ from data]
    exact size.trans_le price
  | @swift q _ _ packet kind _ step =>
    have price := (CreditProof.swift_price kind priced).fits enough
    have size : packet.bytes.val = CreditSpec.nextBytes q.mtu_bytes.val q.total_bytes.val q.next_psn.val := by
      have sent := step.step
      unfold SwiftSpec.onFrame at sent
      cases run : SwiftSpec.send (SwiftProof.senderConfigOf q) (SwiftProof.senderOf g q) c.parent.key.time_ns.val with
      | error => rw [run] at sent; cases sent
      | ok x =>
        rw [run] at sent
        have same' := congrArg (·.2.1.bytes) (Except.ok.inj sent)
        exact same'.symm.trans (swift_size run)
    rw [show o.packet = _ from step.data]
    exact size.trans_le price

  | falcon kind => simp [scalar.credit.next_units, kind] at priced

/-! ## The row -/

/-- **A sender gets its turn only while no control packet can go.** The card asks the queue for a control packet first. -/
theorem no_control {net : image.SimulationImage} {s : image.HostState} {seen : List Seen} {p : Nat}
    (taken : takes net s seen = some (.sender p)) : frontOf seen (firstOf net s.pfc seen) ≠ some .control := by
  unfold takes at taken
  intro ahead
  have chosen := (CardSpec.Card.sends_eq_some.mp taken).1
  rw [ahead, CardSpec.Card.control_first] at chosen
  cases chosen

/-- A sender that the card takes waits there, so it has a packet to send now. -/
theorem taken_waits {net : image.SimulationImage} {s : image.HostState} {seen : List Seen} {p : Nat}
    (seats : Attended net s.generators.val (waitingOf s.pfc)) (taken : takes net s seen = some (.sender p))
    (at' : s.generators.val[p]? = some g) : scalar.card.waits g = ok true := by
  have ahead := no_control taken
  unfold takes at taken
  have chosen := (CardSpec.Card.sends_eq_some.mp taken).1
  have mem := (CardSpec.Card.first_eq_some.mp (CardSpec.Card.choose_eq_some ahead chosen)).1
  rcases CardSpec.Card.mem_ready.mp mem with ⟨k, _, inside⟩ | ⟨_, last⟩
  · cases port : s.pfc with
    | none => simp [cardOf, port] at inside
    | some link =>
      rw [port] at seats inside
      obtain ⟨g', there, waits, _⟩ := (seats.2 k _).mp (by simpa [cardOf, card] using inside)
      obtain rfl := Option.some.inj (at'.symm.trans there)
      exact waits
  · exact absurd (List.getElem?_eq_some_iff.mp at').1 (Nat.not_lt.mpr (le_of_eq last.symm))

variable {HeapT M A Y : Type}

/-- **The turn of the sender `g` at `place`**: the card takes it, and its next packet `o.packet` leaves on `hop` for `target`. -/
structure SenderTurn (r : Setting HeapT M A Y) (write : U64 → image.PacketDescriptor → image.PacketDescriptor) (a : Raw) (seq : U64)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) (place : Usize) (class' : U8) (link : image.LinkDescriptor)
    (g : image.FlowGeneratorState) (count : U64) (token : event.PayloadId) (o : Shipment) (port : Option image.HostPfcState)
    (hop : TimeProof.Hop) (target : U64) : Prop where
  ready : a.kind = .TxReady
  taken : takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting = some (.sender place.val)
  sender : input.privateState.rest.state.generators.val[place.val]? = some g
  /-- The class of its data, and the number of the LPs. -/
  priority : scalar.image_flow_priority input.privateState.rest.net g.flow = ok (.Ok class')
  counted : ControlFrame.nodes input.privateState.rest.net = some count
  owned : scalar.card.token g = ok (some token)
  egress : linkOf input.privateState.rest.net input.privateState.rest.state.egress_link = some link
  /-- The packet and the sender after it are those of the specification. -/
  frame : PairFrames (asking input.privateState.rest.net count a.target a g.flow class' false) link input.privateState.rest.state.roce_selective
    input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets g o
  issued : o.next.val = input.privateState.rest.state.next_payload_seq.val + 1
  /-- The next round starts behind the sender. The packet pays its credits. -/
  link' : LinkStep input.privateState.rest.net (input.privateState.rest.state.generators.val.set place.val o.new.generator)
    (some (place.val + 1)) (some o.packet.size_bytes.val) input.privateState.rest.state.pfc (billed (some (some a.key.time_ns.val, o.packet)) port)
  /-- The path of the packet. -/
  path : pathVia input.privateState.rest.net (pathsOf r.values.chosen o.packet.id) input.privateState.rest.state.egress_link o.packet =
    some (hop, target)
  /-- The host is idle, and the packet is in service after the step. No packet of the queue moves. -/
  state : input.committedService = [] ∧ res.nextState = ⟨{ input.privateState with
      rest := input.privateState.rest.sends a.key.time_ns place o port, wake := false
      cursor := seq.val + (asks a.target token o.new.tick o.new.deadline).length + 2
      serving := [some (some a.key.time_ns.val, write a.key.time_ns o.packet)] },
    input.serviceQueue, [o.packet.id.val], input.marked⟩
  /-- The host sets the tick and the timeout of the sender, and sends the packet. -/
  children : ∃ mid due dest next : U64,
    let service : ServiceProof.Service := ⟨a, hop, o.packet.id, target, o.packet.size_bytes, mid, 0, false⟩
    due.val = a.key.time_ns.val + serializationTimeNs o.packet.size_bytes.val hop.rate_bps.val ∧
    dest.val = due.val + hop.propagation_ns.val ∧
    res.children = emits a seq.val (asks a.target token o.new.tick o.new.deadline) ++ (servicePair service due dest next).map Recorded.wire
  superseded : res.supersededTimer = o.superseded.map (fun t => ⟨.roce token.val, t.val⟩)
  /-- The exact call on the endpoint tables, including the Falcon sender. -/
  builds : HostArm.Frames (asking input.privateState.rest.net count a.target a g.flow class' false) link
    input.privateState.rest.state.roce_selective input.privateState.rest.state.swift_receivers
    input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets g o

/-- The previous protocols keep both endpoint tables and never retire a timer on this path.
    Falcon writes only its own table. Its pair history gives the precise change. -/
inductive AfterFrame (g : image.FlowGeneratorState) (s : image.HostState) (o : Shipment) : Prop
  | ordinary (other : ∀ h, g.kind ≠ .Falcon h) (left : Left g.flow s.roce_selective o.new)
      (same : o.superseded = none ∧ o.ends = s.swift_receivers)
  | falcon {h h'} (was : g.kind = .Falcon h) (now : o.new.generator.kind = .Falcon h')
      (same : o.new.selective = s.roce_selective) (own : o.new.generator.flow = g.flow)

/-- **A turn at the card.** -/
def HostTurns (r : Setting HeapT M A Y) (write : U64 → image.PacketDescriptor → image.PacketDescriptor) (a : Raw) (seq : U64)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ place class' link g count token o port hop target,
    SenderTurn r write a seq input res place class' link g count token o port hop target ∧
    AfterFrame g input.privateState.rest.state o

variable {id slot : Nat} {h : model.TransitionHandler} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host} {r : Setting HeapT M A Y}

/-- **A wake-up at a host whose card takes a sender is the turn of this sender**, if each sender that waits at the card stands. -/
theorem turns_of {write} (writes : HeaderWrites write) {net : image.SimulationImage} (now : OccursAt net slot input.privateState.rest)
    (stands : ∀ {p : Nat} {g : image.FlowGeneratorState}, input.privateState.rest.state.generators.val[p]? = some g → scalar.card.waits g = ok true →
      (∀ h, g.kind ≠ .Falcon h) → PairStands input.privateState.rest.state.roce_selective g)
    (call : Builds r.image (senderDrafts write (pathsOf r.values.chosen)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostTurns r write a seq input res := by
  obtain ⟨p, q, marks, _, _, d, timers, mid, due, dest, next, call⟩ := call
  obtain ⟨place, class', link, g, count, token, o, port, target, taken, sends, path, rfl⟩ := call.does
  have seats := now.attended
  rw [← now.occurs.image] at seats
  have waits := taken_waits seats taken sends.sender
  have standing := stands sends.sender waits
  have sameFlow : o.new.generator.flow = g.flow := congrArg Prod.fst sends.fixed
  obtain ⟨frame, left⟩ :
      PairFrames (asking input.privateState.rest.net count a.target a g.flow class' false) link
        input.privateState.rest.state.roce_selective input.privateState.rest.state.next_payload_seq
        input.privateState.rest.state.sourced_packets g o ∧ AfterFrame g input.privateState.rest.state o := by
    by_cases other : ∀ h, g.kind ≠ .Falcon h
    · obtain ⟨frame, left⟩ := (standing other).frames waits rfl sends.builds
      exact ⟨frame, .ordinary other left (sends.quiet other)⟩
    obtain ⟨h, kind⟩ := Classical.not_forall.mp other
    have kind := Classical.not_not.mp kind
    have fixed := sends.fixed
    cases newer : o.new.generator.kind <;> simp [fixedOf, newer, kind] at fixed
    exact ⟨.falcon kind sends.flow sends.builds, .falcon kind newer (sends.separate h kind) sameFlow⟩
  obtain ⟨seated, sat, round⟩ := sends.sits
  have fits : ∀ c, creditOf input.privateState.rest.state.pfc = some c →
      o.packet.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val := by
    intro c credit
    have afford := (CardSpec.Card.sends_eq_some.mp taken).2
    unfold covers at afford
    rw [credit] at afford
    simp only [Option.all_some, sends.sender, Option.any_some] at afford
    refine frame.fits (standing ?_) afford
    intro h kind
    simp [needs, scalar.credit.next_units, kind] at afford
  obtain ⟨_, _, _, _, sent⟩ := call.sent
  obtain ⟨start, land, _⟩ := ServiceProof.sent_result sent
  have start : due.val = a.key.time_ns.val + serializationTimeNs o.packet.size_bytes.val link.rate_bps.val := by
    rw [← (writes.alike a.key.time_ns o.packet).size]; exact start
  refine ⟨place, class', link, g, count, token, o, port, _, target,
    ⟨call.ready, taken, sends.sender, sends.priority, sends.counted, sends.owned, sends.egress, frame, sends.issued,
      .served seats sends.sender sameFlow sends.priority waits sat round fits, path, ⟨?_, ?_⟩, ⟨mid, due, dest, next, start, land, ?_⟩, ?_, sends.builds⟩, left⟩
  · rw [call.read]
  all_goals rw [call.result]
  · rw [call.read]
    unfold built Shipment.draft
    dsimp only
    rw [(writes.alike _ _).id]
  · unfold built Shipment.draft Draft.service
    dsimp only
    rw [(writes.alike _ _).id, (writes.alike _ _).size]
  · rfl

end DispatchProof.OnSpec
