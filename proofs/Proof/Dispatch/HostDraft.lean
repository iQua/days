import Proof.Dispatch.Build
import Proof.Dispatch.HostFrame
import Proof.Dispatch.Tokens
import Proof.Dispatch.TimerEffect
import Proof.Dispatch.TimeoutArm

/-! # The packet that a sender builds when the card takes it

`senderDrafts` is the step of the model at a host whose card takes a sender. It reads only the private state of the LP: the
sender builds its packet (`Frames`), the card moves the sender to its new place (`reseat`) and goes on behind it (`served`),
the credits pay for the packet, and the timers of the sender are set. The step determines the packet, and it keeps what the
run says of the senders of the host. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **What a host does when its card takes the sender `g` at `place`.** `o` is the step of the sender, and `port` the state of
    the link after it. -/
structure Sending (net : image.SimulationImage) (s : image.HostState) (a : Raw) (place : Usize) (class' : U8)
    (link : image.LinkDescriptor) (g : image.FlowGeneratorState) (count : U64) (token : event.PayloadId) (o : Shipment)
    (port : Option image.HostPfcState) : Prop where
  egress : linkOf net s.egress_link = some link
  sender : s.generators.val[place.val]? = some g
  /-- The class of its data, in which it waits at the card. -/
  priority : scalar.image_flow_priority net g.flow = ok (.Ok class')
  counted : ControlFrame.nodes net = some count
  owned : scalar.card.token g = ok (some token)
  builds : Frames (asking net count a.target a g.flow class' false) link s.roce_selective s.swift_receivers s.next_payload_seq
    s.sourced_packets g o
  keeps : receiversOf { s with swift_receivers := o.ends } = receiversOf s
  swift : o.ends.map (·.receivers) = s.swift_receivers.map (·.receivers)
  fixed : fixedOf o.new.generator = fixedOf g
  separate : ∀ h, g.kind = .Falcon h → o.new.selective = s.roce_selective
  quiet : (∀ h, g.kind ≠ .Falcon h) → o.superseded = none ∧ o.ends = s.swift_receivers
  /-- The packet has the next id of the host, and the flow of the sender. -/
  names : event.PayloadId.from_node_sequence a.target count s.next_payload_seq = ok (some o.packet.id)
  issued : o.next.val = s.next_payload_seq.val + 1
  flow : o.packet.flow = g.flow
  /-- The sender waits at the card again if it has another packet to send now, and the next round starts behind it. -/
  sits : ∃ seated, scalar.host.reseat a.target s.pfc class' place true o.new.generator = ok (.Ok (), seated) ∧
    scalar.card.served seated place = ok port

theorem Sending.once {net : image.SimulationImage} {s : image.HostState} {a : Raw} {place : Usize} {class1 class2 : U8}
    {link1 link2 : image.LinkDescriptor} {g1 g2 : image.FlowGeneratorState} {count1 count2 : U64}
    {token1 token2 : event.PayloadId} {o1 o2 : Shipment} {port1 port2 : Option image.HostPfcState}
    (one : Sending net s a place class1 link1 g1 count1 token1 o1 port1)
    (two : Sending net s a place class2 link2 g2 count2 token2 o2 port2) :
    link1 = link2 ∧ token1 = token2 ∧ o1 = o2 ∧ port1 = port2 := by
  obtain ⟨egress, sender, priority, counted, owned, builds, _, _, _, _, _, _, _, _, seated, sits, served⟩ := one
  obtain ⟨egress', sender', priority', counted', owned', builds', _, _, _, _, _, _, _, _, seated', sits', served'⟩ := two
  obtain rfl := Option.some.inj (egress.symm.trans egress')
  obtain rfl := Option.some.inj (sender.symm.trans sender')
  cases same (priority.symm.trans priority')
  obtain rfl := Option.some.inj (counted.symm.trans counted')
  cases same (owned.symm.trans owned')
  obtain rfl := builds.once builds'
  cases same (sits.symm.trans sits')
  cases same (served.symm.trans served')
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The host after the sender at `place` built its packet at `now`. The credits pay for the packet. -/
def Kept.sends (kept : Kept) (now : U64) (place : Usize) (o : Shipment) (port : Option image.HostPfcState) : Kept :=
  { kept with state := { kept.state with
      generators := kept.state.generators.set place o.new.generator, roce_selective := o.new.selective
      swift_receivers := o.ends, pfc := billed (some (some now.val, o.packet)) port, next_payload_seq := o.next, sourced_packets := o.sourced } }

/-- What the call sends: the packet with the header that it has on the wire, and the timers of the sender. -/
def Shipment.draft (o : Shipment) (write : U64 → image.PacketDescriptor → image.PacketDescriptor) (kept : Kept) (a : Raw)
    (place : Usize) (link : TimeProof.Hop) (token : event.PayloadId) (port : Option image.HostPfcState) (target : U64) : Draft Kept where
  rest := kept.sends a.key.time_ns place o port
  packet := write a.key.time_ns o.packet
  ops := asks a.target token o.new.tick o.new.deadline
  retired := o.superseded.map fun t => ⟨.roce token.val, t.val⟩
  link := link
  target := target

/-- **The step of a host whose card takes a sender.** `via` is the path that the run chooses for each packet, and `write` the
    write into the header of a packet when its transmission starts. -/
def senderDrafts (write : U64 → image.PacketDescriptor → image.PacketDescriptor) (via : Paths) : Drafts (Role Kept)
  | .switch, _, _, _ => False
  | .host, input, a, d =>
    let kept := input.privateState.rest
    ∃ place class' link g count token o port target,
      takes kept.net kept.state input.privateState.waiting = some (.sender place.val) ∧
      Sending kept.net kept.state a place class' link g count token o port ∧
      pathVia kept.net (via o.packet.id) kept.state.egress_link o.packet = some (link, target) ∧
      d = o.draft write kept a place link token port target

variable {write : U64 → image.PacketDescriptor → image.PacketDescriptor} {via : Paths}

/-- The step is unique. -/
theorem senderDrafts.once {k : NodeKind} {input : RoleState (family (Role Kept)) k} {a : Raw} {d d' : Draft (Role Kept k)}
    (one : senderDrafts write via k input a d) (two : senderDrafts write via k input a d') : d = d' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨place, _, link, _, _, token, o, port, target, takes', sending, path, rfl⟩ := one
    obtain ⟨place', _, _, _, _, _, _, _, target', takes'', sending', path', rfl⟩ := two
    obtain rfl : place = place' := UScalar.eq_of_val_eq (by
      have := Option.some.inj (takes'.symm.trans takes'')
      exact CardSpec.Choice.sender.inj this)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := sending.once sending'
    cases Option.some.inj (path.symm.trans path')
    rfl

/-- The id of the new packet, from the counter of the host. -/
theorem senderDrafts.names (writes : HeaderWrites write) {input : RoleState (family (Role Kept)) .host} {a : Raw} {d : Draft Kept}
    (does : senderDrafts write via .host input a d) :
    d.packet.id.val = idOf input.privateState.rest.net.nodes.val.length a.target.val input.privateState.rest.payloads := by
  obtain ⟨place, _, link, _, _, token, o, port, target, _, sending, _, rfl⟩ := does
  change (write _ o.packet).id.val = _
  rw [(writes.alike _ _).id, made sending.names, nodes_total sending.counted]
  rfl

/-! ## What the step keeps -/

/-- `served` changes the round alone: the next one starts behind the sender at `place`. -/
theorem served_rest {seated port : Option image.HostPfcState} {place : Usize} (run : scalar.card.served seated place = ok port) :
    waitingOf port = waitingOf seated ∧ recordsOf port = recordsOf seated ∧
      port.map (·.next.val) = seated.map (fun _ => place.val + 1) ∧ scalar.card.served (unrecorded seated) place = ok (unrecorded port) := by
  unfold scalar.card.served at run ⊢
  cases seated with
  | none => cases same run; exact ⟨rfl, rfl, rfl, rfl⟩
  | some link =>
    dsimp only at run
    obtain ⟨next, more, run⟩ := bound run
    cases same run
    have value : next.val = place.val + 1 := by
      have := UScalar.add_equiv place 1#usize
      rw [more] at this
      exact this.2.1
    refine ⟨rfl, ?_, congrArg some value, ?_⟩
    · obtain ⟨_, _, _ | (_ | _ | _), _⟩ := link <;> rfl
    · obtain ⟨_, _, _ | (_ | _ | _), _⟩ := link <;> simp only [unrecorded, more, bind_ok]

theorem billed_card (packet : Seen) (port : Option image.HostPfcState) :
    waitingOf (billed packet port) = waitingOf port ∧ ∀ n, turnsOf n (billed packet port) = turnsOf n port := by
  rcases port with _ | link <;> exact ⟨rfl, fun _ => rfl⟩

/-- **The step keeps what the run says of the senders of the host.** `apart` says that no other sender has the flow. -/
theorem Sending.renewed {kept : Kept} {a : Raw} {place : Usize} {class' : U8} {link : image.LinkDescriptor}
    {g : image.FlowGeneratorState} {count : U64} {token : event.PayloadId} {o : Shipment} {port : Option image.HostPfcState}
    (S : Sending kept.net kept.state a place class' link g count token o port) (waits : scalar.card.waits g = ok true)
    (advanced : Advanced kept.state.roce_selective g o.new)
    (apart : ∀ i g', kept.state.generators.val[i]? = some g' → i ≠ place.val → g'.flow ≠ g.flow)
    (next : o.next.val = kept.state.next_payload_seq.val + 1) (now : U64) : Renewed kept (kept.sends now place o port) := by
  obtain ⟨fixed, records, others, mine, rests⟩ := advanced
  have here := S.sender
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have list : (kept.sends now place o port).state.generators.val = kept.state.generators.val.set place.val o.new.generator := by
    simp only [Kept.sends, alloc.vec.Vec.set_val_eq]
  have pair : ∀ t, g.kind ≠ .Tcp t := by
    intro t kind
    unfold scalar.card.waits at waits
    simp [kind] at waits
  refine .sends (fun j g0 there idle => ?_) (fun all g0 mem => ?_) ?_ records rfl S.keeps (fun j g0 g1 there now tcp => ?_)
    (fun old turns => ?_) (fun old => by rw [list]; exact Boarded.write old here fixed fun t kind => absurd kind (pair t))
  · rw [list]
    by_cases same' : place.val = j
    · subst same'
      obtain rfl := Option.some.inj (here.symm.trans there)
      exact ⟨o.new.generator, List.getElem?_set_self inside, congrArg Prod.fst fixed, rests idle⟩
    · exact ⟨g0, by rw [List.getElem?_set_ne same']; exact there, rfl, idle⟩
  · rw [list] at mem
    obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
    by_cases same' : place.val = j
    · subst same'
      rw [List.getElem?_set_self inside] at at'
      obtain rfl := Option.some.inj at'
      exact mine
    · rw [List.getElem?_set_ne same'] at at'
      exact others g0 (apart j g0 at' (Ne.symm same')) (all g0 (List.mem_of_getElem? at'))
  · rw [list]; exact set_view here _ fixed
  · rw [list] at now
    have away : place.val ≠ j := by
      rintro rfl
      obtain rfl := Option.some.inj (here.symm.trans there)
      obtain ⟨t, kind⟩ := tcp
      exact pair t kind
    rw [List.getElem?_set_ne away] at now
    obtain rfl := Option.some.inj (there.symm.trans now)
    exact .same
  · obtain ⟨seated, sits, served⟩ := S.sits
    have card := Attended.reseat (net := kept.net) (port := kept.state.pfc) old here (congrArg Prod.fst fixed) S.priority waits sits
    obtain ⟨sets, _, round, _⟩ := served_rest served
    refine ⟨?_, ?_⟩
    · change Attended kept.net (kept.sends now place o port).state.generators.val (waitingOf (billed _ port))
      rw [list, (billed_card _ _).1, sets]; exact card.1
    · change turnsOf (kept.sends now place o port).state.generators.val.length (billed _ port) = true
      rw [list, (billed_card _ _).2, List.length_set]
      simp only [turnsOf, Option.all_eq_true, decide_eq_true_eq]
      rintro link rfl
      cases seated <;> simp at round
      omega

/-! ## From the shipped state to the step -/

/-- The class of a flow is the one that the engine reads. -/
theorem priority_known {net : image.SimulationImage} {flow : event.FlowId} {class' : U8}
    (own : classOf net flow = some class'.val) : scalar.image_flow_priority net flow = ok (.Ok class') := by
  unfold classOf flowAt at own
  split at own
  · rename_i f look
    obtain rfl : f.priority = class' := UScalar.eq_of_val_eq (Option.some.inj own)
    unfold scalar.image_flow_priority
    rw [Result.match.isOk.mp look, bind_ok]
    simp
  · cases own

/-- **The card takes only a sender that waits**, in the class of its flow. -/
theorem card_waits {net : image.SimulationImage} {s : image.HostState} {link : image.HostPfcState} {place class' : Usize}
    (attended : Attended net s.generators.val (waitingOf s.pfc)) (port : s.pfc = some link)
    (waits : ∃ k : CardSpec.Class, class'.val = k.val ∧ place.val ∈ (card link).waiting k) :
    ∃ g, s.generators.val[place.val]? = some g ∧ scalar.card.waits g = ok true ∧
      scalar.image_flow_priority net g.flow = ok (.Ok (UScalar.cast .U8 class')) := by
  obtain ⟨k, is, inside⟩ := waits
  rw [port] at attended
  obtain ⟨g, at', waits, own⟩ := (attended.2 k place.val).mp (by simpa [card] using inside)
  refine ⟨g, at', waits, priority_known (own.trans (congrArg some ?_))⟩
  have small : class'.val < 2 ^ 8 := by have := k.isLt; omega
  rw [← is]
  simp only [UScalar.cast_val_eq]
  exact (Nat.mod_eq_of_lt small).symm

/-- The card sees the same frame without the live reply tables. A frame
    changes no receiver or live reply, even when it writes a Falcon sender. -/
structure Submitted (net : image.SimulationImage) (s : image.HostState) (a : Raw) (class' : U8)
    (link : image.LinkDescriptor) (g : image.FlowGeneratorState) (count : U64) (o : Shipment) : Prop where
  frames : Frames (asking net count a.target a g.flow class' false) link s.roce_selective (withoutBitmaps s.swift_receivers)
    s.next_payload_seq s.sourced_packets g o.visible
  fixed : fixedOf o.new.generator = fixedOf g
  numbered : Numbered a.target count s.next_payload_seq o.packet.id o.next
  flow : o.packet.flow = g.flow
  data : kindOf o.packet.kind = .data
  /-- Successful service in phase two proves positivity, even at a restored sender. -/
  shipped : 0 < o.packet.size_bytes.val →
    Shipped (asking net count a.target a g.flow class' false) s.roce_selective s.next_payload_seq g o.visible
  keeps : receiversOf { erase s with swift_receivers := o.visible.ends } = receiversOf (erase s)
  bits : bitmapsOf o.ends = bitmapsOf s.swift_receivers
  swift : o.visible.ends.map (·.receivers) = (erase s).swift_receivers.map (·.receivers)
  separate : ∀ h, g.kind = .Falcon h → o.new.selective = s.roce_selective
  quiet : (∀ h, g.kind ≠ .Falcon h) → o.superseded = none ∧ o.visible.ends = (erase s).swift_receivers

theorem Placement.submitted {net : image.SimulationImage} {s : image.HostState} {node : event.NodeId} {a : Raw} {place : Usize}
    {class' : U8} {before out : Children} {link : image.LinkDescriptor} {g : image.FlowGeneratorState} {count : U64}
    {token : event.PayloadId} {o : Shipment} {port : Option image.HostPfcState} {cursor : U64}
    (P : Placement net s node a place class' before out link g count token o port cursor) (own : node = a.target)
    (waits : scalar.card.waits g = ok true) (counted : Counted s.roce_selective g)
    (falcon : ∀ h, g.kind = .Falcon h → Submitted net s a class' link g count o) :
    Submitted net s a class' link g count o := by
  by_cases other : ∀ h, g.kind ≠ .Falcon h
  · subst own
    obtain ⟨full, rows, rows', ran⟩ := P.builds
    obtain ⟨ends, quiet, frames, ships⟩ := frame_ships counted waits rfl other (withoutBitmaps s.swift_receivers) ran
    have view : o.visible = { o with ends := withoutBitmaps s.swift_receivers } := by rw [Shipment.visible, ends]
    refine ⟨?_, ships.kept.fixed, ⟨ships.id, ships.next'⟩, ships.flow, ships.made.kind, fun _ => ?_,
      by rw [view]; rfl, by rw [ends], by rw [view]; rfl,
      fun h kind => (other h kind).elim, fun _ => ⟨quiet, by rw [view]; rfl⟩⟩
    · rw [view]; exact frames
    · rw [view]; exact ⟨ships.kept, ships.flow, ships.plain, ships.id, ships.next', ships.made⟩
  · obtain ⟨h, same⟩ := Classical.not_forall.mp other
    exact falcon h (not_not.mp same)

/-- **The step of the model is the step of the shipped host.** The model reads the host without its records. -/
theorem Placement.sending {net : image.SimulationImage} {s : image.HostState} {node : event.NodeId} {a : Raw} {place : Usize}
    {class' : U8} {before out : Children} {link : image.LinkDescriptor} {g : image.FlowGeneratorState} {count : U64}
    {token : event.PayloadId} {o : Shipment} {port : Option image.HostPfcState} {cursor : U64}
    (P : Placement net s node a place class' before out link g count token o port cursor) (own : node = a.target)
    (priority : scalar.image_flow_priority net g.flow = ok (.Ok class'))
    (step : Submitted net s a class' link g count o) :
    Sending net (erase s) a place class' link g count token o.visible (unrecorded port) ∧
      recordsOf port = recordsOf s.pfc := by
  subst own
  obtain ⟨frames, fixed, number, flow, _, _, keeps, _, swift, separate, quiet⟩ := step
  obtain ⟨seated, sits, served⟩ := P.sits
  obtain ⟨sits', kept⟩ := reseat_unrecorded sits
  obtain ⟨_, kept', _, served'⟩ := served_rest served
  exact ⟨⟨P.egress, P.sender, priority, P.counted, P.owned, frames, keeps, swift, fixed, separate, quiet,
    number.1, number.2, flow, _, sits', served'⟩, kept'.trans kept⟩

end DispatchProof.HostArm
