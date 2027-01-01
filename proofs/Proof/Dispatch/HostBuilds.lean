import Proof.Dispatch.BuildArm
import Proof.Dispatch.HostDraft

/-! # The call in which the card of a host takes a sender

`departs` puts the three parts of the call together: the token is spent, the sender builds its packet (`frame_left`), and the
service takes this packet from the front of the queue (`served`). In rows the queue stays as it was, and the packet is in
service (`Launch`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {sentBits : SentBits}

/-- **What one call does in which the card takes the sender `g` at `place`**, from the row `R` to the row `N`. -/
structure Departs (sentBits : SentBits) (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (blank out : Children)
    (R N : Row Kept) (place : Usize) (class' : U8) (link : image.LinkDescriptor) (g : image.FlowGeneratorState) (count : U64)
    (token : event.PayloadId) (o : Shipment) (port : Option image.HostPfcState) (target : U64) (via : Option spray.DecodedPath)
    (seq : U64) (timers : List Recorded) (front due dest next last : U64) (between : Children) : Prop where
  taken : takes R.rest.net R.rest.state (Row.seen x R) = some (.sender place.val)
  sending : Sending R.rest.net R.rest.state a place class' link g count token o port
  shipped : Shipped (asking R.rest.net count a.target a g.flow class' false) R.rest.state.roce_selective
    R.rest.state.next_payload_seq g o
  waits : scalar.card.waits g = ok true
  source : link.source = node.id
  choice : decodes SPRAY y o.packet = ok via
  path : pathVia R.rest.net via R.rest.state.egress_link o.packet = some (link, target)
  launch : Launch sentBits x y node.state_slot.val R N (o.draft (fun _ d => d) R.rest a place link token port target) seq
    a.key.time_ns
  /-- The timers of the sender come first. -/
  batch : Batch a seq blank timers front between
  wires : timers.map Recorded.wire = emits a seq.val (asks a.target token o.new.tick o.new.deadline)
  rings : ∀ t ∈ timers, Rings a token t
  sent : ServiceProof.Sent ⟨a, link, o.packet.id, target, o.packet.size_bytes, front, 0, false⟩ between due dest next last out
  superseded : y.superseded_timers.val = x.superseded_timers.val ++ (o.request a.target token).toList
  calm : Calm x y
  draws : DrawsAll x y (drawing SPRAY [o.packet])
  wrote : Completion.Wrote [.sourced o.packet] x y
  records : HostArm.held y = HostArm.held x

/-- The path that the run decodes depends on the image and the choices alone. -/
private theorem decodes_same {SPRAY : Bool} {x y : Rust} (net : y.image = x.image) (choices : y.spray = x.spray)
    (d : image.PacketDescriptor) : decodes SPRAY y d = decodes SPRAY x d := by
  unfold decodes scalar.TransitionState.spray_decoded_path
  rw [net, choices]

/-- Data has no INT record of its own at a host. -/
private theorem data_plain {k : image.PacketKind} (data : kindOf k = .data) : reply k = false := by
  cases k <;> simp_all [kindOf, reply]

/-- Data brings no SACK reply, and it has its full length. -/
private theorem data_whole {k : image.PacketKind} (data : kindOf k = .data) : SackTable.carries k = false ∧ kindOf k ≠ .roceTrimmed := by
  cases k <;> simp_all [kindOf, SackTable.carries]

/-- **The call on the shipped state.** The premises after `run` say that the queue names no packet twice, and that no packet
    of the queue has an id from the host's counter on. -/
theorem departs {HPCC SPRAY PORTS : Bool} {x x1 x2 y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank mid out : Children}
    {outbound : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {s : image.HostState} {place class' : Usize}
    {card' : image.HostPfcState} (real : Real (hostStorage sentBits) x)
    (ordinary : HPCC = true → Routing.adaptive x.image = false) (own : node.id = a.target) (idle : s.in_service = none)
    (still : Still x.image x) (F : Framed x x1 (UScalar.cast .Usize node.state_slot) s { s with tx_ready_pending := false })
    (kept1 : x1.packets = x.packets)
    (taken : takes x.image (erase s) (Row.seen x (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s)) =
      some (.sender place.val))
    (port' : s.pfc = some card') (place' : ∃ k : CardSpec.Class, class'.val = k.val ∧ place.val ∈ (card card').waiting k)
    (frame : scalar.host.pair.TransitionState.host_frame SPRAY x1 node a place class' blank = ok (.Ok (), x2, mid))
    (run : serve HPCC SPRAY PORTS x2 node a (UScalar.cast .Usize node.state_slot) 0#usize mid none = ok (.Ok (), y, out, outbound))
    (once : (s.queue.contents.map (·.val)).Nodup) (small : a.target.val < x.image.nodes.val.length)
    (fresh : ∀ p, p % x.image.nodes.val.length = a.target.val → s.next_payload_seq.val ≤ p / x.image.nodes.val.length →
      p ∉ s.queue.contents.map (·.val))
    (phase : a.key.phase.val = 2)
    (prepared : ∀ {link g count token o port cursor},
      Placement x.image { s with tx_ready_pending := false } node.id a place (UScalar.cast .U8 class') blank mid link g count token o port cursor →
      scalar.card.waits g = ok true → ∀ h, g.kind = .Falcon h → Submitted x.image { s with tx_ready_pending := false } a (UScalar.cast .U8 class') link g count o) :
    ∃ N link g count token o port target via timers front due dest next last,
      Departs sentBits SPRAY x y node a blank out (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s) N
        place (UScalar.cast .U8 class') link g count token o port target via s.next_origin_seq timers front due dest next last mid := by
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  generalize slotAt : UScalar.cast .Usize node.state_slot = slot at *
  have read : (states x.hosts)[node.state_slot.val]? = some s := by rw [← slotted]; exact F.read
  obtain ⟨g, at', waits, priority⟩ := card_waits (at_host still.attended read).1 port' place'
  have counted := at_host still.counted read g (List.mem_of_getElem? at')
  -- The sender builds its packet.
  obtain ⟨s1, link, g1, count, token, o, port, cursor, queue, P, line, L⟩ := frame_left (F.whole.trans real.whole)
    (by rw [kept1]; exact real.store) (fun s' g' here there => by
      have now := F.now
      rw [slotted] at now
      obtain rfl := Option.some.inj (now.symm.trans here)
      obtain rfl := Option.some.inj (at'.symm.trans there)
      exact waits) frame
  rw [slotAt] at L
  obtain rfl := Option.some.inj (F.now.symm.trans L.read)
  obtain rfl : g = g1 := Option.some.inj (at'.symm.trans P.sender)
  rw [F.net] at P
  have step := P.submitted own waits counted (prepared P waits)
  obtain ⟨S, records0⟩ := P.sending own priority step
  have bits : bitmapsOf o.ends = bitmapsOf s.swift_receivers := step.bits
  have frameKind : kindOf o.packet.kind = .data := step.data
  have data : reply o.packet.kind = false := data_plain frameKind
  obtain ⟨bare, intact⟩ := data_whole frameKind
  have number : o.packet.id.val = idOf x.image.nodes.val.length a.target.val s.next_payload_seq.val := by
    exact (made S.names).trans (by rw [nodes_total S.counted]; rfl)
  have new : o.packet.id.val ∉ s.queue.contents.map (·.val) :=
    fresh _ (by rw [number]; exact idOf_mod small) (by rw [number, idOf_div small])
  have line : queue.contents = o.packet.id :: s.queue.contents := line
  -- The service takes it from the front of the queue.
  let s2 := shipped { s with tx_ready_pending := false } place o port cursor queue
  have now2 : (states x2.hosts)[slot.val]? = some s2 := by
    rw [L.states, List.getElem?_set_self (List.getElem?_eq_some_iff.mp L.read).1]
  have F2 : Framed x2 x2 slot s2 { s2 with tx_ready_pending := false, pfc := port } :=
    { read := now2
      states := by
        obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp now2
        exact ((congrArg _ eq.symm).trans (List.set_getElem_self fits)).symm
      indices := rfl, segments := rfl, switches := rfl, bytes := rfl, orders := rfl, timers := rfl, whole := rfl, net := rfl
      choices := rfl, calm := ⟨rfl, rfl, rfl⟩, silent := rfl }
  have first : ∀ {p : event.PayloadId}, s2.queue.contents[(0#usize : Usize).val]? = some p → p = o.packet.id := by
    intro p is
    have is : queue.contents[0]? = some p := is
    rw [line] at is
    exact (Option.some.inj is).symm
  have entry : packets x2 o.packet.id.val = some ⟨o.packet, some a.key.time_ns.val, ⟨0, false⟩⟩ := by
    rw [L.enters]; simp [StoreSpec.Map.put]
  obtain ⟨front, N, payload, e, link', target, dest, due, last, via, old2, start2, at2, z, shifted, sent, stamp⟩ :=
    served (sentBits := sentBits) slotted (L.whole.trans (F.whole.trans real.whole))
      (by rw [L.switches, F.switches, L.net, F.net]; exact real.single) (by rw [L.net, F.net]; exact ordinary)
      L.store (show s2.in_service = none from idle) F2 rfl rfl
      (by
        change (queue.contents.map (·.val)).Nodup
        rw [line, List.map_cons, List.nodup_cons]; exact ⟨new, once⟩)
      (fun {p e _ _ _} is stored _ _ _ _ feedback => by
        obtain rfl := first is
        obtain rfl := Option.some.inj (entry.symm.trans stored)
        exact absurd feedback (by simp [data, bare])) run
  obtain rfl := first at2
  obtain rfl := Option.some.inj (entry.symm.trans sent.stored)
  have here2 := sent.table
  have active : packets z o.packet.id.val =
      some ⟨o.packet, some a.key.time_ns.val, ⟨1, false⟩⟩ := by
    rw [here2]; exact ite_eq_left rfl
  have plain : nsccAck x2.has_selective_roce o.packet.kind = false := by
    have made := frameKind
    cases k : o.packet.kind <;> rw [k] at made <;> first | rfl | cases made
  obtain rfl := (stamp.action rfl active).1 plain
  have net2 : x2.image = x.image := L.net.trans F.net
  obtain rfl : link = link' := by
    have one := via_link sent.path
    have two := P.egress
    rw [net2] at one
    exact Option.some.inj (two.symm.trans one)
  have path : pathVia x.image via s.egress_link o.packet = some (link, target) := net2 ▸ sent.path
  have rows0 : (hosts sentBits x)[node.state_slot.val]? =
      some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s) := by
    have := row_at (sentBits := sentBits) F.read; rwa [slotted] at this
  have rows2 : hosts sentBits x2 = (hosts sentBits x).set node.state_slot.val
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s2) := by
    have := hosts_set (sentBits := sentBits) (x := x) (y := x2) (slot := slot) (s' := s2)
      (by rw [L.states, F.states, List.set_set]) (L.indices.trans F.indices) (L.segments.trans F.segments) net2
    rwa [slotted] at this
  have switches2 : (hostStorage sentBits).rows x2 .switch = (hostStorage sentBits).rows x .switch := by
    change x2.switch_states.val.mapIdx (SwitchArm.row sentBits x2.switch_queue_bytes x2.switch_pfc_orders x2.image) = _
    rw [L.switches, L.bytes, L.orders, net2, F.switches, F.bytes, F.orders]; rfl
  have row2 : row sentBits (indices x2.hosts) x2.tcp_sent_segments x2.image node.state_slot.val s2 =
      row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s2 := by
    rw [show indices x2.hosts = indices x.hosts from layout_indices (L.indices.trans F.indices), L.segments, F.segments, net2]
  obtain ⟨timers, batch, wires, rings⟩ := asked (own ▸ P.timers)
  obtain rfl : cursor = front := UScalar.eq_of_val_eq (Eq.symm start2)
  have count' : cursor.val = s.next_origin_seq.val + (asks a.target token o.new.tick o.new.deadline).length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  obtain ⟨next, sent'⟩ := service_sent (v := ⟨a, link, o.packet.id, target, o.packet.size_bytes, cursor, 0, false⟩) sent.arrives
    sent.departs sent.send
  obtain ⟨_, _, _, more, _⟩ := sent_result sent'
  have size : 0 < o.packet.size_bytes.val :=
    ((sent_iff ⟨a, link, o.packet.id, target, o.packet.size_bytes, cursor, 0, false⟩ mid phase).mp
      ⟨_, _, _, _, _, sent'⟩).2.1
  have ships := step.shipped size
  have flow : o.new.generator.flow = g.flow := congrArg Prod.fst ships.kept.fixed
  refine ⟨N, link, g, count, token, o.visible, unrecorded port, target, via, timers, cursor, due, dest, next, last, {
    taken := taken, sending := S, shipped := ships, waits := waits, source := sent.source
    choice := (decodes_same shifted.net shifted.choices _).trans sent.choice, path := path
    launch := ?launch, batch := batch, wires := wires, rings := rings, sent := sent'
    superseded := by rw [shifted.timers, L.timers, F.timers, own]; rfl
    calm := ⟨shifted.calm.1.trans (L.calm.1.trans F.calm.1), shifted.calm.2.trans (L.calm.2.trans F.calm.2),
      shifted.calm.3.trans (L.calm.3.trans F.calm.3)⟩
    draws := (L.draws.before (x := x) F.net F.choices).after shifted.net shifted.choices
    wrote := L.wrote.frame F.silent sent.silent
    records := (sent.calm data bare).trans (funext fun m => funext fun p =>
      held_host (slot := node.state_slot.val) (t := s) (t' := s2) read (by rw [L.states, F.states, List.set_set, slotted])
        (L.switches.trans F.switches) (fun _ _ => by rw [show recordsOf s2.pfc = recordsOf s.pfc from records0])
        (fun _ _ => rfl) fun _ _ => by rw [show bitmapsOf s2.swift_receivers = _ from bits]) }⟩
  refine {
    old := rows0, own := ?own, switches := shifted.switches.trans switches2, free := by simp only [row, idle]; rfl
    same := ?same, start := rfl, whole := shifted.whole.trans (L.whole.trans F.whole), single := shifted.single
    store := sent.store, net := shifted.net.trans net2, absent := ?absent, enter := ?enter, plain := ships.plain, intact := intact
    lengths := sent.lengths.trans (L.lengths.trans (by rw [kept1])), kept := ?kept }
  case own =>
    change hosts sentBits y = _
    rw [shifted.own, rows2, List.set_set]; rfl
  case absent =>
    have := L.absent
    simp only [packets, kept1] at this ⊢; exact this
  case enter =>
    refine ⟨⟨o.packet, some a.key.time_ns.val, ⟨1, false⟩⟩, ?_, rfl, rfl, rfl, rfl⟩
    change packets y o.packet.id.val = _
    rw [sent.table]; exact ite_eq_left rfl
  case kept =>
    intro p other
    have other : p ≠ o.packet.id.val := other
    rw [sent.table]
    beta_reduce
    rw [ite_eq_right other, L.enters]
    simp only [StoreSpec.Map.put, other, ite_false]
    simp only [packets, kept1]
  case same =>
    rw [sent.after, row2]
    have ledger : ∀ id, (s2.generators.val.any fun g => decide (g.flow = id)) = s.generators.val.any fun g => decide (g.flow = id) :=
      flows_of at' rfl flow
    have here : (s2.queue.contents.map (·.val))[0]? = some o.packet.id.val := by
      change (queue.contents.map (·.val))[0]? = _
      rw [line]; rfl
    have tail : (s2.queue.contents.map (·.val)).eraseIdx 0 = s.queue.contents.map (·.val) := by
      change (queue.contents.map (·.val)).eraseIdx 0 = _
      rw [line]; rfl
    have records : without (shown (s2.queue.contents.map (·.val)) (recordsOf s2.pfc)) (some (some a.key.time_ns.val, o.packet)) =
        shown (s.queue.contents.map (·.val)) (recordsOf s.pfc) := by
      rw [← tail, ← records0]
      exact (shown_erase (packet := (some a.key.time_ns.val, o.packet)) here (by
        change (queue.contents.map (·.val)).Nodup
        rw [line, List.map_cons, List.nodup_cons]; exact ⟨new, once⟩) fun _ _ => rfl).symm
    have options : without (visible (s2.queue.contents.map (·.val)) (optionsOf s.tcp_receivers)) (some (some a.key.time_ns.val, o.packet)) =
        visible (s.queue.contents.map (·.val)) (optionsOf s.tcp_receivers) := by
      rw [← tail]
      exact (visible_erase (packet := (some a.key.time_ns.val, o.packet)) here (by
        change (queue.contents.map (·.val)).Nodup
        rw [line, List.map_cons, List.nodup_cons]; exact ⟨new, once⟩) fun _ _ => rfl).symm
    have bitmaps : without (visible (s2.queue.contents.map (·.val)) (bitmapsOf s2.swift_receivers)) (some (some a.key.time_ns.val, o.packet)) =
        visible (s.queue.contents.map (·.val)) (bitmapsOf s.swift_receivers) := by
      rw [← tail, show bitmapsOf s2.swift_receivers = _ from bits]
      exact (visible_erase (packet := (some a.key.time_ns.val, o.packet)) here (by
        change (queue.contents.map (·.val)).Nodup
        rw [line, List.map_cons, List.nodup_cons]; exact ⟨new, once⟩) fun _ _ => rfl).symm
    have seen : (resident ⟨o.packet, some a.key.time_ns.val, ⟨0, false⟩⟩).seen = (some a.key.time_ns.val, o.packet) := by
      simp only [resident, Resident.seen, ← show o.packet.ecn_marked = false from ships.plain]
    rw [seen]
    have ends : last.val = s.next_origin_seq.val + (asks a.target token o.new.tick o.new.deadline).length + 2 := by
      rw [more, ← count']
    have rest : (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s2).rest.leave
        (unrecorded (billed (some (some a.key.time_ns.val, o.packet)) port)) (some (some a.key.time_ns.val, o.packet)) =
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s).rest.sends a.key.time_ns place o.visible
          (unrecorded port) := by
      change (⟨_, _, _, _, _, _, _⟩ : Kept) = ⟨_, _, _, _, _, _, _⟩
      rw [show (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s2).rest.records =
        shown (s2.queue.contents.map (·.val)) (recordsOf s2.pfc) from rfl, records, ← billed_unrecorded]
      rw [show (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s2).rest.options =
        visible (s2.queue.contents.map (·.val)) (optionsOf s.tcp_receivers) from rfl, options]
      rw [show (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s2).rest.bitmaps =
        visible (s2.queue.contents.map (·.val)) (bitmapsOf s2.swift_receivers) from rfl, bitmaps]
      simp only [row, ledger]
      rfl
    exact congrArg₂ (fun (q : List Nat) (rest : Nat × Kept) => Row.one q (some o.packet.id.val)
      (sentBits .host node.state_slot.val o.packet.id.val) false s.departed_packets.val rest.1 rest.2) tail
      (congrArg₂ Prod.mk ends rest)

end DispatchProof.HostArm
