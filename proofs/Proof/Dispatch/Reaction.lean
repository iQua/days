import Proof.Dispatch.TimerEffect

/-! # Feedback at its sender, on the shipped code

An acknowledgment ends at the host of its sender, and the pair of its flow reacts: its sequence numbers, its window or its
rate change. Then its place at the card is set again, its next timers go out, the timer that the feedback replaced is
released, and the host asks its card. This is the same for Go-back-N, selective repeat, HPCC and Swift. `Hears` is the part
of one protocol. `Reacted` says what the call did to the run before the question to the card, and `Reacted.answers` what the
question adds. The end of a pair, for the stages that wait for it, comes after that (`AfterPair`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- What feedback makes of its pair, and what the pair asks for. -/
structure Reaction extends Renewal where
  /-- The card of the host before the pair takes its place there. HPCC keeps the records of the paths in it. -/
  link : Option image.HostPfcState
  /-- The packet that the timers of the pair name. -/
  token : event.PayloadId
  /-- The deadline of the timer that the feedback replaced. -/
  superseded : Option U64
  /-- The acknowledgment that ended the pair, with the time at which its packet was sent, and its bytes. -/
  ended : Option (U64 × U64 × U64)

/-- The same reaction at a host without the records of its packets. -/
abbrev Reaction.bare (out : Reaction) : Reaction := { out with link := unrecorded out.link }

/-- **One protocol's reaction to a feedback packet** of the pair at a position. The third argument is the INT record that
    the packet brought. -/
abbrev Hears := image.SimulationImage → image.PacketDescriptor → Option Hops →
  Option roce_selective.HostSelectiveRoceState → Option image.HostPfcState → Usize → image.FlowGeneratorState → Raw →
  Reaction → Prop

/-- **The last part of a feedback arrival.** If the pair has `ended`, the stages that wait for its flow count it, and the
    ready ones start. `StagePair.lean` says what this does. -/
def AfterPair (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (ack : image.PacketDescriptor)
    (ended : Option (U64 × U64 × U64)) (mid out : Children) : Prop :=
  match ended with
  | none => y = x ∧ out = mid
  | some (number, origin, bytes) => ∃ causes0 x1 causes, scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok causes0 ∧
      scalar.host.TransitionState.complete_pair x node ack number origin bytes causes0 = ok (.Ok (), x1, causes) ∧
      scalar.host.TransitionState.activate_causes SPRAY x1 node a causes mid = ok (.Ok (), y, out)

/-! ## The packet ends -/

/-- **A feedback packet ends at its host.** Only the packets and the records of the run change, and with spraying the path
    choices. -/
structure Consumed (x y : Rust) (a : Raw) (packet : image.PacketDescriptor) : Prop where
  hosts : y.hosts = x.hosts
  net : y.image = x.image
  whole : y.local_node = x.local_node
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  timers : y.superseded_timers = x.superseded_timers
  flag : y.has_selective_roce = x.has_selective_roce
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) packet.id.val false = .ok (packets y)
  paths : KeepsPaths x y
  lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p
  /-- It records the arrival of the feedback. -/
  wrote : Completion.Wrote [.arrived packet a.key .Feedback] x y

/-- `deliver` ends the packet. -/
theorem consumed {SPRAY : Bool} {x y : Rust} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.deliver SPRAY x node a packet .Feedback = ok (.Ok (), y)) : Consumed x y a packet := by
  obtain ⟨settled, store', drop, paths⟩ := HostReply.delivered (.inr rfl) store run
  have wrote := HostReply.delivered_wrote store (.inr rfl) run
  have lengths := HostReply.delivered_saved (.inr rfl) store run
  obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, store', drop, paths, lengths, wrote⟩

/-- Releasing a timer adds one request to the run's list. -/
theorem superseded {x y : Rust} {node : event.NodeId} {token : event.PayloadId} {deadline : Option U64}
    (run : scalar.host.TransitionState.supersede x node token deadline = ok y) :
    ∃ ts, y = { x with superseded_timers := ts } ∧ ts.val = x.superseded_timers.val ++
      (deadline.map fun t => (⟨node, token, t⟩ : scalar.SupersededTimer)).toList := by
  unfold scalar.host.TransitionState.supersede at run
  cases deadline with
  | none => cases same run; exact ⟨_, rfl, by simp⟩
  | some t =>
    dsimp only at run
    obtain ⟨v, push, run⟩ := bound run
    cases same run
    refine ⟨v, rfl, ?_⟩
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · cases same push; simp
    · simp at push

/-! ## The reaction -/

/-- What the reaction does to the card: it may take the INT record of the arriving packet `p`, and no more. -/
structure Linked (p : Nat) (old new : Option image.HostPfcState) : Prop where
  waiting : waitingOf new = waitingOf old
  turns : ∀ n, turnsOf n new = turnsOf n old
  records : ∀ q, q ≠ p → recordIn (recordsOf new) q = recordIn (recordsOf old) q

theorem Linked.refl (p : Nat) (link : Option image.HostPfcState) : Linked p link link := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The host after its pair reacted and took its place at the card. -/
def reactedAt (s : image.HostState) (position : Usize) (out : Reaction) (link : Option image.HostPfcState) (cursor : U64)
    (ends : Option image.SwiftHostReceivers := s.swift_receivers) : image.HostState :=
  { s with generators := s.generators.set position out.generator, pfc := link, roce_selective := out.selective
           swift_receivers := ends, next_origin_seq := cursor }

/-- **What the call did to the run before the question to the card.** The packet ended, and at the host `s` the pair `g`
    became `out.generator`. `link` is the card after the pair took its place. -/
structure Reacted (hears : Hears) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (before after : Children) (s : image.HostState) (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState)
    (position : Usize) (out : Reaction) (link : Option image.HostPfcState) (cursor : U64)
    (ends : Option image.SwiftHostReceivers := s.swift_receivers) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  step : hears x.image packet (recordIn (recordsOf s.pfc) packet.id.val) s.roce_selective (unrecorded s.pfc) position g a out.bare
  linked : Linked packet.id.val s.pfc out.link
  placed : ∃ class' waited, scalar.image_flow_priority x.image packet.flow = ok (.Ok class') ∧
    scalar.card.waits g = ok waited ∧
    scalar.host.reseat node.id out.link class' position waited out.generator = ok (.Ok (), link)
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val (reactedAt s position out link cursor ends)
  slots : layout y.hosts = layout x.hosts
  rest : ∃ z, Consumed x z a packet ∧ y = { z with
    hosts := y.hosts, superseded_timers := y.superseded_timers, mechanism_transitions := y.mechanism_transitions }
  sent : scalar.qp.timers node.id a out.token out.tick out.deadline s.next_origin_seq before = ok (.Ok (), cursor, after)
  released : y.superseded_timers.val = x.superseded_timers.val ++
    (out.superseded.map fun t => (⟨node.id, out.token, t⟩ : scalar.SupersededTimer)).toList

/-- **From the borrow of the pair to `Reacted`**, after the protocol's own step. -/
theorem Lent.reacted {hears : Hears} {x z y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {before after : Children} {position : Usize} {s : image.HostState} {i : stage_index.HostStageSlot}
    {g : image.FlowGeneratorState} {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
    (C : Consumed x z a packet) (L : Lent z node.state_slot.val packet.flow position s i g back)
    {out : Reaction} {class' : U8} {waited : Bool} {link : Option image.HostPfcState} {cursor : U64}
    {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    (step : hears z.image packet (recordIn (recordsOf s.pfc) packet.id.val) s.roce_selective (unrecorded s.pfc) position g a out.bare)
    (linked : Linked packet.id.val s.pfc out.link)
    (prio : scalar.image_flow_priority z.image packet.flow = ok (.Ok class')) (was : scalar.card.waits g = ok waited)
    (seat : scalar.host.reseat node.id out.link class' position waited out.generator = ok (.Ok (), link))
    (sent : scalar.qp.timers node.id a out.token out.tick out.deadline s.next_origin_seq before = ok (.Ok (), cursor, after))
    (run : scalar.host.TransitionState.supersede (back (.Ok (some (position, { SourceTick.view s g z.packets with
        generator := out.generator, pfc := link, selective := out.selective
        port := { (SourceTick.view s g z.packets).port with next_origin_seq := cursor } })))) node.id out.token out.superseded =
      ok y) :
    Reacted hears x { y with mechanism_transitions := transitions } node a packet before after s i g position out link cursor := by
  obtain ⟨ts, rfl, asked⟩ := superseded run
  obtain ⟨hs, put, slots, state⟩ := L.back { SourceTick.view s g z.packets with
    generator := out.generator, pfc := link, selective := out.selective
    port := { (SourceTick.view s g z.packets).port with next_origin_seq := cursor } }
  rw [put] at asked ⊢
  have hosts := C.hosts
  exact
    { host := by rw [← hosts]; exact L.state
      index := by rw [← hosts]; exact L.index
      first := L.first
      generator := L.generator
      step := by rw [← C.net]; exact step
      linked
      placed := ⟨class', waited, by rw [← C.net]; exact prio, was, seat⟩
      hosts := by rw [← hosts]; exact state
      slots := by rw [← hosts]; exact slots
      rest := ⟨z, C, rfl⟩
      sent
      released := by rw [← C.timers]; exact asked }

variable {hears : Hears} {x y w : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
  {before after children : Children} {s : image.HostState} {i : stage_index.HostStageSlot} {g : image.FlowGeneratorState}
  {position : Usize} {out : Reaction} {link : Option image.HostPfcState} {cursor : U64}

/-- The pair that reacts is one of the packet's flow. -/
theorem Reacted.owns {ends : Option image.SwiftHostReceivers}
    (R : Reacted hears x y node a packet before after s i g position out link cursor ends) {net : image.SimulationImage}
    (still : Still net x) : g.flow = packet.flow :=
  found_flow still R.host R.index R.first R.generator

/-! ## The question to the card -/

/-- The events of the call: the timers of the pair, and then the token for the card if there is one. -/
def reactionOps (a : Raw) (out : Reaction) (token : Option event.PayloadId) : List scalar.ChildEmission :=
  asks a.target out.token out.tick out.deadline ++ token.toList.map fun p => ⟨a.target, .TxReady, p, a.key.time_ns⟩

/-- The host after the question. -/
def tokenedAt (s : image.HostState) (token : Option event.PayloadId) (cursor : U64) : image.HostState :=
  { s with tx_ready_pending := s.tx_ready_pending || token.isSome, next_origin_seq := cursor }

/-- **The whole first part of a feedback arrival**, with the question to the card. `t` is the host after it. -/
structure Asked' (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor) (before children : Children)
    (s t : image.HostState) (out : Reaction) (token : Option event.PayloadId) (rows : List Recorded) : Prop where
  call : Answering x y node.state_slot.val a s t none (reactionOps a out token) none
  batch : Batch a s.next_origin_seq before rows t.next_origin_seq children
  wires : rows.map Recorded.wire = emits a s.next_origin_seq.val (reactionOps a out token)
  rings : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
    (row.event.kind = .TxReady ∨ (row.event.kind = .PacingTimer ∨ row.event.kind = .RetransmissionTimeout) ∧
      row.event.payload = out.token)
  released : y.superseded_timers.val = x.superseded_timers.val ++
    (out.superseded.map fun t => (⟨node.id, out.token, t⟩ : scalar.SupersededTimer)).toList
  wrote : Completion.Wrote [.arrived packet a.key .Feedback] x y

/-- **The host asks its card** after the pair reacted. `token` names the packet of `tokenOf`. -/
theorem Reacted.answers {ends : Option image.SwiftHostReceivers}
    (R : Reacted hears x y node a packet before after s i g position out link cursor ends)
    (whole : x.local_node = none) (still : Still x.image x) (owner : node.id = a.target) (named : packet.id = a.payload)
    (flow : out.generator.flow = g.flow) (run : scalar.host.TransitionState.ask_card y node a after = ok (.Ok (), w, children)) :
    ∃ token last rows, let t := tokenedAt (reactedAt s position out link cursor ends) token last
      token.map (·.val) = tokenOf (s.in_service.map (·.val)) s.tx_ready_pending x.image (reactedAt s position out link cursor ends)
        (seenOf w s.queue.contents) (s.queue.contents.map (·.val)) ∧
      Asked' x w node a packet before children s t out token rows := by
  obtain ⟨z, C, rest⟩ := R.rest
  obtain ⟨class', waited, prio, was, seat⟩ := R.placed
  have own := R.owns still
  have inside := (List.getElem?_eq_some_iff.mp R.host).1
  have now : (states y.hosts)[node.state_slot.val]? = some (reactedAt s position out link cursor ends) := by
    rw [R.hosts, List.getElem?_set_self inside]
  have net : y.image = x.image := by rw [rest]; exact C.net
  -- No sender is lost at the card.
  obtain ⟨old, turns⟩ := still.attended.at' (slot := node.state_slot.val) (l := s.generators.val)
    (by rw [senders, List.getElem?_map, R.host]; rfl) (by rw [others, List.getElem?_mapIdx, R.host]; rfl)
  have card := Attended.reseat (net := x.image) (l := s.generators.val) (port := out.link)
    (by rw [R.linked.waiting]; exact old) R.generator flow (own ▸ prio) was seat
  obtain ⟨t, last, token, stored, told, F, send⟩ := ask_at (x := y) (by rw [rest]; exact C.whole.trans whole)
    (by rw [rest]; exact C.store) owner (fun t here => by
      obtain rfl := Option.some.inj (now.symm.trans here)
      rw [net]
      refine ⟨?_, ?_⟩
      · simpa [reactedAt, alloc.vec.Vec.set_val_eq] using card.1
      · simpa [reactedAt, alloc.vec.Vec.set_val_eq] using card.2 _ ((R.linked.turns _).trans turns)) run
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have at' := F.read
  have states' := F.states
  rw [slotted] at at' states'
  obtain rfl := Option.some.inj (now.symm.trans at')
  -- The events.
  have sent := R.sent
  rw [owner] at sent
  obtain ⟨rows, batch, wires, rings⟩ := asked sent
  obtain ⟨count, more⟩ := token_sent send
  have length : cursor.val = s.next_origin_seq.val + (asks a.target out.token out.tick out.deadline).length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  have ready : (token.toList.map fun id => Host.wake { a with payload := id } cursor).map Recorded.wire =
      emits a cursor.val (token.toList.map fun p => (⟨a.target, .TxReady, p, a.key.time_ns⟩ : scalar.ChildEmission)) := by
    cases token <;> rfl
  have packets' : packets w = packets y := by simp only [packets, stored]
  have held : packets y = packets z := by rw [rest]
  refine ⟨token, last, rows ++ token.toList.map fun id => Host.wake { a with payload := id } cursor, ?_, ?_⟩
  · rw [told, net]
    simp only [seenOf, packets']; rfl
  · exact
      { call :=
          { host := R.host
            hosts := by rw [states', R.hosts, List.set_set]; rfl
            slots := F.indices.trans R.slots
            switches := by
              rw [F.switches, F.bytes, F.orders, rest]; exact C.switches
            whole := F.whole.trans (by rw [rest]; exact C.whole.trans whole)
            net := F.net.trans net
            ledger := F.segments.trans (by rw [rest]; exact C.segments)
            flag := F.calm.flag.trans (by rw [rest]; exact C.flag)
            store := by rw [stored, rest]; exact C.store
            stock := ⟨packets z, by rw [← named]; exact C.ends, by simp, packets'.trans held⟩
            lengths := fun p is => by
              have eq : w.packets = z.packets := stored.trans (by rw [rest])
              rw [eq]; exact C.lengths p (by rw [← held, ← packets']; exact is)
            queue := rfl
            paths := (KeepsPaths.around (x := x) (z := x) (w := z) (y := w) C.paths rfl rfl (by rw [F.net, rest]) (by rw [F.choices, rest])
              (by rw [stored, rest])).weaken fun _ => False.elim
            grows := Nat.le_refl _
            busy := rfl
            departed := rfl
            cursor := by
              simp only [reactionOps, List.length_append, List.length_map, ← Nat.add_assoc]
              rw [← length]; exact count }
        batch := batch_append batch more
        wires := by
          rw [List.map_append, wires, ready, reactionOps, emits_append, ← length]
        rings := fun row mem => by
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨target, plain, timer, token⟩ := rings row mem
            exact ⟨target, plain, .inr ⟨timer, token⟩⟩
          · obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
            exact ⟨rfl, rfl, .inl rfl⟩
        released := by rw [F.timers]; exact R.released
        wrote := C.wrote.frame rfl (F.silent.trans (by rw [rest]; rfl)) }

end DispatchProof.HostArm
