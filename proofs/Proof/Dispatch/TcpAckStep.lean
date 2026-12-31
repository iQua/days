import Proof.Dispatch.TcpAck
import Proof.Dispatch.TcpAckCounts

/-! # The protocol step of a TCP sender that receives an acknowledgment

`Credits` is what an acknowledgment does to the host of its sender, as a function of the
host's row and the packet that the run brings. `advanced` says that the shipped handler takes
this step, and what it leaves of the host. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpSend (ledger issues)
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-- The search for a SACK row reads the host. -/
theorem sacked_host {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {sender hit : Bool} (whole : x.local_node = none)
    (run : scalar.sack.TransitionState.sack_endpoint x node flow sender = ok (.Ok hit)) :
    ∃ s, (states x.hosts)[node.state_slot.val]? = some s ∧ sacked s.tcp_receivers flow sender = hit := by
  have look := run
  unfold scalar.sack.TransitionState.sack_endpoint at look
  obtain ⟨r, read, look⟩ := bound look
  cases r with
  | Err _ => cases same look
  | Ok h => exact ⟨h, state_read whole read, sacked_probe whole (state_read whole read) run⟩

/-- The plan of a sender. `state'` and `segments` are its new private state and ledger, `ps` the
    segments that join the queue, `timer` the timer that it arms, and `ready` the packet that
    wakes the transmitter. -/
def advances (input : RoleState (family (Role Kept)) .host) (a : Raw) (state' : image.HostState)
    (segments : TcpLedger.Table) (ps : List image.PacketDescriptor) (timer : Option image.TcpTimerState)
    (ready : Option event.PayloadId) : Plan Kept :=
  let p := input.privateState
  let l := line a.key.time_ns (input.serviceQueue, p.waiting) ps
  { rest := { p.rest with state := state', segments := segments.entries }, wake := p.wake || ready.isSome
    waiting := l.2, join := ⟨false, ps.map (·.id.val), [], [], l.1⟩, ops := issues a timer ready
    ends := some .Feedback }

/-- The timer that an acknowledgment releases. -/
def freed (note : scalar.tcp.Feedback) : Option ArmedTimer :=
  note.superseded.map fun t => ⟨.tcp t.attempt.val, t.deadline_ns.val⟩

/-- **The sender reads the acknowledgment.** `brings` is the packet of the event, fixed by the
    run. The first sender of the flow takes it, and the ledger drops the acknowledged segments. -/
structure TcpHears (brings : Raw → image.PacketDescriptor → Prop) (k : Kept) (a : Raw) (packet : image.PacketDescriptor)
    (header : image.TcpAckHeader) (flow : image.FlowDescriptor) (i : stage_index.HostStageSlot) (position : Usize)
    (g g' : image.FlowGeneratorState) (note : scalar.tcp.Feedback) (l : TcpLedger.Table) : Prop where
  brought : brings a packet
  kind : packet.kind = .TcpAck header
  route : scalar.image_flow k.net packet.flow = ok (.Ok flow)
  index : k.index = some i
  first : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index)
  sender : k.state.generators.val[position.val]? = some g
  step : scalar.tcp.feedback flow.dctcp a.target a.key packet.flow (heard flow.dctcp packet header) true g =
    ok (.Ok note, g')
  cleared : Cleared ⟨k.segments⟩ l packet.flow note.through

/-- **What a TCP acknowledgment does to its host.** Every step is a shipped function. If the
    sender asks for segments, it plans them, they join the queue, it arms its timer, and an idle
    transmitter wakes up. The step also tells what it read: the packet and its header, the place of the host, the senders
    after the acknowledgment, and what the sender reported. -/
inductive Credits (brings : Raw → image.PacketDescriptor → Prop) (input : RoleState (family (Role Kept)) .host)
    (a : Raw) : image.PacketDescriptor → image.TcpAckHeader → stage_index.HostStageSlot → alloc.vec.Vec image.FlowGeneratorState →
      scalar.tcp.Feedback → Plan Kept → Option ArmedTimer → Prop
  | rests {packet header flow i position g g' note l}
      (hears : TcpHears brings input.privateState.rest a packet header flow i position g g' note l)
      (silent : note.request = none) :
      Credits brings input a packet header i (input.privateState.rest.state.generators.set position g') note (advances input a { input.privateState.rest.state with
        generators := input.privateState.rest.state.generators.set position g' } l [] none none) (freed note)
  | sends {packet header flow i position g g' note l r choice g'' cursor sourced plan} {nodes : U64} {sent : TcpLedger.Table}
      {ready : Option event.PayloadId}
      (hears : TcpHears brings input.privateState.rest a packet header flow i position g g' note l)
      (asks : note.request = some r)
      (chooses : scalar.tcp.select ledger l packet.flow r.retry = ok (.Ok choice))
      (many : nodes.val = input.privateState.rest.net.nodes.val.length)
      (prepares : scalar.tcp.prepare { node := a.target, nodes := nodes, flow := packet.flow, now := a.key.time_ns } g'
        input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets choice r.fill
        r.reserved = ok (.Ok plan, g'', cursor, sourced))
      (records : scalar.tcp.record_attempts ledger l plan.packets.deref = ok (.Ok (), sent))
      (wakes : ready.map (·.val) = TcpTimeout.wakes input.committedService input.privateState.wake
        (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) plan.packets.val).1) :
      Credits brings input a packet header i (input.privateState.rest.state.generators.set position g') note (advances input a { input.privateState.rest.state with
        generators := (input.privateState.rest.state.generators.set position g').set position g''
        next_payload_seq := cursor, sourced_packets := sourced } sent plan.packets.val plan.timer ready) (freed note)

/-- The wake after an acknowledgment names a packet of the queue. -/
theorem Credits.names {brings : Raw → image.PacketDescriptor → Prop} {input : RoleState (family (Role Kept)) .host} {a : Raw}
    {packet header i gs note} {plan : Plan Kept} {timer : Option ArmedTimer} (one : Credits brings input a packet header i gs note plan timer) :
    ∀ o ∈ plan.ops, o.kind = .TxReady → o.payload.val ∈ plan.join.queue := by
  cases one with
  | rests => intro o inside; simp [advances, issues] at inside
  | sends _ _ _ _ _ _ wakes => exact TcpTimeout.names_queue wakes

theorem Cleared.once {l l1 l2 : TcpLedger.Table} {flow : event.FlowId} {k : Option U64} (one : Cleared l l1 flow k)
    (two : Cleared l l2 flow k) : l1 = l2 := by
  cases k with
  | none => exact one.trans two.symm
  | some k =>
    have := same (Eq.trans (Eq.symm one) two)
    simpa using this

theorem TcpHears.once {brings : Raw → image.PacketDescriptor → Prop} (single : ∀ a p q, brings a p → brings a q → p = q)
    {k : Kept} {a : Raw} {packet packet' header header' flow flow' i i' position position' g h g' h' note note' l l'}
    (one : TcpHears brings k a packet header flow i position g g' note l)
    (two : TcpHears brings k a packet' header' flow' i' position' h h' note' l') :
    packet = packet' ∧ header = header' ∧ i = i' ∧ position = position' ∧ g' = h' ∧ note = note' ∧ l = l' := by
  obtain rfl := single _ _ _ one.brought two.brought
  obtain rfl : header = header' := by simpa using one.kind.symm.trans two.kind
  obtain rfl : flow = flow' := by simpa using one.route.symm.trans two.route
  obtain rfl := Option.some.inj (one.index.symm.trans two.index)
  obtain rfl : position = position' := by simpa using one.first.symm.trans two.first
  obtain rfl := Option.some.inj (one.sender.symm.trans two.sender)
  obtain ⟨rfl, rfl⟩ : note = note' ∧ g' = h' := by simpa using one.step.symm.trans two.step
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, one.cleared.once two.cleared⟩

/-- **The row, the event and the packet fix the step.** -/
theorem Credits.once {brings : Raw → image.PacketDescriptor → Prop} (single : ∀ a p q, brings a p → brings a q → p = q)
    {input : RoleState (family (Role Kept)) .host} {a : Raw} {packet packet' header header' i i' gs gs' note note'}
    {plan plan' : Plan Kept} {timer timer' : Option ArmedTimer} (one : Credits brings input a packet header i gs note plan timer)
    (two : Credits brings input a packet' header' i' gs' note' plan' timer') :
    packet = packet' ∧ header = header' ∧ i = i' ∧ gs = gs' ∧ note = note' ∧ plan = plan' ∧ timer = timer' := by
  cases one with
  | rests H silent =>
    cases two with
    | rests H' _ => obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.once single H'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | sends H' asks =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.once single H'
      rw [silent] at asks; cases asks
  | sends H asks chooses many prepares records wakes =>
    cases two with
    | rests H' silent =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.once single H'
      rw [silent] at asks; cases asks
    | sends H' asks' chooses' many' prepares' records' wakes' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.once single H'
      obtain rfl := Option.some.inj (asks.symm.trans asks')
      have e := same (chooses.symm.trans chooses')
      simp only [core.result.Result.Ok.injEq] at e
      subst e
      obtain rfl := UScalar.eq_of_val_eq (many.trans many'.symm)
      have e := same (prepares.symm.trans prepares')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have e := same (records.symm.trans records')
      simp only [Prod.mk.injEq, true_and] at e
      subst e
      obtain rfl := Option.map_injective (fun a b h => UScalar.eq_of_val_eq h) (wakes.trans wakes'.symm)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **What the acknowledgment and the sender's answer leave of its host.** `w` is the state after the end of the packet,
    and `y` the one before any stage starts. `s'` is the host in `y`, `g2` its
    sender, `ps` the segments, `timer` the armed timer and `ready` the packet that wakes the
    transmitter. `b` has the tables of the stages. -/
structure Outcome (SPRAY : Bool) (brings : Raw → image.PacketDescriptor → Prop) (sentBits : SentBits) (x w y : Rust)
    (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor) (header : image.TcpAckHeader) (s s' : image.HostState)
    (i : stage_index.HostStageSlot) (b : Board)
    (position : Usize) (g' g2 : image.FlowGeneratorState) (note : scalar.tcp.Feedback)
    (ps : List image.PacketDescriptor) (timer : Option image.TcpTimerState) (ready : Option event.PayloadId)
    (blank out : Children) : Prop where
  moved : HostMoved x y node.state_slot.val s' { i with index := b.index }
  shape : ∃ gs c v q pending seq, s' = { s with
    generators := gs, stages := b.stages, next_payload_seq := c, sourced_packets := v, queue := q, tx_ready_pending := pending
    next_origin_seq := seq }
  sender : s'.generators = s.generators.set position g2
  wake : s'.tx_ready_pending = (s.tx_ready_pending || ready.isSome)
  ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets w)
  holds : Holds' w y a ps
  joined : (∀ o ∈ s.queue.contents, ∀ p ∈ ps, o.val ≠ p.id.val) →
    (s'.queue.contents.map (·.val), (s'.queue.contents.map (·.val)).map (seesIn (packets y))) =
      line a.key.time_ns (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn (packets w))) ps
  own : ∀ p ∈ ps, p.ecn_marked = false ∧ sends s p.flow = true ∧ kindOf p.kind = .data
  aside : TcpLedger.Aside packet.flow x.tcp_sent_segments.entries y.tcp_sent_segments.entries
  sorted : TcpLedger.Ordered y.tcp_sent_segments.entries
  /-- The end of the packet keeps the paths, and with spraying each segment then gets its path. -/
  paths : KeepsPaths x w
  injects : DrawsAll w y (drawing SPRAY ps)
  /-- The packet is recorded as feedback, and then each new segment. -/
  books : Completion.Wrote (.arrived packet a.key .Feedback :: ps.map .sourced) x y
  /-- A packet that is stored before and after the call is no new one. -/
  stays : ∀ p, packets y p ≠ none → packets x p ≠ none → packets w p ≠ none
  grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val
  writes : Writes a s.next_origin_seq s'.next_origin_seq blank out (issues a timer ready)
  timers : y.superseded_timers.val = x.superseded_timers.val ++ (note.superseded.map (cancelled node.id)).toList
  /-- Either the acknowledgment asks for nothing, or `prepare` made the plan. -/
  plans : (note.request = none ∧ g2 = g' ∧ timer = none) ∨
    ∃ (nodes : U64) (r : scalar.tcp.Request) (choice : Option (U64 × U64)) (v v' : U64) (plan : scalar.TcpSendPlan),
      note.request = some r ∧ nodes.val = x.image.nodes.val.length ∧ plan.timer = timer ∧
      scalar.tcp.prepare { node := a.target, nodes := nodes, flow := packet.flow, now := a.key.time_ns } g' s.next_payload_seq v
        choice r.fill r.reserved = ok (.Ok plan, g2, s'.next_payload_seq, v')
  /-- The segments are recorded, and lie within the flow. -/
  logs : ∀ g t, s.generators.val[position.val]? = some g → g.flow = packet.flow → g.kind = .Tcp t →
    Counted s.roce_selective g' → fixedOf g' = fixedOf g → (Idle g → note.request = none) →
    TcpLedger.Logs s x.tcp_sent_segments y.tcp_sent_segments ps
  adds : TcpLedger.Adds x.tcp_sent_segments y.tcp_sent_segments ps
  minted : ∀ p ∈ ps, p.id.val % x.image.nodes.val.length = a.target.val ∧
    s.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
    p.id.val / x.image.nodes.val.length < s'.next_payload_seq.val
  /-- The step of the sender. It does not read the stages. -/
  step :
    let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s)
    Credits brings input a packet header i (s.generators.set position g') note (advances input a (erase { s' with stages := s.stages }) (TcpLedger.slice (sends s) y.tcp_sent_segments)
      ps timer ready) (freed note)

/-- The part of a host in a ledger, after an acknowledgment. -/
theorem Cleared.kept {l l' : TcpLedger.Table} {flow : event.FlowId} {k : Option U64} (cleared : Cleared l l' flow k)
    (sorted : TcpLedger.Ordered l.entries) :
    TcpLedger.Aside flow l.entries l'.entries ∧ TcpLedger.Ordered l'.entries ∧
      ∀ keep : event.FlowId → Bool, keep flow = true → Cleared (TcpLedger.slice keep l) (TcpLedger.slice keep l') flow k := by
  cases k with
  | none => obtain rfl : l' = l := cleared; exact ⟨.refl _ _, sorted, fun _ _ => rfl⟩
  | some k =>
    obtain ⟨aside, sorted'⟩ := TcpLedger.acknowledged sorted cleared
    exact ⟨aside, sorted', fun _ on => TcpLedger.acknowledged_slice on sorted cleared⟩

theorem Cleared.within {l l' : TcpLedger.Table} {flow f : event.FlowId} {k : Option U64} {total : U64}
    (cleared : Cleared l l' flow k) (old : TcpLedger.Within f total l) : TcpLedger.Within f total l' := by
  cases k with
  | none => obtain rfl : l' = l := cleared; exact old
  | some k => exact TcpLedger.acknowledged_within old cleared

theorem Cleared.adds {l l' : TcpLedger.Table} {flow : event.FlowId} {k : Option U64} (cleared : Cleared l l' flow k) :
    TcpLedger.Adds l l' [] := by
  cases k with
  | none => obtain rfl : l' = l := cleared; exact .refl _ _
  | some k => exact TcpLedger.acknowledged_adds cleared

/-- **The shipped handler takes the step `Credits`.** Three premises hold in a run: a new id is
    not the one of the arriving packet (`differs`), the end of that packet changes no waiting packet
    (`stays`), and the waiting packets are older than the host's counter (`older`). -/
theorem advanced {SPRAY : Bool} {brings : Raw → image.PacketDescriptor → Prop} {x w z y : Rust}
    {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor} {header : image.TcpAckHeader}
    {flow : image.FlowDescriptor} {s : image.HostState} {i : stage_index.HostStageSlot} {b : Board} {position : Usize}
    {g g' : image.FlowGeneratorState} {note : scalar.tcp.Feedback} {blank out : Children}
    (C : Credited flow.dctcp x w z node a packet header s i b position g g' note)
    (after : Refills SPRAY z y node a packet.flow note blank out) (whole : x.local_node = none)
    (own : node.id = a.target) (named : packet.id = a.payload) (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (mine : g.flow = packet.flow) (kept : g'.flow = g.flow) (low : a.target.val < x.image.nodes.val.length)
    (differs : ∀ p, p % x.image.nodes.val.length = a.target.val →
      s.next_payload_seq.val ≤ p / x.image.nodes.val.length → p ≠ a.payload.val)
    (stays : ∀ m, StoreSpec.drop (packets x) a.payload.val false = .ok m → ∀ o ∈ s.queue.contents,
      seesIn m o.val = seesIn (packets x) o.val)
    (older : ∀ o ∈ s.queue.contents, o.val % x.image.nodes.val.length = a.target.val →
      o.val / x.image.nodes.val.length < s.next_payload_seq.val)
    (brought : brings a packet) (kind : packet.kind = .TcpAck header)
    (route : scalar.image_flow x.image packet.flow = ok (.Ok flow)) :
    ∃ s' g2 ps timer ready, Outcome SPRAY brings sentBits x w y node a packet header s s' i b position g' g2 note ps timer ready blank out := by
  obtain ⟨T, index, first, generator, step, ⟨hs, rs, cs, l, rfl, state, slots, form⟩, _, _, tables, cleared, cancels, logged⟩ := C
  have on : sends s packet.flow = true :=
    List.any_eq_true.mpr ⟨g, List.mem_of_getElem? generator, by simp [mine]⟩
  obtain ⟨aside, sorted', sliced⟩ := cleared.kept sorted
  have there := (List.getElem?_eq_some_iff.mp T.host).1
  have hears : TcpHears brings (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s).rest a packet
      header flow i position g g' note (TcpLedger.slice (sends s) l) :=
    { brought := brought, kind := kind, route := route, index := index, first := first, sender := generator
      step := own ▸ step, cleared := sliced _ on }
  unfold Refills at after
  cases asks : note.request with
  | none =>
    rw [asks] at after
    obtain ⟨rfl, rfl⟩ := after
    refine ⟨{ s with generators := s.generators.set position g', stages := b.stages }, g', [], none, none, ?_⟩
    exact
      { moved := ⟨state, slots, form, T.whole, T.net, T.switches.1, T.switches.2.1, T.switches.2.2, T.flag⟩
        ends := named ▸ T.ends, holds := ⟨T.store, by simp, fun _ _ => rfl, by simp, rfl⟩, joined := fun _ => rfl, own := by simp
        aside := aside, sorted := sorted', paths := T.paths, injects := by rw [drawing_nil]; exact ⟨rfl, rfl⟩, books := logged.frame rfl rfl, stays := fun _ now _ => now, grows := Nat.le_refl _
        shape := ⟨_, _, _, _, _, _, rfl⟩, sender := rfl, wake := by simp
        writes := ⟨[], .nil .., rfl, rfl⟩
        timers := cancels
        plans := .inl ⟨asks, rfl, rfl⟩
        logs := fun g t at' flow kind _ _ _ within => .inr ⟨_, g, t, at', kind, flow ▸ aside, sorted',
          cleared.within (within _ g t at' kind), by simp⟩
        adds := cleared.adds
        minted := by simp
        step := .rests hears asks }
  | some r =>
    rw [asks] at after
    obtain ⟨plan, v, prepare, install⟩ := after
    let h : image.HostState := { s with generators := s.generators.set position g', stages := b.stages }
    have hostZ : (states hs)[node.state_slot.val]? = some h := by rw [state, List.getElem?_set_self there]
    obtain ⟨h', i', position', g1, g2, choice, nodes, cursor, sourced, sent, ready, A⟩ :=
      attempted (by exact T.whole.trans whole) (by exact hostZ) (by exact T.store) own prepare install
    obtain ⟨q, pending, seq, rfl⟩ := A.row
    have there' := (List.getElem?_eq_some_iff.mp index).1
    obtain rfl : i' = { i with index := b.index } := by
      have at' : (indices hs)[node.state_slot.val]? = some i' := A.index
      rw [slots, List.getElem?_set_self there'] at at'
      exact (Option.some.inj at').symm
    obtain rfl : position' = position := by
      have one := first_position_of A.first
      rw [show b.index.generators_by_flow = i.index.generators_by_flow from tables.table] at one
      simpa using one.symm.trans (first_position_of first)
    obtain rfl : g1 = g' := by
      have at' : (s.generators.set position' g').val[position'.val]? = some g1 := A.generator
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1] at at'
      exact (Option.some.inj at').symm
    have prepares := A.prepares
    rw [own] at prepares
    have size : nodes.val = x.image.nodes.val.length := A.size.trans (by rw [T.net])
    obtain ⟨made, flow2⟩ := TcpMade.prepared prepares
    have minted : ∀ p ∈ plan.packets.val, p.id.val % x.image.nodes.val.length = a.target.val ∧
        s.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
        p.id.val / x.image.nodes.val.length < cursor.val := by
      intro p mem
      obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨⟨c, count, issue⟩, _⟩ := made.each j _ (List.getElem?_eq_getElem lt)
      have id := DispatchProof.made issue
      have used : cursor.val = s.next_payload_seq.val + plan.packets.val.length := made.used
      have count : c.val = s.next_payload_seq.val + j := count
      rw [id, size, idOf_mod low, idOf_div low]
      exact ⟨rfl, by omega, by omega⟩
    have fromFlow : ∀ p ∈ plan.packets.val, p.flow = packet.flow ∧ (∃ h, p.kind = .TcpData h) ∧ p.ecn_marked = false := by
      intro p mem
      obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
      exact (made.each j _ (List.getElem?_eq_getElem lt)).2
    have records : scalar.tcp.record_attempts ledger l plan.packets.deref = ok (.Ok (), sent) := A.records
    have planned : ∀ p ∈ plan.packets.deref.val, p.flow = packet.flow :=
      fun p mem => (fromFlow p (by simpa [alloc.vec.Vec.deref] using mem)).1
    obtain ⟨aside2, sorted2⟩ := TcpLedger.recorded_attempts sorted' planned records
    obtain ⟨_, net, switches, bytes, orders, timers, flag⟩ := A.other
    have grows : s.next_payload_seq.val ≤ cursor.val := by have := made.used; dsimp only [h] at this; omega
    have segments : y.tcp_sent_segments = sent := A.segments
    have enters : packets y = TcpSend.Enter a.key.time_ns (packets w) plan.packets.val := A.enters
    have waits := A.line
    have absent : ∀ p ∈ plan.packets.val, packets w p.id.val = none := A.absent
    have writes : (s.generators.set position' g1).set position' g2 = s.generators.set position' g2 :=
      alloc.vec.Vec.ext _ _ (by simp only [alloc.vec.Vec.set_val_eq, List.set_set])
    refine ⟨{ h with
      generators := h.generators.set position' g2, next_payload_seq := cursor, sourced_packets := sourced
      queue := q, tx_ready_pending := pending, next_origin_seq := seq }, g2, plan.packets.val, plan.timer, ready, ?_⟩
    refine
      { moved := ⟨?_, (congrArg Prod.fst A.slots).trans slots, (congrArg Prod.snd A.slots).trans form,
          A.other.1.trans T.whole, net.trans T.net, switches.trans T.switches.1, bytes.trans T.switches.2.1,
          orders.trans T.switches.2.2, flag.trans T.flag⟩
        ends := named ▸ T.ends, holds := ⟨A.holds.store, A.holds.fresh, A.holds.kept, A.holds.distinct, A.holds.lengths⟩, joined := waits
        own := fun p mem => ?_
        aside := segments ▸ aside.trans aside2, sorted := segments ▸ sorted2
        paths := T.paths, injects := A.injects.before rfl rfl, books := .trans (es := [.arrived packet a.key .Feedback]) logged (A.books.frame rfl rfl), stays := fun p stored was => ?_, grows := grows
        shape := ⟨_, _, _, _, _, _, rfl⟩, sender := writes, wake := A.wake.2
        writes := A.writes (by intro o is; unfold issues at is; generalize plan.timer = timer at is; cases timer <;> cases ready <;> simp at is <;> rcases is with rfl | rfl <;> simp)
        timers := by rw [timers]; exact cancels
        plans := .inr ⟨_, r, _, _, _, plan, asks, size, rfl, prepares⟩
        logs := fun g t at' flow kind counted fixed silent within => by
          obtain ⟨t1, kind1, total1⟩ := TcpCounts.same_total fixed kind
          have old := cleared.within (within _ g t at' kind)
          have new := TcpCounts.plans (l := l) (flow := g.flow) counted kind1 (total1 ▸ old) (flow ▸ A.chooses) prepares
          rw [total1] at new
          rw [segments]
          exact .inr ⟨_, g, t, at', kind, flow ▸ aside.trans aside2, sorted2,
            TcpLedger.recorded_within old (fun p mem => new p (by simpa [alloc.vec.Vec.deref] using mem)) records,
            fun p mem => ⟨(fromFlow p mem).1.trans flow.symm, new p mem,
              fun idle => by have := silent idle; rw [asks] at this; cases this⟩⟩
        adds := by rw [segments]; exact cleared.adds.trans (by
          have fresh := TcpLedger.recorded_adds records
          rw [show plan.packets.deref.val = plan.packets.val from by simp [alloc.vec.Vec.deref]] at fresh
          exact fresh)
        minted := minted
        step := ?_ }
    · refine A.hosts.trans ?_
      change (states hs).set _ _ = _
      rw [state, List.set_set]
    · obtain ⟨own', ⟨header, data⟩, unmarked⟩ := fromFlow p mem
      exact ⟨unmarked, own' ▸ on, by rw [data]; rfl⟩
    · -- A packet that is stored before and after the call is not a new one, so it is stored in `w`.
      by_cases new : p ∈ plan.packets.val.map (·.id.val)
      · obtain ⟨q, inside, rfl⟩ := List.mem_map.mp new
        obtain ⟨home, low', _⟩ := minted q inside
        have other : packets w q.id.val = packets x q.id.val :=
          drop_other T.ends (by rw [named]; exact differs _ home low')
        exact other ▸ was
      · rwa [enters, TcpSend.Enter.other new] at stored
    · rw [segments]
      refine .sends hears asks ((TcpLedger.select_slice on l _).trans A.chooses) size prepares
        (TcpLedger.recorded_slice sorted' planned on records) (A.wake.1.trans ?_)
      have away := waits fun o mem p inside eq => by
        obtain ⟨home, low', _⟩ := minted p inside
        rw [← eq] at home low'
        exact absurd (older o mem home) (Nat.not_lt.mpr low')
      have was : (s.queue.contents.map (·.val)).map (seesIn (packets w)) =
          (s.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun o mem => ?_
        exact (stays _ (named ▸ T.ends) o mem).trans (seesIn_table sentBits x o.val).symm
      have away : _ = line a.key.time_ns (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn (packets w)))
        plan.packets.val := away
      rw [was] at away
      exact congrArg (TcpTimeout.wakes _ _) (congrArg Prod.fst away)

end DispatchProof.HostArm
