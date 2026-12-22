import Proof.Dispatch.TcpBurst
import Proof.Dispatch.StageRelease

/-! # The release of a TCP stage

A TCP sender whose stage starts sends its first window at once. `burst` says that the release
makes one plan of the sender, exactly as `Attempted` describes it, with the event that released the
stage as the parent. The release writes its progress row between the plan and its publication. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- The host store in another form with the same rows. -/
theorem Attempted.moved {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {request : scalar.tcp.Request} {h h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize}
    {g g' : image.FlowGeneratorState} {choice : Option (U64 × U64)} {nodes cursor sourced : U64}
    {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {blank out : Children}
    {hs} (step : Attempted SPRAY { x with hosts := hs } y node a flow request h h' i position g g' choice nodes cursor sourced
      plan sent ready blank out) (sameS : states hs = states x.hosts) (sameI : layout hs = layout x.hosts) :
    Attempted SPRAY x y node a flow request h h' i position g g' choice nodes cursor sourced plan sent ready blank out :=
  { step with
    index := by have := step.index; rwa [show indices hs = indices x.hosts from congrArg Prod.fst sameI] at this
    hosts := step.hosts.trans (by rw [sameS])
    slots := step.slots.trans sameI
    injects := step.injects.before rfl rfl
    books := step.books.frame rfl rfl }

/-- A plan leaves the whole state of a run whole. -/
theorem planned_whole {x v : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64} {request : scalar.tcp.Request}
    {plan : scalar.TcpSendPlan} (whole : x.local_node = none)
    (prepare : scalar.host.TransitionState.prepare_tcp_attempts x node flow now request = ok (.Ok plan, v)) : v.local_node = none := by
  obtain ⟨choice, w, sent, _, planned, _, rfl⟩ := TcpSend.prepared prepare
  unfold scalar.host.TransitionState.plan_tcp_attempts at planned
  obtain ⟨_, _, planned⟩ := bound planned
  obtain ⟨_, _, planned⟩ := bound planned
  obtain ⟨⟨r1, back⟩, source, planned⟩ := bound planned
  dsimp only at planned
  cases r1 with
  | Err e => cases same planned
  | Ok o =>
  cases o with
  | none => cases same planned
  | some p =>
  obtain ⟨position, view⟩ := p
  obtain ⟨h0, i, g, L, rfl⟩ := lent whole source
  obtain ⟨⟨r2, g', cursor, sourced⟩, _, planned⟩ := bound planned
  cases same planned
  obtain ⟨hs, eq, _⟩ := L.back { SourceTick.view h0 g x.packets with
    generator := g', next_payload_seq := cursor, sourced_packets := sourced }
  exact (congrArg (fun z : Rust => z.local_node) eq).trans whole

/-- **The release of a stage whose sender is TCP.** `prepare` plans the first window, and `publish`
    sends it after the progress row. -/
theorem burst {SPRAY : Bool} {x x1 x2 y : Rust} {work work1 work2 : scalar.stage.Work} {flow : event.FlowId}
    {plan : scalar.stage.Publication} {s : image.HostState} {i : stage_index.HostStageSlot} {place : Usize}
    {g : image.FlowGeneratorState} {t : image.TcpGenerator}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (owner : work.node.id = work.parent.target)
    (host : (states x.hosts)[work.node.state_slot.val]? = some s)
    (slot : (indices x.hosts)[work.node.state_slot.val]? = some i)
    (first : stage_index.HostStageIndex.first_generator i.index flow = ok (some place, i.index))
    (sender : s.generators.val[place.val]? = some g) (kind : g.kind = .Tcp t)
    (prepare : scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare x work flow = ok (.Ok plan, x1, work1))
    (row : x1.local_node = none → Traced x1 x2)
    (publish : scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish SPRAY x2 work1 plan = ok (.Ok (), y, work2)) :
    work1 = work ∧ work2 = { work with children := work2.children } ∧
      ∃ h' g' choice nodes cursor sourced plan' sent ready, plan = .Tcp plan' ∧
        Attempted SPRAY x y work.node work.parent flow scalar.tcp.Request.START s h' i place g g' choice nodes cursor sourced plan'
          sent ready work.children work2.children := by
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare at prepare
  obtain ⟨⟨r, x3⟩, act, run1⟩ := bound prepare
  clear prepare
  cases same run1
  unfold scalar.host.TransitionState.activate_wrapped_stage at act
  obtain ⟨⟨r1, back⟩, lend, act1⟩ := bound act
  clear act
  cases r1 with
  | Err e => cases same act1
  | Ok p =>
  obtain ⟨v, index0⟩ := p
  obtain ⟨s', i', host', slot', rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  obtain rfl : s' = s := Option.some.inj (host'.symm.trans host)
  obtain rfl : i' = i := Option.some.inj (slot'.symm.trans slot)
  simp only [uncurry] at act1
  rw [first, bind_ok] at act1
  obtain ⟨g1, look, act3⟩ := bound act1
  clear act1
  obtain ⟨stage, record, act4⟩ := bound act3
  clear act3
  rw [gens] at look
  obtain rfl : g1 = g := Option.some.inj ((Route.slice_at look).symm.trans sender)
  have opens : scalar.stage.opening g1.kind stage = ok (some .Tcp) := by
    unfold scalar.stage.opening; rw [kind]
  rw [opens, bind_ok] at act4
  dsimp only at act4
  obtain ⟨hs, eq, own, slots, form⟩ := put v.generators v.stages v.next_payload_seq v.next_origin_seq i'.index
  have eq' : back (.Ok (v, i'.index)) = { x with hosts := hs } := eq
  rw [eq'] at act4
  have sameS : states hs = states x.hosts := by
    refine own.trans ?_
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp host
    rw [gens, vstages, payload, seq]
    exact (congrArg _ value.symm).trans (List.set_getElem_self inside)
  have sameI : layout hs = layout x.hosts := by
    refine Prod.ext (slots.trans ?_) form
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp slot
    exact (congrArg _ value.symm).trans (List.set_getElem_self inside)
  obtain ⟨⟨r2, x4⟩, attempts, act5⟩ := bound act4
  clear act4
  cases r2 with
  | Err e => cases same act5
  | Ok plan' =>
  cases same act5
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish at publish
  obtain ⟨⟨r3, y1, out⟩, install, last⟩ := bound publish
  cases same last
  obtain ⟨hs2, trace, rfl, hosts2, lay2⟩ := row (planned_whole (x := { x with hosts := hs }) whole attempts)
  obtain ⟨h', i2, position, g2, g', choice, nodes, cursor, sourced, sent, ready, A⟩ :=
    attempted_traced (x := { x with hosts := hs }) whole (by change (states hs)[_]? = _; rw [sameS]; exact host) store owner
      attempts ⟨hs2, trace, rfl, hosts2, lay2⟩ install
  have A := A.moved sameS sameI
  obtain rfl : i2 = i' := Option.some.inj (A.index.symm.trans slot)
  have eq := same (A.first.symm.trans first)
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq
  subst eq
  obtain rfl : g2 = g1 := Option.some.inj (A.generator.symm.trans sender)
  exact ⟨rfl, rfl, h', g', choice, nodes, cursor, sourced, plan', sent, ready, rfl, A⟩

/-- The rows of a wake and of a retransmission timer have the parts of their proposals. -/
private theorem proposals {a : Raw} {ops : List scalar.ChildEmission} {rows : List Recorded} {seq : Nat}
    (wires : rows.map Recorded.wire = emits a seq ops)
    (named : ∀ o ∈ ops, o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout)
    (all : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout)) :
    rows.map proposed = ops.map fun o => (o.target, o.kind, o.payload, o.time_ns, false) := by
  have count : rows.length = ops.length := by simpa [emits] using congrArg List.length wires
  refine List.ext_getElem (by simpa using count) fun i one two => ?_
  simp only [List.length_map] at one two
  have here := congrArg (·[i]?) wires
  simp only [emits, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem one, List.getElem?_eq_getElem two,
    Option.map_some, Option.some.injEq, Recorded.wire, EventProof.wire, EventProof.key] at here
  obtain ⟨_, plain, which⟩ := all _ (List.getElem_mem one)
  have which' := named _ (List.getElem_mem two)
  simp only [DaysExecutor.Event.mk.injEq, DaysExecutor.EventKey.mk.injEq] at here
  obtain ⟨⟨time, _, _, _⟩, target, same', payload, _⟩ := here
  simp only [List.getElem_map, proposed, Prod.mk.injEq]
  refine ⟨UScalar.eq_of_val_eq target, ?_, UScalar.eq_of_val_eq payload, UScalar.eq_of_val_eq time, plain⟩
  rcases which with k | k <;> rcases which' with k' | k' <;> rw [k, k'] at same' ⊢ <;> cases same'

section
variable {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
  {request : scalar.tcp.Request} {h h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize}
  {g g' : image.FlowGeneratorState} {choice : Option (U64 × U64)} {nodes cursor sourced : U64}
  {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {blank out : Children}

/-- **The segments of the window are stored**, and no other packet changes. -/
theorem Attempted.holds (A : Attempted SPRAY x y node a flow request h h' i position g g' choice nodes cursor sourced plan sent ready
    blank out) : Holds' x y a plan.packets.val where
  store := A.store
  fresh p mem := ⟨A.absent p mem, by rw [A.enters]; exact TcpSend.Enter.here mem A.distinct⟩
  kept id other := by
    rw [A.enters]
    refine TcpSend.Enter.other fun mem => ?_
    obtain ⟨p, inside, eq⟩ := List.mem_map.mp mem
    exact other p inside eq
  distinct := A.distinct

/-- **The events of the window**: the timer that the sender arms, then the wake of an idle
    transmitter. -/
theorem Attempted.writes (A : Attempted SPRAY x y node a flow request h h' i position g g' choice nodes cursor sourced plan sent ready
    blank out) : Writes a h.next_origin_seq h'.next_origin_seq blank out (TcpSend.issues a plan.timer ready) := by
  obtain ⟨rows, batch, wires, all⟩ := A.sends
  refine ⟨rows, batch, wires, proposals wires (fun o mem => ?_) all⟩
  simp only [TcpSend.issues, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at mem
  rcases mem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact .inr rfl
  · exact .inl rfl

end

/-- **One TCP stage starts**, on the shipped code. The step on the sending side is `Bursts`. The other
    parts say what the call did to the state, the store, the events and the table of segments.
    `sole` says that the host has one sender of the flow, and `older` that the id of each waiting packet of
    this host is below the counter. -/
theorem burst_took {SPRAY : Bool} {sel} {x x1 x2 y : Rust} {work work1 work2 : scalar.stage.Work} {flow : event.FlowId}
    {plan : scalar.stage.Publication} {s : image.HostState} {i : stage_index.HostStageSlot} {place : Usize}
    {g : image.FlowGeneratorState} {t : image.TcpGenerator} {keep : event.FlowId → Bool}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (owner : work.node.id = work.parent.target) (low : work.node.id.val < x.image.nodes.val.length)
    (host : (states x.hosts)[work.node.state_slot.val]? = some s)
    (slot : (indices x.hosts)[work.node.state_slot.val]? = some i)
    (first : stage_index.HostStageIndex.first_generator i.index flow = ok (some place, i.index))
    (sender : s.generators.val[place.val]? = some g) (kind : g.kind = .Tcp t) (own : g.flow = flow)
    (counted : Counted sel g) (on : keep flow = true) (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (sole : ∀ g1 ∈ s.generators.val, g1.flow = flow → g1 = g)
    (older : ∀ o ∈ s.queue.contents, o.val % x.image.nodes.val.length = work.node.id.val →
      o.val / x.image.nodes.val.length < s.next_payload_seq.val)
    (prepare : scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare x work flow = ok (.Ok plan, x1, work1))
    (row : x1.local_node = none → Traced x1 x2)
    (publish : scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish SPRAY x2 work1 plan = ok (.Ok (), y, work2)) :
    work1 = work ∧ work2 = { work with children := work2.children } ∧
      ∃ m port q cursor timer ready, m = windowOf work.node.id flow work.parent.key.time_ns m.sender m.next m.burst timer ready ∧
        TcpBurst.Bursts work.node.id x.image.nodes.val.length flow work.parent.key.time_ns g m.sender s.next_payload_seq m.next
          (TcpBurst.portOf keep x s) port m.burst timer ready ∧
        let s' := { s with generators := s.generators.set place m.sender, next_payload_seq := m.next, queue := q
                           tx_ready_pending := port.wake, sourced_packets := port.sourced, next_origin_seq := cursor }
        port = TcpBurst.portOf keep y s' ∧
        Rewritten x y work.node.state_slot.val s' i (drawing SPRAY m.burst) m.burst ∧ Holds' x y work.parent m.burst ∧
        Writes work.parent s.next_origin_seq cursor work.children work2.children m.rings ∧
        TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments m.burst := by
  obtain ⟨one, two, h', g', choice, nodes, cursor, sourced, plan', sent, ready, _, A⟩ :=
    burst whole store owner host slot first sender kind prepare row publish
  refine ⟨one, two, windowOf work.node.id flow work.parent.key.time_ns g' h'.next_payload_seq plan'.packets.val plan'.timer ready,
    TcpBurst.portOf keep y h', h'.queue, h'.next_origin_seq, plan'.timer, ready, rfl, ?_⟩
  have apart : ∀ o ∈ s.queue.contents, ∀ p ∈ plan'.packets.val, o.val ≠ p.id.val := by
    intro o waits p mem eq
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨⟨c, number, issue⟩, _⟩ := (TcpMade.prepared A.prepares).1.each i _ (List.getElem?_eq_getElem inside)
    have id := DispatchProof.made issue
    have number : c.val = s.next_payload_seq.val + i := number
    rw [A.size] at id
    have below := older o waits (by rw [eq, id]; exact idOf_mod low)
    rw [eq, id] at below
    dsimp only at below
    rw [idOf_div low] at below
    omega
  have B := A.bursts on sorted apart
  have row : { s with generators := s.generators.set place g', next_payload_seq := h'.next_payload_seq, queue := h'.queue
                      tx_ready_pending := h'.tx_ready_pending, sourced_packets := h'.sourced_packets
                      next_origin_seq := h'.next_origin_seq } = h' := by
    obtain ⟨q, pending, seq, shape⟩ := A.row
    rw [shape]
  have slots : indices y.hosts = (indices x.hosts).set work.node.state_slot.val i := by
    refine (congrArg Prod.fst A.slots).trans ?_
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp slot
    exact ((congrArg _ value.symm).trans (List.set_getElem_self inside)).symm
  have writes := A.writes
  rw [show TcpSend.issues work.parent plan'.timer ready = ringing work.node.id work.parent.key.time_ns plan'.timer ready by
    unfold TcpSend.issues ringing; rw [owner]] at writes
  refine ⟨B, ?_⟩
  intro s'
  have here : s' = h' := row
  clear_value s'
  subst here
  exact ⟨rfl, ⟨A.hosts, slots, congrArg Prod.snd A.slots, A.injects, A.books, A.other⟩, A.holds, writes,
    A.notes sorted own counted kind fun g1 mem t1 kind1 same' => by
      obtain rfl := sole g1 mem same'
      rw [kind] at kind1; cases kind1; rfl⟩

end DispatchProof.HostArm
