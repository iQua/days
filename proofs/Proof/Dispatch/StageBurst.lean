import Proof.Dispatch.TcpBurst
import Proof.Dispatch.StageRelease
import Proof.Dispatch.BbrCalled

/-! # The release of a TCP stage

A TCP sender whose stage starts sends its first window at once. `burst` says that the release
makes one plan of the sender, exactly as `Attempted` describes it, as `Filled` does for a sender with SACK, or as `Poured` does for a sender with BBR. The event that released the
stage is the parent. The release writes its progress row between the plan and its publication. -/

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

/-- **`sack_step` on the shipped code**, for every form of the host store: the step of the host, at the position that the index gives. -/
theorem stepped {x v : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64} {input : scalar.sack.Input}
    {step : scalar.sack.Step} {h : image.HostState} {i : stage_index.HostStageSlot} (whole : x.local_node = none)
    (hostAt : (states x.hosts)[node.state_slot.val]? = some h) (slot : (indices x.hosts)[node.state_slot.val]? = some i)
    (run : scalar.sack.TransitionState.sack_step x node flow now input = ok (.Ok step, v)) :
    ∃ position h1 nodes, nodes.val = x.image.nodes.val.length ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) ∧
      scalar.sack.step { node := node.id, nodes := nodes, flow := flow, now := now } h position input = ok (.Ok step, h1) ∧
      Rehomed x v node.state_slot.val h1 := by
  unfold scalar.sack.TransitionState.sack_step at run
  dsimp only at run
  obtain ⟨nodes, count, run⟩ := bound run
  obtain ⟨⟨r, x1⟩, place, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | Ok o =>
  obtain ⟨⟨hs, rfl, sameS, sameI⟩, finds⟩ := placed_at whole hostAt slot place
  obtain ⟨cf, branch, run⟩ := bound run
  cases same branch
  obtain ⟨r, named, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases o with
  | none =>
    cases same named; cases same branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | some position =>
  cases same named
  cases same branch
  obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok h0 =>
  obtain ⟨at0, put⟩ := state_lent (x := { x with hosts := hs }) whole borrow
  obtain rfl : h0 = h := Option.some.inj (at0.symm.trans (by change (states hs)[_]? = _; rw [sameS]; exact hostAt))
  simp only [uncurry] at run
  obtain ⟨⟨r, h1⟩, step', run⟩ := bound run
  cases same run
  refine ⟨position, h1, nodes, ?_, finds, step', ?_⟩
  swap
  · obtain ⟨hs', eq, lay, own⟩ := put h1
    exact ⟨hs', eq, lay.trans sameI, own.trans (by change (states hs).set _ _ = _; rw [sameS])⟩
  simp only [lift] at count
  cases same count
  simp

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
      ((sacked s.tcp_receivers flow true = false ∧ ¬ WithBbr (scores s.tcp_receivers) flow ∧ ∃ h' g' choice nodes cursor sourced plan' sent ready,
        Attempted SPRAY x y work.node work.parent flow scalar.tcp.Request.START s h' i place g g' choice nodes cursor sourced plan'
          sent ready work.children work2.children) ∨
      (∃ h1 h' nodes step ready,
        TcpBurst.Filled SPRAY x y work.node work.parent flow s h1 h' i place nodes step ready work.children work2.children) ∨
      (WithBbr (scores s.tcp_receivers) flow ∧ ∃ position nodes h1 step, nodes.val = x.image.nodes.val.length ∧
        stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) ∧
        scalar.host.bbr.step { node := work.node.id, nodes := nodes, flow := flow, now := work.parent.key.time_ns } s position .Start = ok (.Ok step, h1) ∧
        ((h1.queue = s.queue ∧ h1.in_service = s.in_service ∧ h1.tx_ready_pending = s.tx_ready_pending ∧ h1.next_origin_seq = s.next_origin_seq) →
          (∀ c ∈ step.departure, c.target = work.node.id ∧ c.kind = .PacingTimer) → step.superseded = none →
          ∃ h' ready, TcpBurst.Poured SPRAY x y work.node work.parent flow s h1 h' i place nodes step ready work.children work2.children))) := by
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
  have hostE : (states hs)[work.node.state_slot.val]? = some s' := by rw [sameS]; exact host
  obtain ⟨r0, asked, act4⟩ := bound act4
  cases r0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at act4
  | Ok hit =>
  have paced := paced_probe (x := { x with hosts := hs }) whole hostE asked
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at act4
  cases hit with
  | true =>
    simp only [ite_true] at act4
    obtain ⟨⟨r2, x4⟩, began, act5⟩ := bound act4
    cases r2 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at act5
    | Ok step =>
    simp only [uncurry, bind_ok] at act5
    cases same act5
    unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish at publish
    obtain ⟨⟨r3, y1, out⟩, install, last⟩ := bound publish
    cases same last
    obtain ⟨position, h1, nodes, size, found, steps, hs3, cs, rfl, lay3, hosts3, gone⟩ := bbr_stepped (x := { x with hosts := hs }) whole hostE
      (by rw [show indices hs = indices x.hosts from congrArg Prod.fst sameI]; exact slot) (OnSpec.Bbr.stepped_ran began)
    have eq := same (found.symm.trans first)
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq
    subst eq
    obtain ⟨hs2, trace, rfl, hosts2, lay2⟩ := row whole
    refine ⟨rfl, rfl, .inr (.inr ⟨paced.mp rfl, position, nodes, h1, step, size, found, steps, fun quiet departs kept => ?_⟩)⟩
    obtain rfl : cs = x.superseded_timers := alloc.vec.Vec.ext _ _ (by rw [gone, kept]; simp)
    obtain ⟨h', ready, left⟩ := poured_on (x := x) (h1 := h1) whole host store owner
      (hosts2.trans (hosts3.trans (by rw [sameS]))) (lay2.trans (lay3.trans sameI)) quiet departs (OnSpec.Bbr.installed_ran install)
    exact ⟨h', ready, { left with index := slot, first := first, board := paced.mp rfl, size := size, steps := steps }⟩
  | false =>
  have free : ¬ WithBbr (scores s'.tcp_receivers) flow := fun is => by cases paced.mpr is
  simp only [Bool.false_eq_true, ite_false] at act4
  obtain ⟨⟨r2, x4⟩, attempts, act5⟩ := bound act4
  clear act4
  cases r2 with
  | Err e => cases same act5
  | Ok plan' =>
  cases same act5
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish at publish
  obtain ⟨⟨r3, y1, out⟩, install, last⟩ := bound publish
  cases same last
  rcases TcpSend.begun attempts with ⟨probe, attempts⟩ | ⟨probe, step, began, rfl⟩
  · obtain ⟨hs2, trace, rfl, hosts2, lay2⟩ := row (planned_whole (x := { x with hosts := hs }) whole attempts)
    obtain ⟨h', i2, position, g2, g', choice, nodes, cursor, sourced, sent, ready, A⟩ :=
      attempted_traced (x := { x with hosts := hs }) whole hostE store owner
        attempts ⟨hs2, trace, rfl, hosts2, lay2⟩ install
    have A := A.moved sameS sameI
    obtain rfl : i2 = i' := Option.some.inj (A.index.symm.trans slot)
    have eq := same (A.first.symm.trans first)
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq
    subst eq
    obtain rfl : g2 = g1 := Option.some.inj (A.generator.symm.trans sender)
    exact ⟨rfl, rfl, .inl ⟨sacked_probe (x := { x with hosts := hs }) whole hostE probe, free, h', g', choice, nodes, cursor, sourced, plan', sent, ready, A⟩⟩
  · obtain ⟨position, h1, nodes, size, found, steps, hs3, rfl, lay3, hosts3⟩ := stepped (x := { x with hosts := hs }) whole hostE
      (by rw [show indices hs = indices x.hosts from congrArg Prod.fst sameI]; exact slot) began
    have eq := same (found.symm.trans first)
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq
    subst eq
    obtain ⟨hs2, trace, rfl, hosts2, lay2⟩ := row whole
    obtain ⟨_, _, _, _, quiet⟩ := TcpTimeout.first_sender steps
    obtain ⟨h', ready, left⟩ := installed_on (x := x) (h1 := h1) whole host store owner
      (hosts2.trans (hosts3.trans (by rw [sameS]))) (lay2.trans (lay3.trans sameI)) quiet install
    exact ⟨rfl, rfl, .inr (.inl ⟨h1, h', nodes, step, ready,
      { left with
        index := slot, first := first, board := sacked_probe (x := { x with hosts := hs }) whole hostE probe, free := free, size := size
        steps := steps }⟩)⟩

/-- The rows of a wake, a retransmission timer and a departure have the parts of their proposals. -/
private theorem proposals {a : Raw} {ops : List scalar.ChildEmission} {rows : List Recorded} {seq : Nat}
    (wires : rows.map Recorded.wire = emits a seq ops)
    (named : ∀ o ∈ ops, o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout ∨ o.kind = .PacingTimer)
    (all : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout ∨ row.event.kind = .PacingTimer)) :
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
  rcases which with k | k | k <;> rcases which' with k' | k' | k' <;> rw [k, k'] at same' ⊢ <;> cases same'

section
variable {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {h h1 h' : image.HostState}
  {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {ops : List scalar.ChildEmission} {blank out : Children}

/-- **The segments of the window are stored**, and no other packet changes. -/
theorem Installed.holds (A : Installed SPRAY x y node a h h1 h' plan sent ready ops blank out) : Holds' x y a plan.packets.val where
  store := A.store
  fresh p mem := ⟨A.absent p mem, by rw [A.enters]; exact TcpSend.Enter.here mem A.distinct⟩
  kept id other := by
    rw [A.enters]
    refine TcpSend.Enter.other fun mem => ?_
    obtain ⟨p, inside, eq⟩ := List.mem_map.mp mem
    exact other p inside eq
  distinct := A.distinct
  lengths := A.lengths

/-- **The events of the window**: the timer that the sender arms, the wake of an idle transmitter, and the next departure of a sender
    with BBR. -/
theorem Installed.writes (A : Installed SPRAY x y node a h h1 h' plan sent ready ops blank out)
    (named : ∀ o ∈ ops, o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout ∨ o.kind = .PacingTimer) :
    Writes a h.next_origin_seq h'.next_origin_seq blank out ops := by
  obtain ⟨rows, batch, wires, all⟩ := A.sends
  exact ⟨rows, batch, wires, proposals wires named all⟩

theorem window_kinds {node : event.NodeId} {flow : event.FlowId} {now next : U64} {g : image.FlowGeneratorState} {ps : List image.PacketDescriptor}
    {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} {tick : Option (event.PayloadId × U64)} :
    ∀ o ∈ (windowOf node flow now g next ps timer ready tick).ops, o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout ∨ o.kind = .PacingTimer := by
  cases timer <;> cases ready <;> cases tick <;> simp [windowOf, Begun.ops, Begun.op, ringing, TcpBurst.ticking]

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
    (counted : Counted sel g) (agrees : Boarded [g] (scores s.tcp_receivers)) (on : keep flow = true) (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (sole : ∀ g1 ∈ s.generators.val, g1.flow = flow → g1 = g)
    (older : ∀ o ∈ s.queue.contents, o.val % x.image.nodes.val.length = work.node.id.val →
      o.val / x.image.nodes.val.length < s.next_payload_seq.val)
    (prepare : scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare x work flow = ok (.Ok plan, x1, work1))
    (row : x1.local_node = none → Traced x1 x2)
    (publish : scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish SPRAY x2 work1 plan = ok (.Ok (), y, work2)) :
    work1 = work ∧ work2 = { work with children := work2.children } ∧
      ∃ m port q cursor timer ready tick, m = windowOf work.node.id flow work.parent.key.time_ns m.sender m.next m.burst timer ready tick ∧
        TcpBurst.Bursts work.node.id x.image.nodes.val.length flow work.parent.key.time_ns g m.sender s.next_payload_seq m.next
          (TcpBurst.portOf keep x s) port m.burst timer ready tick ∧
        let s' := { s with generators := s.generators.set place m.sender, next_payload_seq := m.next, queue := q
                           tx_ready_pending := port.wake, sourced_packets := port.sourced, next_origin_seq := cursor
                           tcp_receivers := rescored port.boards s.tcp_receivers }
        port = TcpBurst.portOf keep y s' ∧
        Rewritten x y work.node.state_slot.val s' i (drawing SPRAY m.burst) m.burst ∧ Holds' x y work.parent m.burst ∧
        Writes work.parent s.next_origin_seq cursor work.children work2.children m.ops ∧
        TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments m.burst := by
  obtain ⟨one, two, way⟩ := burst whole store owner host slot first sender kind prepare row publish
  -- The part that does not depend on the rule of the window.
  have all : ∀ {h1 h' : image.HostState} {g' : image.FlowGeneratorState} {plan' : scalar.TcpSendPlan} {sent ready ops tick},
      Installed SPRAY x y work.node work.parent s h1 h' plan' sent ready ops work.children work2.children →
      ops = ringing work.node.id work.parent.key.time_ns plan'.timer ready ++ (tick.map (TcpBurst.ticking work.node.id)).toList →
      TcpBurst.Bursts work.node.id x.image.nodes.val.length flow work.parent.key.time_ns g g' s.next_payload_seq h'.next_payload_seq
        (TcpBurst.portOf keep x s) (TcpBurst.portOf keep y h') plan'.packets.val plan'.timer ready tick →
      { s with generators := s.generators.set place g', next_payload_seq := h'.next_payload_seq, queue := h'.queue
               tx_ready_pending := h'.tx_ready_pending, sourced_packets := h'.sourced_packets, next_origin_seq := h'.next_origin_seq
               tcp_receivers := rescored (scores h'.tcp_receivers) s.tcp_receivers } = h' →
      TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments plan'.packets.val →
      ∃ m port q cursor timer ready tick, m = windowOf work.node.id flow work.parent.key.time_ns m.sender m.next m.burst timer ready tick ∧
        TcpBurst.Bursts work.node.id x.image.nodes.val.length flow work.parent.key.time_ns g m.sender s.next_payload_seq m.next
          (TcpBurst.portOf keep x s) port m.burst timer ready tick ∧
        let s' := { s with generators := s.generators.set place m.sender, next_payload_seq := m.next, queue := q
                           tx_ready_pending := port.wake, sourced_packets := port.sourced, next_origin_seq := cursor
                           tcp_receivers := rescored port.boards s.tcp_receivers }
        port = TcpBurst.portOf keep y s' ∧
        Rewritten x y work.node.state_slot.val s' i (drawing SPRAY m.burst) m.burst ∧ Holds' x y work.parent m.burst ∧
        Writes work.parent s.next_origin_seq cursor work.children work2.children m.ops ∧
        TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments m.burst := by
    intro h1 h' g' plan' sent ready ops tick A rings B row N
    refine ⟨windowOf work.node.id flow work.parent.key.time_ns g' h'.next_payload_seq plan'.packets.val plan'.timer ready tick,
      TcpBurst.portOf keep y h', h'.queue, h'.next_origin_seq, plan'.timer, ready, tick, rfl, B, ?_⟩
    have slots : indices y.hosts = (indices x.hosts).set work.node.state_slot.val i := by
      refine (congrArg Prod.fst A.slots).trans ?_
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp slot
      exact ((congrArg _ value.symm).trans (List.set_getElem_self inside)).symm
    have shows : ops = (windowOf work.node.id flow work.parent.key.time_ns g' h'.next_payload_seq plan'.packets.val plan'.timer ready tick).ops := by
      rw [rings]; cases tick <;> rfl
    subst shows
    have writes := A.writes window_kinds
    intro s'
    have here : s' = h' := row
    clear_value s'
    subst here
    exact ⟨rfl, ⟨A.hosts, slots, congrArg Prod.snd A.slots, A.injects, A.books, A.other⟩, A.holds, writes, N⟩
  have rings : ∀ {timer ready}, TcpSend.issues work.parent timer ready =
      ringing work.node.id work.parent.key.time_ns timer ready ++ (Option.map (TcpBurst.ticking work.node.id) none).toList := by
    intro timer ready; unfold TcpSend.issues ringing; rw [owner]; simp
  -- A waiting packet is older than each new segment.
  have away : ∀ {ps : List image.PacketDescriptor}, (∀ p ∈ ps, p.id.val % x.image.nodes.val.length = work.node.id.val ∧
      s.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length) → ∀ o ∈ s.queue.contents, ∀ p ∈ ps, o.val ≠ p.id.val := by
    intro ps new o waits p mem eq
    obtain ⟨home, least⟩ := new p mem
    have below := older o waits (by rw [eq]; exact home)
    rw [eq] at below
    omega
  rcases way with ⟨plain, free, h', g', choice, nodes, cursor, sourced, plan', sent, ready, A⟩ | ⟨h1, h', nodes, step, ready, A⟩ |
    ⟨_, position, nodes, h1, step, size, found, steps, pour⟩
  · refine ⟨one, two, all A.toInstalled rings (A.bursts on sorted plain free (away fun p mem => ?_)) ?_
      (A.notes sorted own counted kind fun g1 mem t1 kind1 same' => by
        obtain rfl := sole g1 mem same'
        rw [kind] at kind1; cases kind1; rfl)⟩
    · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨⟨c, number, issue⟩, _⟩ := (TcpMade.prepared A.prepares).1.each i _ (List.getElem?_eq_getElem inside)
      have id := DispatchProof.made issue
      have number : c.val = s.next_payload_seq.val + i := number
      rw [A.size] at id
      rw [id]
      dsimp only
      rw [idOf_mod low, idOf_div low]
      exact ⟨rfl, by omega⟩
    · obtain ⟨q, pending, seq, shape⟩ := A.row
      rw [shape]
      simp only [rescored_self]
  · obtain ⟨k, g', s0, m, s1, zs, B⟩ := TcpTimeout.first_window (fun k t' at' kind' => by
      obtain rfl := Option.some.inj (at'.symm.trans sender)
      have := (TcpCounts.counted_tcp kind').mp counted
      exact ⟨this.1.within, this.1.valid.mss⟩) A.steps
    obtain rfl : k = g := Option.some.inj (B.sender.symm.trans sender)
    have small : work.node.id.val < nodes.val := by rw [A.size]; exact low
    refine ⟨one, two, all A.toInstalled rings (A.bursts B (away fun p mem => ?_)) ?_ ?_⟩
    · have := B.numbered small mem
      rw [A.size] at this
      exact ⟨this.1, this.2.1⟩
    · obtain ⟨table, senders, gens, cursor, sourced, board, set, frame⟩ := B.frame
      obtain ⟨q, pending, seq, shape⟩ := A.port
      obtain rfl : gens = s.generators.set place g' := alloc.vec.Vec.ext _ _ (by rw [set]; simp)
      rw [shape, frame]
      simp only [board, rescored, scores, Option.map_some, Option.getD_some]
    · rw [A.segments]; exact .refl _ _ _
  · obtain rfl : position = place := by simpa using same (found.symm.trans first)
    have T := ((TcpCounts.counted_tcp kind).mp counted).1
    obtain ⟨b, o, segments, rfl, rfl, _, W, _, kept⟩ := BbrCall.start_went sender own kind T.valid (fun e is => (T.timer e is).1) agrees steps
    have frame := W.left.frame
    obtain ⟨h', ready, A⟩ := pour (by rw [frame]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun c is => by rw [(W.departs is).1]; exact ⟨rfl, rfl⟩) kept
    have small : work.node.id.val < nodes.val := by rw [size]; exact low
    obtain ⟨tick, departs, B⟩ := A.bursts (keep := keep) W (away fun p mem => by
      have := W.numbered small mem
      rw [show ({ node := work.node.id, nodes := nodes, flow := flow, now := work.parent.key.time_ns } : scalar.tcp.Source).nodes = nodes from rfl, size] at this
      exact ⟨this.1, this.2.1⟩)
    refine ⟨one, two, all A.toInstalled (tick := tick) ?_ B ?_ (by rw [A.segments]; exact .refl _ _ _)⟩
    · rw [rings, departs]; simp
    · obtain ⟨q, pending, seq, shape⟩ := A.port
      obtain ⟨t, bbr, entries⟩ := W.rows.bbr
      rw [shape, frame]
      simp only [BbrProof.Host.place, W.rows.mode, rescored, scores, Option.getD_some, Option.map_some, BbrProof.Host.tableOf]

end DispatchProof.HostArm
