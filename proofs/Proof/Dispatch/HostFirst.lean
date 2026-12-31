import Proof.Dispatch.BbrCalled
import Proof.Dispatch.BbrStart
import Proof.Dispatch.HostInjected
import Proof.Dispatch.SackBegin
import Proof.Dispatch.SackRow
import Proof.Dispatch.TcpInside

/-! # A TCP sender's first segment, in rows

`first_left` proves `Left` for `host_tcp_initial_send`: the arriving segment waits,
the sender fills its window, the ledger records every segment, and the timer and
the wake go out. All of it follows from the success of the call. A sender with a SACK row takes the SACK step for its
window, and the ledger keeps its rows (`way`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children
open TcpTimeout (sends)

/-- `tcp::initial` on the host's own sender. -/
theorem charged {x y : Rust} {node : image.NodeDescriptor} {now : U64} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} {position : Usize} {t : scalar.HostTables} (whole : x.local_node = none)
    (table : tableOf x.hosts = some t)
    (run : scalar.host.TransitionState.tcp_initial x node now packet header position = ok (.Ok (), y)) :
    ∃ h h' g g' v, t.states.val[node.state_slot.val]? = some h ∧ h.generators.val[position.val]? = some g ∧
      scalar.tcp.initial node.id now packet header g h.sourced_packets = ok (.Ok (), g', v) ∧
      Stored h h' position { view h g x.packets with generator := g', sourced_packets := v } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.tcp_initial at run
  obtain ⟨⟨r, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err e => cases same run
  | Ok v =>
  obtain ⟨h, g, hostAt, generatorAt, rfl, put⟩ := viewed whole table source
  obtain ⟨⟨r, g', v⟩, step, run⟩ := bound run
  cases same run
  obtain ⟨h', stored, moved⟩ := put { view h g x.packets with generator := g', sourced_packets := v }
  exact ⟨h, h', g, g', v, hostAt, generatorAt, step, stored, moved⟩

/-- The row that was just written. -/
private theorem wrote {states' states : List image.HostState} {slot : Nat} {h : image.HostState}
    (put : states' = states.set slot h) (fits : slot < states.length) : states'[slot]? = some h := by
  rw [put]; exact List.getElem?_set_self fits

/-- A queue's head, as an id of the queue. -/
private theorem headed {q : List event.PayloadId} {l : List Nat} (same : q.map (·.val) = l) :
    q.head?.map (·.val) = l.head? := by rw [← same, List.head?_map]

private theorem first_waiting (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) :
    alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head q =
      ok q.contents.head? := by
  unfold alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head
    alloc.collections.vec_deque.VecDeque.front
  rw [bind_ok]
  cases q.contents.head? <;> rfl

/-- A store with the layout of a table is this table with other hosts. -/
private theorem as_table {store hs : scalar.HostStore} {t : scalar.HostTables} (table : tableOf store = some t) (same' : layout hs = layout store) :
    ∃ states', hs = retable store { t with states := states' } ∧ states'.val = states hs := by
  cases store <;> cases table <;> cases hs <;> simp [layout, tabled, indices, swiftTables] at same'
  · rename_i u
    exact ⟨u.states, by cases u; simp only [retable] at *; rw [alloc.vec.Vec.ext _ _ same'], rfl⟩
  · rename_i _ s
    exact ⟨s.tables.states, by
      obtain ⟨⟨u1, u2⟩, u3⟩ := s
      simp only [retable] at *
      rw [alloc.vec.Vec.ext _ _ same'.1, alloc.vec.Vec.ext _ _ same'.2], rfl⟩

/-- **A TCP sender's first segment.** `counted` is about the counters of the senders before the call. -/
theorem first_left {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {before out : Children}
    {t : scalar.HostTables} (inv : Inv x.packets)
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = a.target)
    (low : a.target.val < x.image.nodes.val.length) (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    {h : image.HostState} (hostAt : t.states.val[node.state_slot.val]? = some h)
    (away : a.payload ∉ h.queue.contents) (older : Older x a h)
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x a.payload.val = some e)
    (indexed : ∀ {q g}, SourceTick.Finds t node.state_slot.val e.descriptor.flow q → h.generators.val[q.val]? = some g →
      g.flow = e.descriptor.flow)
    {position : Usize} {header : image.TcpDataHeader}
    (found : SourceTick.Finds t node.state_slot.val e.descriptor.flow position) (kind : e.descriptor.kind = .TcpData header)
    (counted : ∀ g ∈ h.generators.val, Counted h.roce_selective g) (boards : Boarded h.generators.val (scores h.tcp_receivers))
    (run : scalar.host.TransitionState.host_packet_arrival SPRAY x node a before = ok (.Ok (), y, out)) :
    ∃ h' b, Left SPRAY x y t node.state_slot.val a e h h' b before out := by
  obtain ⟨e', w, stored', ⟨ps, rfl⟩, inv', count', lengths', entries', case⟩ := Arrival.arrived inv whole table run
  obtain rfl := Option.some.inj (stored.symm.trans stored')
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id inv stored)
  have fits := (List.getElem?_eq_some_iff.mp hostAt).1
  have others : ∀ p, p ≠ a.payload.val → packets { x with packets := ps } p = packets x p := by
    intro p ne
    have := congrFun entries' p
    rwa [StoreSpec.Map.put, if_neg ne] at this
  have here : packets { x with packets := ps } a.payload.val = some { e with sourceTime := some a.key.time_ns.val } := by
    have := congrFun entries' a.payload.val
    rwa [StoreSpec.Map.put, if_pos rfl] at this
  have position' : ∀ {q}, SourceTick.Finds t node.state_slot.val e.descriptor.flow q → q = position := by
    rintro q ⟨i, index, look⟩
    obtain ⟨i', index', look'⟩ := found
    obtain rfl := Option.some.inj (index.symm.trans index')
    have := same (look.symm.trans look')
    simpa using this
  cases case with
  | preloaded none' =>
    obtain ⟨i, index, look⟩ := none'
    obtain ⟨i', index', look'⟩ := found
    obtain rfl := Option.some.inj (index.symm.trans index')
    have := same (look.symm.trans look')
    simp at this
  | constant q found' plain => exact absurd kind (plain header)
  | tcp q found' header' kind' run =>
  obtain rfl := position' found'
  obtain rfl := image.PacketKind.TcpData.inj (kind.symm.trans kind')
  obtain ⟨s1, seeded, sprayer1, b1, c, first, injects1, wait, log, books1, launch⟩ := TcpSend.started run
  -- The sender charges the segment.
  obtain ⟨h0, h1, g, g1, v1, at0, generatorAt, initial, ⟨⟨gens1, rfl⟩, set1⟩, states1, rfl, put1⟩ :=
    charged (x := { x with packets := ps }) whole table first
  obtain rfl := Option.some.inj (hostAt.symm.trans at0)
  have at1 := wrote put1 fits
  -- The segment waits in the queue.
  obtain ⟨h1', q1, at1', order1, states2, rfl, put2⟩ := TcpSend.enqueued
    (x := { x with packets := ps, hosts := retable x.hosts { t with states := states1 }, tcp_sent_segments := seeded, spray := sprayer1 })
    (t := { t with states := states1 }) whole (tableOf_retable _ _) (TcpSend.reads_of inv') wait
  obtain rfl := Option.some.inj (at1'.symm.trans at1)
  obtain ⟨summary, observed, departures, mechanism, rfl⟩ := log
  have at2' := wrote put2 (List.getElem?_eq_some_iff.mp at1).1
  have flowG := indexed found generatorAt
  have mine := List.mem_of_getElem? generatorAt
  have on : sends h e.descriptor.flow = true := List.any_eq_true.mpr ⟨g, mine, by simp [flowG]⟩
  obtain ⟨_, flow1⟩ := TcpMade.started initial
  obtain ⟨t0, kind0, starts, size0⟩ := TcpCounts.started initial
  obtain ⟨counted1, fixed1⟩ := TcpCounts.initial (counted g mine) initial
  obtain ⟨t1, kind1, total1⟩ := TcpCounts.same_total fixed1 kind0
  have tallies1 := ((TcpCounts.counted_tcp kind1).mp counted1).1
  have within0 := ((TcpCounts.counted_tcp kind0).mp (counted g mine)).1.within
  -- The probe reads the row of the host.
  have probed : ∀ {hit}, scalar.sack.TransitionState.sack_endpoint { x with packets := ps, hosts := retable x.hosts { t with states := states1 } } node
      e.descriptor.flow true = ok (.Ok hit) → sacked (erase h).tcp_receivers e.descriptor.flow true = hit := fun run => by
    rw [show (erase h).tcp_receivers = withoutOptions h.tcp_receivers from rfl, sacked_withoutOptions]
    exact sacked_probe (x := { x with packets := ps, hosts := retable x.hosts { t with states := states1 } })
      (s := { h with generators := gens1, sourced_packets := v1 }) whole (by rw [states_retable]; exact at1) run
  let c : Rust := { x with
    packets := ps, hosts := retable x.hosts { t with states := states2 }, tcp_sent_segments := seeded, spray := sprayer1, summary := summary
    observed_packets := observed, departures := departures, mechanism_transitions := mechanism }
  have rowC : (states c.hosts)[node.state_slot.val]? = some { h with generators := gens1, sourced_packets := v1, queue := q1 } := by
    change (states (retable _ _))[_]? = _; rw [states_retable]; exact at2'
  have scoresE : scores (erase h).tcp_receivers = scores h.tcp_receivers := scores_withoutOptions _
  -- **The sender fills its window**, by the ordinary plan, by the SACK step or by the step of BBR.
  have way : ∃ (w : Rust) (step : scalar.host.bbr.Step) (gens3 : alloc.vec.Vec image.FlowGeneratorState) (rows3 : image.TcpReceivers) (cursor v2 : U64)
      (states3 : alloc.vec.Vec image.HostState) (sent : TcpLedger.Table),
      w = { x with
        packets := ps, hosts := retable x.hosts { t with states := states3 }, tcp_sent_segments := sent, spray := sprayer1, summary := summary
        observed_packets := observed, departures := departures, mechanism_transitions := mechanism } ∧
      OnSpec.Bbr.Installed SPRAY w node a step before y out ∧
      (∀ c ∈ step.departure, c.target = node.id ∧ c.kind = .PacingTimer ∧ (e.descriptor.flow, c.payload) ∈ tickersOf (scores h.tcp_receivers)) ∧
      states3.val = states2.val.set node.state_slot.val
        { h with generators := gens3, tcp_receivers := rows3, next_payload_seq := cursor, sourced_packets := v2, queue := q1 } ∧
      gens3.val.map (·.flow) = h.generators.val.map (·.flow) ∧ optionsOf rows3 = optionsOf h.tcp_receivers ∧
      (∀ p ∈ step.plan.packets.val, p.id.val % x.image.nodes.val.length = a.target.val ∧
        h.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧ p.id.val / x.image.nodes.val.length < cursor.val) ∧
      h.next_payload_seq.val ≤ cursor.val ∧
      (∀ p ∈ step.plan.packets.val, p.flow = e.descriptor.flow ∧ (∃ h, p.kind = .TcpData h) ∧ p.ecn_marked = false) ∧
      TcpLedger.Aside e.descriptor.flow x.tcp_sent_segments.entries sent.entries ∧
      TcpLedger.Adds x.tcp_sent_segments sent (e.descriptor :: step.plan.packets.val) ∧
      ((∀ header, e.descriptor.kind = .TcpData header → ∀ g ∈ h.generators.val, g.flow = e.descriptor.flow →
          ∀ t, g.kind = .Tcp t → 1 ≤ e.descriptor.size_bytes.val) → TcpLedger.Logs h x.tcp_sent_segments sent step.plan.packets.val) ∧
      ∀ sb (ready : Option event.PayloadId),
        ready.map (·.val) = (if h.in_service.isNone && !h.tx_ready_pending then
          (line a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
            (e.descriptor :: step.plan.packets.val)).1.head? else none) →
        Sources (hostOf sb x node.state_slot.val h) a e.descriptor
          ⟨erase { h with generators := gens3, tcp_receivers := rows3, next_payload_seq := cursor, sourced_packets := v2 },
            sent.entries.filter fun s => sends h s.1, step.plan.packets.val, [], TcpSend.issues a step.plan.timer ready ++ step.departure.toList⟩ := by
    have flowed : ∀ {gens3 : alloc.vec.Vec image.FlowGeneratorState} {g2 : image.FlowGeneratorState}, gens3.val = h.generators.val.set q.val g2 →
        g2.flow = g.flow → gens3.val.map (·.flow) = h.generators.val.map (·.flow) := by
      intro gens3 g2 gens flow
      rw [gens, List.map_set, flow]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_set]
      split
      · rename_i here; subst here
        obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp generatorAt
        simp [fits, at']
      · rfl
    rcases launch with ⟨asked, _, plan, way, install⟩ | ⟨asked, keeps, probe, launched⟩
    rotate_left
    · -- BBR takes its own step.
      simp only [retable_retable] at asked launched
      have on : WithBbr (scores h.tcp_receivers) e.descriptor.flow := (paced_probe (x := c) whole rowC asked).mp rfl
      obtain rfl : seeded = x.tcp_sent_segments := by
        rcases probe with probe | probe
        · exact keeps probe
        · obtain ⟨rows, host, row, is, bbr, inside⟩ := paced_row.mp on
          obtain ⟨b, board, _⟩ := ((boards rows is).2.2 host bbr).2 g mine t0 row kind0 (by rw [flowG]; exact inside)
          have hit := probed probe
          rw [show (erase h).tcp_receivers = withoutOptions h.tcp_receivers from rfl, sacked_withoutOptions,
            sacked_sender.mpr ⟨rows, b, is, flowG ▸ board⟩] at hit
          cases hit
      obtain ⟨step, v, S, I⟩ := OnSpec.Bbr.event_ran launched
      obtain ⟨_, i, there, slot⟩ : ∃ s i, (states c.hosts)[node.state_slot.val]? = some s ∧ (indices c.hosts)[node.state_slot.val]? = some i := by
        obtain ⟨_, _, _, _, _, _, _, place, _⟩ := S
        exact position_there (x := c) whole place
      obtain ⟨q', h3, nodes, size, finds, took, hs, cs, rfl, slots, stored3, cancels⟩ := bbr_stepped (x := c) whole rowC slot S
      have table' : t.indices.val[node.state_slot.val]? = some i := by
        change (indices (retable _ _))[_]? = _ at slot; rw [indices_retable] at slot; exact slot
      obtain rfl := position' (q := q') ⟨i, table', finds⟩
      have size : nodes.val = x.image.nodes.val.length := size
      have small : node.id.val < nodes.val := by rw [size, owner]; exact low
      have here1 : gens1.val[q'.val]? = some g1 := by
        rw [show gens1.val = _ from set1, List.getElem?_set_self (List.getElem?_eq_some_iff.mp generatorAt).1]
      have own1 : g1.flow = e.descriptor.flow := flow1.trans flowG
      obtain ⟨_, s, s1, kindS, kindS1, next, shape⟩ := first_charged initial
      obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindS.symm.trans kind0)
      obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindS1.symm.trans kind1)
      obtain ⟨t0, kindS2, _, size1⟩ := TcpCounts.started initial
      obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindS2.symm.trans kind0)
      obtain ⟨r, o, segments, rfl, rfl, W, una, none'⟩ := BbrCall.first_went (host := { h with generators := gens1, sourced_packets := v1, queue := q1 })
        here1 own1 kind1 kind0 flowG within0 (by rw [next, size1]) shape (fun e is => (tallies1.timer e is).1) (BbrCall.lone_boarded boards mine) took
      obtain rfl : cs = x.superseded_timers := by
        apply alloc.vec.Vec.ext
        rw [cancels, none']; simp [c]
      obtain ⟨states3, eq3, put3⟩ := as_table (tableOf_retable x.hosts { t with states := states2 }) slots
      have mode : h.tcp_receivers = .WithSack r.table := W.rows.mode
      obtain ⟨gen', row', b', n, m, eq1, erased⟩ := BbrCall.start_framed (host2 := { erase h with generators := gens1, sourced_packets := v1 })
        (live := ⟨[]⟩) W.rows rfl rfl rfl (by simp only [erase, mode, withoutOptions]) took
      have leaves : ∀ c ∈ step.departure, c.target = node.id ∧ c.kind = .PacingTimer ∧ (e.descriptor.flow, c.payload) ∈ tickersOf (scores h.tcp_receivers) :=
        fun c is => by
          obtain ⟨eq, mem⟩ := W.departs is
          rw [eq]; exact ⟨rfl, rfl, mem⟩
      have used := W.used
      refine ⟨_, step, h3.generators, h3.tcp_receivers, h3.next_payload_seq, h3.sourced_packets, states3, x.tcp_sent_segments, ?_, I, leaves, ?_, ?_, ?_, fun p mem => ?_, ?_,
        fun p mem => ⟨(W.each mem).1, (W.each mem).2.1, (W.each mem).2.2.1⟩, .refl _ _, .refl _ _, fun _ within => ?_, fun sb ready head => ?_⟩
      · rw [eq3]; simp only [c, retable_retable]
      · rw [put3, stored3]
        change (states (retable _ _)).set _ _ = _
        rw [states_retable, eq1]; rfl
      · exact flowed (g2 := gen') (gens3 := h3.generators) (by rw [eq1]; exact (alloc.vec.Vec.set_val_eq ..).trans (by rw [show gens1.val = _ from set1, List.set_set])) (by
          have := W.place.position
          rw [eq1] at this
          change (gens1.set q' gen').val[q'.val]? = _ at this
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here1).1] at this
          exact (congrArg (·.flow) (Option.some.inj this)).trans (W.flow.trans flow1))
      · rw [eq1]; change optionsOf (.WithSack _) = _; rw [mode]; rfl
      · have := W.numbered small mem
        rw [size, owner] at this; exact this
      · change h.next_payload_seq.val ≤ _
        have : h3.next_payload_seq.val = h.next_payload_seq.val + _ := used
        omega
      · exact .inr ⟨_, g, t0, generatorAt, kind0, .refl _ _, sorted, within _ g t0 generatorAt kind0,
          fun p mem => ⟨(W.each mem).1.trans flowG.symm, total1 ▸ (W.each mem).2.2.2, fun idle => by
            rw [TcpCounts.scheduled initial] at idle; cases idle⟩⟩
      · obtain ⟨i, index, look⟩ := found
        rw [owner] at initial erased
        have eq : erase { h with generators := h3.generators, tcp_receivers := h3.tcp_receivers, next_payload_seq := h3.next_payload_seq, sourced_packets := h3.sourced_packets } =
            BbrProof.Host.place { node := node.id, nodes := nodes, flow := e.descriptor.flow, now := a.key.time_ns }
              { erase h with generators := gens1, sourced_packets := v1 } q' { r with table := { r.table with live := ⟨[]⟩ } } ⟨[]⟩ gen' b' row' n m := by
          rw [eq1]; rfl
        exact .paced (st := hostOf sb x node.state_slot.val h) (charged := gens1)
          ⟨i, (index_host sb table h).trans index, look⟩ kind (by change WithBbr (scores (erase h).tcp_receivers) _; rw [scoresE]; exact on) generatorAt initial size own1 set1
          (by rw [eq]; exact erased) (fun c is => ⟨(leaves c is).1.trans owner, (leaves c is).2.1⟩)
          (by rw [idle_host, waiting_sees]; exact head)
    simp only [retable_retable] at asked
    have free : ¬WithBbr (scores (erase h).tcp_receivers) e.descriptor.flow := by
      rw [scoresE]; exact fun on => Bool.false_ne_true ((paced_probe (x := c) whole rowC asked).mpr on)
    rcases way with ⟨probe, seed, prepare⟩ | ⟨probe, rfl, step, took, rfl⟩
    · obtain ⟨choice, w', sent, select, planned, noted, rfl⟩ := TcpSend.prepared prepare
      obtain rfl : choice = none := by
        unfold scalar.tcp.select scalar.tcp.Request.START at select
        simpa [eq_comm] using select
      simp only [retable_retable] at planned
      obtain ⟨h2, h3, g1', g2, q', nodes, cursor, v2, size, at2, found2, generatorAt2, step, ⟨⟨gens3, rfl⟩, set3⟩,
        states3, rfl, put3⟩ := TcpTimeout.planned_by
          (x := { x with
            packets := ps, hosts := retable x.hosts { t with states := states2 }, tcp_sent_segments := seeded, spray := sprayer1, summary := summary
            observed_packets := observed, departures := departures, mechanism_transitions := mechanism })
          (t := { t with states := states2 }) whole (tableOf_retable _ _) planned
      obtain rfl := Option.some.inj (at2.symm.trans at2')
      obtain rfl := position' (q := q') found2
      obtain rfl : g1' = g1 := by
        have : gens1.val[q'.val]? = some g1' := generatorAt2
        have old : gens1.val = _ := set1
        rw [old, List.getElem?_set_self (List.getElem?_eq_some_iff.mp generatorAt).1] at this
        exact (Option.some.inj this).symm
      have step : scalar.tcp.prepare { node := node.id, nodes := nodes, flow := e.descriptor.flow, now := a.key.time_ns } g1'
          h.next_payload_seq v1 none true false = ok (.Ok plan, g2, cursor, v2) := by
        unfold scalar.tcp.Request.START at step
        exact step
      have gens : gens3.val = h.generators.val.set q'.val g2 := by
        have one : gens3.val = gens1.val.set q'.val g2 := set3
        have two : gens1.val = h.generators.val.set q'.val g1' := set1
        rw [one, two, List.set_set]
      obtain ⟨made, flow2⟩ := TcpMade.prepared step
      have size : nodes.val = x.image.nodes.val.length := size
      have used : cursor.val = h.next_payload_seq.val + plan.packets.val.length := made.used
      have fromFlow : ∀ p ∈ plan.packets.val, p.flow = e.descriptor.flow ∧ (∃ h, p.kind = .TcpData h) ∧ p.ecn_marked = false := by
        intro p mem
        obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
        exact (made.each i _ (List.getElem?_eq_getElem lt)).2
      obtain ⟨asideS, sortedS⟩ := TcpLedger.seeded sorted seed
      obtain ⟨asideR, sortedR⟩ := TcpLedger.recorded_attempts (ps := plan.packets.deref) (flow := e.descriptor.flow) sortedS
        (fun p mem => (fromFlow p (by simpa [alloc.vec.Vec.deref] using mem)).1) noted
      have fresh := TcpLedger.recorded_adds noted
      rw [show plan.packets.deref.val = plan.packets.val from by simp [alloc.vec.Vec.deref]] at fresh
      refine ⟨_, ⟨plan, none, none, none⟩, gens3, h.tcp_receivers, cursor, v2, states3, sent, ?_, ⟨_, _, install, rfl, rfl⟩, by simp, put3, flowed gens (flow2.trans flow1), rfl, fun p mem => ?_, by omega,
        fromFlow, asideS.trans asideR, (TcpLedger.seeded_adds seed).trans fresh, fun full within => ?_, fun sb ready head => ?_⟩
      · simp only [retable_retable]
      · change p ∈ plan.packets.val at mem
        obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
        obtain ⟨⟨c, count, issue⟩, _⟩ := made.each i _ (List.getElem?_eq_getElem lt)
        obtain ⟨l, r⟩ := cursor_refines _ _ _ _ issue (by rw [size, owner]; exact low)
        rw [size, owner] at l
        rw [size] at r
        have count : c.val = h.next_payload_seq.val + i := count
        exact ⟨l, by omega, by omega⟩
      · have fresh := TcpCounts.planned (retry := none) kind1 tallies1.within (fun _ _ is => by cases is) step
        rw [total1] at fresh
        exact .inr ⟨_, g, t0, generatorAt, kind0, flowG ▸ asideS.trans asideR, sortedR,
          TcpLedger.recorded_within (TcpLedger.seeded_within (within _ g t0 generatorAt kind0)
            ⟨full header kind g mine flowG t0 kind0, header, kind, by rw [starts]; omega⟩ seed) (fun p mem => fresh p (by simpa [alloc.vec.Vec.deref] using mem)) noted,
          fun p mem => ⟨(fromFlow p mem).1.trans flowG.symm, fresh p mem, fun idle => by
            rw [TcpCounts.scheduled initial] at idle; cases idle⟩⟩
      · obtain ⟨i, index, look⟩ := found
        rw [owner] at initial step
        dsimp only [Option.toList]
        rw [List.append_nil]
        exact .tcp (st := hostOf sb x node.state_slot.val h) (sent := TcpLedger.slice (sends h) sent)
          ⟨i, (index_host sb table h).trans index, look⟩ kind (probed probe) free generatorAt initial
          (TcpLedger.seeded_slice on sorted seed) size step
          (TcpLedger.recorded_slice sortedS (fun p mem => (fromFlow p (by simpa [alloc.vec.Vec.deref] using mem)).1) on noted)
          gens (by rw [idle_host, waiting_sees]; exact head)
    · simp only [retable_retable] at took
      obtain ⟨q', h3, nodes, size, found2, window, states3, rfl, put3⟩ := TcpTimeout.stepped
        (x := { x with
          packets := ps, hosts := retable x.hosts { t with states := states2 }, spray := sprayer1, summary := summary
          observed_packets := observed, departures := departures, mechanism_transitions := mechanism })
        (t := { t with states := states2 }) whole (tableOf_retable _ _) at2' took
      obtain rfl := position' (q := q') found2
      have size : nodes.val = x.image.nodes.val.length := size
      have small : node.id.val < nodes.val := by rw [size, owner]; exact low
      have here1 : gens1.val[q'.val]? = some g1 := by
        rw [show gens1.val = _ from set1, List.getElem?_set_self (List.getElem?_eq_some_iff.mp generatorAt).1]
      obtain ⟨k, k', s, m, s', zs, B⟩ := TcpTimeout.first_window (fun k s at' kind => by
        obtain rfl := Option.some.inj (at'.symm.trans here1)
        have := (TcpCounts.counted_tcp kind).mp counted1
        exact ⟨this.1.within, this.1.valid.mss⟩) window
      obtain rfl := Option.some.inj (B.sender.symm.trans here1)
      have total : s.total_bytes = t0.total_bytes := by
        obtain rfl := image.FlowGeneratorKind.Tcp.inj (B.kind.symm.trans kind1); exact total1
      have erased := B.erased
      obtain ⟨table3, senders, gens3, cursor, v2, board3, set3, rfl⟩ := B.frame
      have gens : gens3.val = h.generators.val.set q'.val k' := by
        rw [set3, show gens1.val = _ from set1, List.set_set]
      have used : cursor.val = h.next_payload_seq.val + zs.length := B.used
      refine ⟨_, ⟨step.plan, none, none, none⟩, gens3, _, cursor, v2, states3, x.tcp_sent_segments, ?_, ⟨_, _, install, rfl, rfl⟩, by simp, put3, flowed gens (B.flow.trans flow1), by rw [show h.tcp_receivers = _ from board3]; rfl, fun p mem => ?_, by omega,
        fun p mem => ⟨(B.each mem).1, (B.each mem).2.1, (B.each mem).2.2.1⟩, .refl _ _, .refl _ _, fun _ within => ?_, fun sb ready head => ?_⟩
      · simp only [retable_retable]
      · have := B.numbered small mem
        rw [size, owner] at this; exact this
      · exact .inr ⟨_, g, t0, generatorAt, kind0, .refl _ _, sorted, within _ g t0 generatorAt kind0,
          fun p mem => ⟨(B.each mem).1.trans flowG.symm, total ▸ (B.each mem).2.2.2, fun idle => by
            rw [TcpCounts.scheduled initial] at idle; cases idle⟩⟩
      · obtain ⟨i, index, look⟩ := found
        rw [owner] at initial erased
        dsimp only [Option.toList]
        rw [List.append_nil]
        exact .sack (st := hostOf sb x node.state_slot.val h) (charged := gens1)
          ⟨i, (index_host sb table h).trans index, look⟩ kind (probed probe) free generatorAt initial size set1 erased
          (by rw [idle_host, waiting_sees]; exact head)
  obtain ⟨w, step, gens3, rows3, cursor, v2, states3, sent, rfl, install, leaves, put3, flows, board, numbered, grown, fromFlow, aside, adds, logs, source⟩ := way
  clear c rowC
  obtain ⟨plan, tick, sup, done⟩ := step
  dsimp only at leaves numbered fromFlow adds logs source
  let L := line a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
    (e.descriptor :: plan.packets.val)
  obtain ⟨y0, mid, install, last⟩ := install
  dsimp only at install last
  have at3 := wrote put3 (List.getElem?_eq_some_iff.mp at2').1
  have some' : ∃ ready : Option event.PayloadId, ready.map (·.val) =
      if h.in_service.isNone && !h.tx_ready_pending then L.1.head? else none := by
    split
    · cases top : L.1.head? with
      | none => exact ⟨none, rfl⟩
      | some n =>
        have mem := (line_perm (ps := e.descriptor :: plan.packets.val)
          (l := (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x))))
          (by simp)).mem_iff.mp (List.mem_of_mem_head? top)
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨p, _, eq⟩ := List.mem_map.mp mem
          exact ⟨some p, congrArg some eq⟩
        · obtain ⟨p, _, eq⟩ := List.mem_map.mp mem
          exact ⟨some p.id, congrArg some eq⟩
    · exact ⟨none, rfl⟩
  obtain ⟨ready0, head0⟩ := some'
  -- The segments join, and the timer and the wake go out.
  let z : Rust := { x with
    packets := ps, hosts := retable x.hosts { t with states := states3 }, tcp_sent_segments := sent, spray := sprayer1, summary := summary
    observed_packets := observed, departures := departures, mechanism_transitions := mechanism }
  obtain ⟨q, ready, pending, seq, rows, moved, invY, lengths, table', _, distinct, absent, injects2, books2, wake, batch, wires, all⟩ :=
    TcpSend.installs (x := z) (t := { t with states := states3 }) whole (tableOf_retable _ _) at3 owner inv' install
  have absentX : ∀ p ∈ plan.packets.val, packets x p.id.val = none ∧ p.id.val ≠ a.payload.val := by
    intro p mem
    have gone : packets { x with packets := ps } p.id.val = none := absent p mem
    have ne : p.id.val ≠ a.payload.val := by intro eq; rw [eq, here] at gone; cases gone
    exact ⟨(others _ ne).symm.trans gone, ne⟩
  obtain ⟨s', h', tableY, atY, order⟩ := installs_line (x := z) (t := { t with states := states3 }) whole (tableOf_retable _ _) at3 inv'
    (fun r mem p inside eq => by
      have mem : r ∈ q1.contents := mem
      rw [order1] at mem
      rcases List.mem_cons.mp ((TcpSend.placed_perm _ _ _ _).mem_iff.mp mem) with rfl | old
      · exact (absentX p inside).2 (eq.symm.trans (congrArg UScalar.val named))
      · obtain ⟨l, r', _⟩ := numbered p inside
        have := older r old (by rw [eq]; exact l)
        rw [eq] at this
        omega) install
  obtain ⟨packets', states', sprayer2, ⟨summary', observed', departures', mechanism', rfl⟩, put4⟩ := moved
  obtain rfl : s' = { t with states := states' } := Option.some.inj (tableY.symm.trans (tableOf_retable _ _))
  have at4 := wrote put4 (List.getElem?_eq_some_iff.mp at3).1
  obtain rfl := Option.some.inj (at4.symm.trans atY)
  have lengths : saved packets' = saved x.packets := lengths.trans lengths'
  let y0 : Rust := { z with
    packets := packets', hosts := retable z.hosts { t with states := states' }, spray := sprayer2, summary := summary'
    observed_packets := observed', departures := departures', mechanism_transitions := mechanism' }
  have entry : (q1.contents.map (·.val), (q1.contents.map (·.val)).map (seesIn (packets { x with packets := ps }))) =
      enter a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
        e.descriptor := by
    have ne : ∀ p ∈ h.queue.contents, p.val ≠ a.payload.val := fun p mem eq => away (UScalar.eq_of_val_eq eq ▸ mem)
    refine entered_line order1 (fun p mem => ?_) (fun p mem => ?_) ?_
    · unfold seesIn
      rw [← others p.val (ne p mem)]
      change _ = ((StoreProof.storeView ps p.val).map StoreProof.entryOf).map _
      rw [Option.map_map]; rfl
    · unfold seesIn; rw [others p.val (ne p mem)]
    · unfold seesIn; rw [congrArg UScalar.val named, here]; rfl
  have joined : (q.contents.map (·.val), (q.contents.map (·.val)).map (seesIn (packets y0))) = L :=
    order.trans (congrArg (fun l => line a.key.time_ns l plan.packets.val) entry)
  -- The wake names the head of the queue.
  have head : ready.map (·.val) = (if h.in_service.isNone && !h.tx_ready_pending then L.1.head? else none) ∧
      pending = (h.tx_ready_pending || (h.in_service.isNone && !h.tx_ready_pending)) := by
    have top : q.contents.head?.map (·.val) = L.1.head? := headed (congrArg Prod.fst joined)
    have wake : scalar.tcp.wake TcpSend.fifo q h.in_service h.tx_ready_pending = ok (ready, pending) := wake
    unfold scalar.tcp.wake at wake
    cases busy : h.in_service with
    | some p =>
      rw [busy] at wake
      simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at wake
      cases same wake
      exact ⟨rfl, by simp⟩
    | none =>
      rw [busy] at wake
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at wake
      cases waits : h.tx_ready_pending with
      | true =>
        rw [waits] at wake
        simp only [ite_true] at wake
        cases same wake
        exact ⟨rfl, rfl⟩
      | false =>
        rw [waits] at wake
        simp only [Bool.false_eq_true, ite_false] at wake
        rw [first_waiting, bind_ok] at wake
        have some' : core.option.Option.is_some q.contents.head? = true := by
          change q.contents.head?.isSome = true
          have size : q.contents.length ≠ 0 := by
            have one := congrArg (fun l => l.1.length) joined
            simp only [List.length_map] at one
            have two := (line_perm (time := a.key.time_ns) (ps := e.descriptor :: plan.packets.val)
              (l := (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x))))
              (by simp)).length_eq
            simp only [List.length_append, List.length_map, List.length_cons] at two
            have three : L.1.length = _ := two
            omega
          cases c : q.contents with
          | nil => rw [c] at size; exact absurd rfl size
          | cons p l => rfl
        have wake := (ite_eq_left (t := ok (q.contents.head?, true)) (e := ok (q.contents.head?, false)) some').symm.trans wake
        cases same wake
        exact ⟨top, rfl⟩
  have table' : packets y0 = TcpSend.Enter a.key.time_ns (packets { x with packets := ps }) plan.packets.val := table'
  -- The event of the next departure follows.
  let h4 : image.HostState := { h with
    generators := gens3, tcp_receivers := rows3, next_payload_seq := cursor, sourced_packets := v2, queue := q, tx_ready_pending := pending, next_origin_seq := seq }
  have close : ∃ (states5 : alloc.vec.Vec image.HostState) (seq5 : U64) (rows5 : List Recorded), y = { y0 with hosts := retable x.hosts { t with states := states5 } } ∧
      states5.val = states'.val.set node.state_slot.val { h4 with next_origin_seq := seq5 } ∧ Batch a h.next_origin_seq before rows5 seq5 out ∧
      rows5.map Recorded.wire = emits a h.next_origin_seq.val (TcpSend.issues a plan.timer ready ++ tick.toList) ∧
      ∀ r ∈ rows5, r.event.target = a.target ∧ r.marked = false ∧ (r.event.kind = .TxReady ∨ r.event.kind = .RetransmissionTimeout ∨
        r.event.kind = .PacingTimer ∧ (e.descriptor.flow, r.event.payload) ∈ tickersOf (scores h.tcp_receivers)) := by
    cases tick with
    | none =>
      obtain ⟨rfl, rfl⟩ := last
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at4
      refine ⟨states', seq, rows, by simp only [y0, z, retable_retable], ?_, batch, by simpa using wires, fun r mem => ?_⟩
      · exact ((congrArg _ value.symm).trans (List.set_getElem_self inside)).symm
      · obtain ⟨target, plain, k | k⟩ := all r mem
        · exact ⟨target, plain, .inl k⟩
        · exact ⟨target, plain, .inr (.inl k)⟩
    | some op =>
      have at5 : (states y0.hosts)[node.state_slot.val]? = some h4 := by
        change (states (retable _ _))[_]? = _; rw [states_retable]; exact at4
      obtain ⟨hs, seq5, row, rfl, lay, own, batch5, wires5, target, plain, same'⟩ := emit_went (x := y0) whole owner at5 last
      obtain ⟨states5, eq5, put5⟩ := as_table (tableOf_retable (retable x.hosts { t with states := states3 }) { t with states := states' }) lay
      have count : seq.val = h.next_origin_seq.val + rows.length := (batch_result batch).2.1
      have length : rows.length = (TcpSend.issues a plan.timer ready).length := by simpa [emits] using congrArg List.length wires
      have ⟨home, kindT, ticks⟩ := leaves op rfl
      refine ⟨states5, seq5, rows ++ [row], by rw [eq5]; simp only [y0, retable_retable], ?_, batch_append batch batch5, ?_, fun r mem => ?_⟩
      · rw [put5, own]; change (states (retable _ _)).set _ _ = _; rw [states_retable]
      · rw [List.map_append, wires, wires5, Option.toList_some, emits_append]
        congr 2
        change seq.val = _; omega
      · rcases List.mem_append.mp mem with old | new
        · obtain ⟨target, plain, k | k⟩ := all r old
          · exact ⟨target, plain, .inl k⟩
          · exact ⟨target, plain, .inr (.inl k)⟩
        · obtain rfl := List.mem_singleton.mp new
          have named : r.event.payload = op.payload := by
            have := congrArg (·.map (·.payload)) wires5
            simp only [emits, List.map_cons, List.map_nil, List.mapIdx_cons, List.mapIdx_nil, Recorded.wire, EventProof.wire, List.cons.injEq, and_true] at this
            exact UScalar.eq_of_val_eq this
          exact ⟨target.trans (home.trans owner), plain, .inr (.inr ⟨same'.trans kindT, by rw [named]; exact ticks⟩)⟩
  obtain ⟨states5, seq5, rows5, rfl, put5, batch, wires, all⟩ := close
  have ids : ∀ p, p ∈ Born.ids ⟨erase { h with generators := gens3, tcp_receivers := rows3, next_payload_seq := cursor, sourced_packets := v2 },
      sent.entries.filter fun s => sends h s.1, plan.packets.val, [], TcpSend.issues a plan.timer ready ++ tick.toList⟩ →
      ∃ d ∈ plan.packets.val, d.id.val = p := by
    intro p mem
    simpa [Born.ids] using mem
  refine ⟨{ h with
      generators := gens3, tcp_receivers := rows3, next_payload_seq := cursor, sourced_packets := v2, queue := q
      tx_ready_pending := pending, next_origin_seq := seq5 }, ⟨erase { h with generators := gens3, tcp_receivers := rows3, next_payload_seq := cursor, sourced_packets := v2 },
      sent.entries.filter fun s => sends h s.1, plan.packets.val, [], TcpSend.issues a plan.timer ready ++ tick.toList⟩,
    { other := ⟨rfl, rfl, rfl, rfl⟩, draws := injects1.join (ps := [e.descriptor]) (qs := plan.packets.val) (injects2.after rfl rfl) rfl rfl rfl rfl
      books := .trans (es := [.sourced e.descriptor]) (y := z) (books1.frame rfl rfl) (books2.frame rfl rfl), tables := ⟨rfl, rfl⟩, flag := rfl, logs := fun full _ => logs full, adds := adds
      rows := ⟨states5, rfl, ?_⟩
      old := hostAt, erased := rfl, flows := flows, ledger := rfl, aside := .inr ⟨on, aside⟩
      sources := fun sb => source sb ready head.1
      line := joined
      wake := head.2, busy := rfl, departed := rfl, pfc := rfl
      sends := ⟨rows5, seq5, batch, wires, ?_, fun j later => ?_, fun r mem => ?_⟩
      inv := invY, lengths := lengths, options := board, bitmaps := rfl
      distinct := by simpa [Born.ids] using distinct
      absent := fun p mem => by obtain ⟨d, inside, rfl⟩ := ids p mem; exact absentX d inside
      enters := fun p mem => by
        obtain ⟨d, inside, rfl⟩ := ids p mem
        obtain ⟨flow, ⟨header, kind⟩, plain⟩ := fromFlow d inside
        exact ⟨d, _, (congrFun table' _).trans (TcpSend.Enter.here inside distinct), flow, by rw [kind]; rfl, plain⟩
      fresh := fun d inside => congrArg (Option.map _) ((congrFun table' _).trans (TcpSend.Enter.here inside distinct))
      later := fun _ mem => absurd mem List.not_mem_nil
      kept := fun p old => by
        refine ((congrFun table' p).trans (TcpSend.Enter.other fun mem => old ?_)).trans (congrFun entries' p)
        simpa [Born.ids] using mem
      grows := ?_
      numbered := fun p mem => by obtain ⟨d, inside, rfl⟩ := ids p mem; exact numbered d inside }⟩
  · rw [put5, put4, List.set_set]; change states3.val.set _ _ = _
    rw [put3]; change (states2.val.set _ _).set _ _ = _
    rw [put2]; change ((states1.val.set _ _).set _ _).set _ _ = _
    rw [put1, List.set_set, List.set_set, List.set_set]
  · have count := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at count
    exact (batch_result batch).2.1.trans (congrArg (h.next_origin_seq.val + ·) count)
  · refine List.filterMap_eq_nil_iff.mpr fun r mem => ?_
    obtain ⟨_, _, k | k | ⟨k, ticks⟩⟩ := all r mem
    · simp [Join.brings, k]
    · simp [Join.brings, k]
    · simp [Join.brings, k, later]
  · obtain ⟨target, plain, k | k | ⟨k, ticks⟩⟩ := all r mem
    · exact ⟨target, plain, .inl k⟩
    · exact ⟨target, plain, .inr (.inl k)⟩
    · exact ⟨target, plain, .inr (.inr (.inr ⟨k, ticks⟩))⟩
  · exact grown

end DispatchProof.HostArm
