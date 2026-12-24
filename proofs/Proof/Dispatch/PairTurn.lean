import Proof.Dispatch.SprayTick
import Proof.Dispatch.Recovers
import Proof.Dispatch.Turn
import Proof.Dispatch.Posted
import Proof.Dispatch.SelectiveKeeps
import Proof.Dispatch.PairKeeps
import Proof.Dispatch.PairQuiet
import Proof.Dispatch.HpccTick
import Proof.Dispatch.SwiftTick

/-! # The tick of a queue pair, as a turn

`PairTicks` is the plan: the shipped step `pair.tick` on the pair of the flow, for
Go-back-N, selective repeat, HPCC or Swift. It reads the host alone: the step on a link without
records and without trace rows is the same step (`PairQuiet`). `pair_turn` shows that the
shipped handler is a `Turn` with this plan. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm PairTick
open SourceTick hiding Children
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-- Go-back-N, or selective repeat if the host has a record for the flow. -/
def protocolOf (selective : Bool) : U8 := if selective then scalar.host.pair.SELECTIVE else scalar.host.pair.GO_BACK_N

/-- `pair::HPCC`. The extraction has the number itself. -/
def hpccPair : U8 := 2#u8

/-- `pair::SWIFT`. -/
def swiftPair : U8 := 3#u8

/-- The protocol of a pair: HPCC for an HPCC sender, and Swift for a Swift sender. -/
def transportOf (kind : image.FlowGeneratorKind) (selective : Bool) : U8 :=
  match kind with
  | .Hpcc _ => hpccPair
  | .Swift _ => swiftPair
  | _ => protocolOf selective

/-- **What the tick of a queue pair does to its host**, on the flow of the timer. `free`
    says that the transmitter is idle. -/
def PairTicks (HPCC : Bool) (flow : event.FlowId) (k : Kept) (free : Bool) (a : Raw) (b : Born) : Prop :=
  ∃ found position g count step g' seq sourced pfc sel,
    k.finds flow (some position) ∧ k.state.generators.val[position.val]? = some g ∧
    scalar.selective.find_sender k.state.roce_selective flow = ok found ∧ count.val = k.net.nodes.val.length ∧
    scalar.host.pair.tick (transportOf g.kind found.isSome) HPCC
      { network := k.net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g k.state.next_payload_seq k.state.sourced_packets k.state.pfc k.state.roce_selective ⟨none, none⟩ =
        ok (.Ok step, g', seq, sourced, pfc, sel, ⟨none, none⟩) ∧
    b = ⟨{ k.state with
             generators := k.state.generators.set position g', next_payload_seq := seq
             sourced_packets := sourced, pfc := pfc, roce_selective := sel },
          k.segments, step.data.toList, [], timerOps a step.tick_ns step.timer_ns ++ readyOps a free step.data⟩

theorem PairTicks.once {HPCC : Bool} {flow : event.FlowId} {k : Kept} {free : Bool} {a : Raw} {b b' : Born}
    (one : PairTicks HPCC flow k free a b) (two : PairTicks HPCC flow k free a b') : b = b' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨i, index, first⟩, at', found, count, step, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨i', index', first'⟩, at'', found', count', step', rfl⟩ := two
  obtain rfl := Option.some.inj (index.symm.trans index')
  have := same (first.symm.trans first')
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at this
  subst this
  obtain rfl := Option.some.inj (at'.symm.trans at'')
  obtain rfl := same (found.symm.trans found')
  obtain rfl := UScalar.eq_of_val_eq (count.trans count'.symm)
  have := same (step.symm.trans step')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, and_true] at this
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  rfl

theorem transport_hpcc {kind : image.FlowGeneratorKind} {q : hpcc.HpccGenerator} {selective : Bool} (is : kind = .Hpcc q) :
    transportOf kind selective = hpccPair := by subst is; rfl

theorem transport_swift {kind : image.FlowGeneratorKind} {q : image.SwiftGenerator} {selective : Bool} (is : kind = .Swift q) :
    transportOf kind selective = swiftPair := by subst is; rfl

theorem transport_other {kind : image.FlowGeneratorKind} {selective : Bool} (other : ¬∃ q, kind = .Hpcc q)
    (other' : ¬∃ q, kind = .Swift q) : transportOf kind selective = protocolOf selective := by
  cases kind <;> first | rfl | exact absurd ⟨_, rfl⟩ other | exact absurd ⟨_, rfl⟩ other'

theorem tick_hpcc {HPCC : Bool} {c : scalar.host.pair.Context} {g : image.FlowGeneratorState} {next v : U64}
    {link : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState} {rows : scalar.host.RoceRows} :
    scalar.host.pair.tick hpccPair HPCC c g next v link sel rows = (do
      let (r, g1, next1, sourced1, link1) ← scalar.host.pair.hpcc c g next v link
      ok (r, g1, next1, sourced1, link1, sel, rows)) := by
  unfold scalar.host.pair.tick
  rw [ite_eq_right (by simp [hpccPair, scalar.host.pair.GO_BACK_N]),
    ite_eq_right (by simp [hpccPair, scalar.host.pair.SELECTIVE]),
    ite_eq_right (by simp [hpccPair, scalar.host.pair.SWIFT])]

theorem tick_swift {HPCC : Bool} {c : scalar.host.pair.Context} {g : image.FlowGeneratorState} {next v : U64}
    {link : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState} {rows : scalar.host.RoceRows} :
    scalar.host.pair.tick swiftPair HPCC c g next v link sel rows = (do
      let (r, g1, next1, sourced1, link1, rows1) ← scalar.host.pair.swift c g next v link rows
      ok (r, g1, next1, sourced1, link1, sel, rows1)) := by
  unfold scalar.host.pair.tick
  rw [ite_eq_right (by simp [swiftPair, scalar.host.pair.GO_BACK_N]),
    ite_eq_right (by simp [swiftPair, scalar.host.pair.SELECTIVE]),
    ite_eq_left (by simp [swiftPair, scalar.host.pair.SWIFT])]

/-- **The handler that ran is that of the pair's protocol**, because the step of another protocol fails. -/
theorem spoken {PAIR : U8} {HPCC selective : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {sel sel' : Option roce_selective.HostSelectiveRoceState}
    {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (names : PAIR = hpccPair ∨ PAIR = swiftPair ∨ PAIR = protocolOf selective)
    (run : scalar.host.pair.tick PAIR HPCC c g next v link sel rows = ok (.Ok step, g', seq, sourced, pfc, sel', rows')) :
    PAIR = transportOf g.kind selective := by
  rcases names with rfl | rfl | rfl
  · rw [tick_hpcc] at run
    obtain ⟨⟨r, a, b, d, e⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨q, _, kind, _⟩ := hpcc_ticked one
    exact (transport_hpcc kind).symm
  · rw [tick_swift] at run
    obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨q, _, _, _, kind, _⟩ := swift_ticked one
    exact (transport_swift kind).symm
  · suffices ∃ r, g.kind = .Roce r by
      obtain ⟨r, kind⟩ := this
      exact (transport_other (fun ⟨_, is⟩ => nomatch kind.symm.trans is) (fun ⟨_, is⟩ => nomatch kind.symm.trans is)).symm
    unfold scalar.host.pair.tick at run
    cases selective with
    | false =>
      rw [show protocolOf false = scalar.host.pair.GO_BACK_N from rfl, ite_eq_left rfl] at run
      obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := bound run
      cases same run
      obtain ⟨roce, _, _, _, is, _⟩ := go_back_n_ticked one
      exact ⟨_, is⟩
    | true =>
      have ne : scalar.host.pair.SELECTIVE ≠ scalar.host.pair.GO_BACK_N := fun eq => by
        have := congrArg UScalar.val eq; simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N] at this
      rw [show protocolOf true = scalar.host.pair.SELECTIVE from rfl, ite_eq_right ne, ite_eq_left rfl] at run
      obtain ⟨r, r', _, _, _, is, _⟩ := selective_repeat_keeps run
      exact ⟨_, is⟩

/-- The step of Go-back-N succeeds only for a RoCE sender. -/
theorem roce_ticked {HPCC : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {sel sel' : Option roce_selective.HostSelectiveRoceState}
    {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.tick (protocolOf false) HPCC c g next v link sel rows = ok (.Ok step, g', seq, sourced, pfc, sel', rows')) :
    ∃ r, g.kind = .Roce r := by
  unfold scalar.host.pair.tick at run
  rw [show protocolOf false = scalar.host.pair.GO_BACK_N from rfl, ite_eq_left rfl] at run
  obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := bound run
  cases same run
  obtain ⟨roce, _, _, _, is, _⟩ := go_back_n_ticked one
  exact ⟨_, is⟩

/-- The step does not read the trace flag, the trace rows or the records. -/
theorem tick_quiet {HPCC found : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {sel sel' : Option roce_selective.HostSelectiveRoceState}
    {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.tick (transportOf g.kind found) HPCC c g next v link sel rows =
      ok (.Ok step, g', seq, sourced, pfc, sel', rows')) :
    scalar.host.pair.tick (transportOf g.kind found) HPCC { c with full := false } g next v (unrecorded link) sel ⟨none, none⟩ =
      ok (.Ok step, g', seq, sourced, unrecorded pfc, sel', ⟨none, none⟩) ∧ recordsOf pfc = recordsOf link := by
  by_cases hpcc : ∃ q, g.kind = .Hpcc q
  · obtain ⟨q, kind⟩ := hpcc
    rw [transport_hpcc kind, tick_hpcc] at *
    obtain ⟨⟨r, a, b, d, e⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨quiet, records⟩ := hpcc_quiet one
    rw [quiet, bind_ok]
    exact ⟨rfl, records⟩
  by_cases swift : ∃ q, g.kind = .Swift q
  · obtain ⟨q, kind⟩ := swift
    rw [transport_swift kind, tick_swift] at *
    obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨quiet, records⟩ := swift_quiet one
    rw [quiet, bind_ok]
    exact ⟨rfl, records⟩
  rw [transport_other hpcc swift] at *
  unfold scalar.host.pair.tick at run ⊢
  cases found with
  | false =>
    rw [show protocolOf false = scalar.host.pair.GO_BACK_N from rfl, ite_eq_left rfl] at *
    obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨quiet, records⟩ := go_back_n_quiet one
    rw [quiet, bind_ok]
    exact ⟨rfl, records⟩
  | true =>
    have ne : scalar.host.pair.SELECTIVE ≠ scalar.host.pair.GO_BACK_N := fun eq => by
      have := congrArg UScalar.val eq; simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N] at this
    rw [show protocolOf true = scalar.host.pair.SELECTIVE from rfl, ite_eq_right ne, ite_eq_left rfl] at *
    exact selective_repeat_quiet run

/-- **The shipped tick of a queue pair is a turn.** The timer's packet is a token and stays. -/
theorem pair_turn {PAIR : U8} {HPCC S SPRAY : Bool} {found : Option roce_selective.RoceSelectiveSenderState} {x y : Rust} {node : image.NodeDescriptor}
    {a : Raw} {packet : image.PacketDescriptor} {before out : Children} {h : image.HostState}
    {e : StoreSpec.Entry image.PacketDescriptor} (real : Real (hostStorage sentBits) x) (owner : node.id = a.target)
    (low : a.target.val < x.image.nodes.val.length) (stateAt : (states x.hosts)[node.state_slot.val]? = some h)
    (older : Older x a h) (stored : packets x a.payload.val = some e) (token : ¬Deferred (kindOf e.descriptor.kind))
    (look : scalar.selective.find_sender h.roce_selective packet.flow = ok found)
    (names : PAIR = hpccPair ∨ PAIR = swiftPair ∨ PAIR = protocolOf found.isSome)
    (finds : ∀ {i : stage_index.HostStageSlot} {position : Usize} {g}, (indices x.hosts)[node.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) →
      h.generators.val[position.val]? = some g → g.flow = packet.flow)
    (steers : Steers SPRAY x)
    (bare : ∀ {p}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length → ¬Noted x p)
    (route : S = SPRAY ∨ S = false ∧ PAIR = protocolOf false ∧ ∀ g ∈ h.generators.val, g.flow = packet.flow →
      (∃ r, g.kind = .Roce r) → Unrouted x.image packet.flow)
    (run : scalar.host.pair.TransitionState.host_pair_timer PAIR HPCC S x node a packet before =
      ok (.Ok (), y, out)) :
    ∃ h' b, Turn SPRAY x y node.state_slot.val a h h' none b before out ∧
      PairTicks HPCC packet.flow (rowOf sentBits x node.state_slot.val h).rest (idle (hostOf sentBits x node.state_slot.val h)) a b ∧
      ∀ d ∈ b.fresh, ∃ time resident, packets y d.id.val = some ⟨d, time, resident⟩ := by
  obtain ⟨w, rows, sent, tick, enters⟩ := SourceTick.pair_stored run
  have reads := TcpSend.reads_of real.store
  obtain ⟨s, i, position, g, back, full, count, step, g', seq, sourced, pfc, sel, port, L, size, ticked', rfl, went, rfl⟩ :=
    pair_ticked real.whole owner reads tick
  obtain rfl : h = s := Option.some.inj (stateAt.symm.trans L.state)
  obtain ⟨hs, eq, indexed, put⟩ := L.back { generator := g', next_payload_seq := seq, sourced_packets := sourced
                                            pfc := pfc, selective := sel, port := port }
  rw [eq] at enters
  obtain ⟨⟨ps, sprayer, summary, observed, departures, mechanism, rfl⟩, books, inv, table⟩ := enters real.store
  have plainly : ∀ d : image.PacketDescriptor, d.flow = packet.flow → S = SPRAY ∨ S = false ∧ Unrouted x.image d.flow := by
    intro d flow
    refine route.imp_right fun ⟨off, pair, unrouted⟩ => ⟨off, ?_⟩
    subst pair
    obtain ⟨r, kind⟩ := roce_ticked ticked'
    exact flow ▸ unrouted g (List.mem_of_getElem? L.generator) (finds L.index L.first L.generator) ⟨r, kind⟩
  have routes : ∀ d, d.flow = packet.flow → ∀ {w}, Drawn S x w d → Drawn SPRAY x w d := by
    intro d flow w drawn
    rcases route with rfl | ⟨_, rfl, unrouted⟩
    · exact drawn
    · obtain ⟨r, kind⟩ := roce_ticked ticked'
      have plain := (flow ▸ unrouted g (List.mem_of_getElem? L.generator) (finds L.index L.first L.generator) ⟨r, kind⟩ :
        Unrouted x.image d.flow).plain
      exact ⟨drawn.adds, drawn.stays, drawn.noted, fun is => by simp [plain] at is, drawn.drops⟩
  rw [spoken names ticked'] at ticked'
  obtain ⟨quiet, records⟩ := tick_quiet ticked'
  have made := ticked ticked'
  have issued := made.issued
  have looks : ∀ p : event.PayloadId, ((StoreProof.storeView x.packets p.val).map TcpTimeout.shows) = seesIn (packets x) p.val := by
    intro p
    unfold seesIn
    rw [← show (StoreProof.storeView x.packets p.val).map StoreProof.entryOf = packets x p.val from rfl, Option.map_map]
    rfl
  let y : Rust := { x with
    hosts := hs, packets := ps, summary := summary, observed_packets := observed, departures := departures
    mechanism_transitions := mechanism, spray := sprayer }
  -- The new packet, if there is one.
  have fresh : ∀ d, step.data = some d → packets x d.id.val = none ∧
      packets y = (packets x).put d.id.val ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩ ∧
      d.id.val % x.image.nodes.val.length = a.target.val ∧ d.id.val / x.image.nodes.val.length = h.next_payload_seq.val ∧
      seq.val = h.next_payload_seq.val + 1 := by
    intro d is
    rw [is] at table issued
    obtain ⟨named, more⟩ := issued
    obtain ⟨l, r⟩ := cursor_refines _ _ _ _ named (by rw [size, owner]; exact low)
    rw [size] at l r
    exact ⟨table.2.1, table.2.2, l.trans (congrArg _ owner), r, more⟩
  have drawn : ∀ d, step.data = some d → Drawn SPRAY x y d := by
    intro d is
    obtain ⟨_, _, l, r, _⟩ := fresh d is
    rw [is] at table
    refine routes d (made.packet d is).1 (Steers.drawn ⟨steers.choosing, fun on => ?_, fun on => ?_⟩ table.1 (bare l r.ge))
    · rcases route with rfl | ⟨rfl, _⟩
      · exact steers.on on
      · cases on
    · rcases route with rfl | ⟨rfl, _⟩
      · exact steers.charted on
      · cases on
  have rests : step.data = none → y.spray = x.spray := fun is => by rw [is] at table; exact table.1
  obtain ⟨events, last, batch, wires, cursor, plain⟩ := sent_rows went
  let ops := timerOps a step.tick_ns step.timer_ns ++ readyOps a (SourceTick.idle (SourceTick.view h g x.packets).port) step.data
  have named := rows_named wires
  have each : ∀ o ∈ ops, o.target = a.target ∧ (o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout ∨
      o.kind = .PacingTimer ∧ o.payload = a.payload) := by
    intro o mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨op, inside, rfl⟩ := List.mem_map.mp mem
      refine ⟨rfl, ?_⟩
      simp only [Alarm.timers, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at inside
      rcases inside with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact .inr (.inr ⟨rfl, rfl⟩)
      · exact .inr (.inl rfl)
    · unfold readyOps at mem
      split at mem
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at mem
        obtain ⟨_, _, rfl⟩ := mem
        exact ⟨rfl, .inl rfl⟩
      · cases mem
  have kinds : (ops.map fun o => kind o.kind).count .pacingTimer ≤ 1 := by
    simp only [ops, timerOps, readyOps, Alarm.timers]
    cases step.tick_ns <;> cases step.timer_ns <;> cases step.data <;>
      cases SourceTick.idle (SourceTick.view h g x.packets).port <;> simp [ready, kind]
  have wake : SourceTick.idle (SourceTick.view h g x.packets).port = idle (hostOf sentBits x node.state_slot.val h) :=
    (idle_host sentBits x _ h).symm
  let hN := written h position
    { generator := g', next_payload_seq := seq, sourced_packets := sourced, pfc := pfc, selective := sel, port := port }
  refine ⟨hN, ⟨erase hN, (rowOf sentBits x node.state_slot.val h).rest.segments, step.data.toList, [], ops⟩, ?_, ?_, fun d is => ?_⟩
  rotate_left
  · refine ⟨found, position, g, count, step, g', seq, sourced, unrecorded pfc, sel, ⟨i, L.index, L.first⟩, L.generator, look, size, ?_, ?_⟩
    · rw [← owner]; exact quiet
    · simp only [ops, wake]; rfl
  · refine ⟨some a.key.time_ns.val, ⟨0, false⟩, ?_⟩
    rw [(fresh d (by simpa using is)).2.1, StoreSpec.Map.put, ite_eq_left rfl]
  have port' : port.queue.contents = (match step.data with
      | none => h.queue.contents
      | some d => placed (fun p => StoreProof.storeView x.packets p.val) d a.key.time_ns h.queue.contents) ∧
      port.tx_ready_pending = (h.tx_ready_pending || (step.data.isSome && (h.in_service.isNone && !h.tx_ready_pending))) := by
    obtain ⟨_, _, _, rest⟩ := went
    cases data : step.data with
    | none => rw [data] at rest; obtain ⟨rfl, _⟩ := rest; exact ⟨rfl, by simp [SourceTick.view]⟩
    | some d => rw [data] at rest; exact ⟨rest.queue, rest.pending⟩
  have away : ∀ p : event.PayloadId, p ∈ h.queue.contents → ∀ d, step.data = some d → p.val ≠ d.id.val := by
    intro p waits d is same
    obtain ⟨_, _, l, r, _⟩ := fresh d is
    have := older p waits (by rw [same]; exact l)
    rw [same, r] at this
    exact Nat.lt_irrefl _ this
  have kept : ∀ p, p ∉ step.data.toList.map (·.id.val) → packets y p = packets x p := by
    intro p old
    cases data : step.data with
    | none => rw [data] at table; exact congrFun table.2 p
    | some d =>
      rw [(fresh d data).2.1, StoreSpec.Map.put, ite_eq_right]
      rintro rfl; exact old (by simp [data])
  refine
    { old := stateAt, states := put, index := indexed, other := ⟨rfl, rfl, rfl, rfl⟩, tables := ⟨rfl, rfl⟩, calm := Calm.wrote ⟨rfl, rfl, congrArg Prod.snd indexed⟩ rfl
      erased := rfl, flows := ?flows, line := ?line, wake := ?wake, busy := rfl, departed := rfl, records := records
      sends := ⟨events, last, batch, wires, cursor, ?brings, ?own, ?one, .same (kept _ ?token) ?carried⟩
      due := fun o mem is => (List.mem_append.mp mem).elim (fun mem => by
        obtain ⟨op, inside, rfl⟩ := List.mem_map.mp mem
        simp only [Alarm.timers, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at inside
        rcases inside with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases is) fun mem => readyOps_due o mem
      mine := fun d is => by cases is
      inv := inv, distinct := ?distinct, absent := ?absent, enters := ?enters, kept := fun p old _ => kept p (by simpa [Born.ids] using old)
      grows := ?grows, numbered := ?numbered, paths := ?paths, noted := ?noted, chosen := ?chosen
      booked := books.frame rfl rfl, drives := ?drives
      fresh := fun d is => ⟨some a.key.time_ns.val, by rw [(fresh d (by simpa using is)).2.1, StoreSpec.Map.put, ite_eq_left rfl]⟩ }
  case carried =>
    intro e' at' deferred
    obtain rfl := Option.some.inj (at'.symm.trans stored)
    exact absurd deferred token
  case flows =>
    change (h.generators.set position g').val.map (·.flow) = _
    rw [alloc.vec.Vec.set_val_eq, List.map_set, made.flow]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    split
    · rename_i here; subst here
      obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp L.generator
      simp [fits, at']
    · rfl
  case line =>
    change (port.queue.contents.map (·.val), (port.queue.contents.map (·.val)).map (seesIn (packets y))) = _
    have stay : ∀ p : event.PayloadId, p ∈ h.queue.contents → seesIn (packets y) p.val = seesIn (packets x) p.val := by
      intro p waits
      unfold seesIn
      rw [kept p.val fun inside => ?_]
      obtain ⟨d, is, same⟩ := List.mem_map.mp inside
      exact away p waits d (by simpa using is) same.symm
    cases data : step.data with
    | none =>
      rw [data] at port'
      rw [port'.1]
      simp only [joining, Option.toList_none, List.append_nil, line, List.foldl_nil]
      congr 1
      rw [List.map_map, List.map_map]
      exact List.map_congr_left stay
    | some d =>
      rw [data] at port'
      refine entered_line port'.1 (fun p _ => looks p) stay ?_
      unfold seesIn
      rw [(fresh d data).2.1, StoreSpec.Map.put, ite_eq_left rfl]
      rfl
  case wake =>
    refine port'.2.trans ?_
    rw [show ops = _ from rfl, List.any_append, waking_timers, waking_ready]
    cases step.data <;> simp [SourceTick.view, SourceTick.idle]
  case brings =>
    intro j later
    rw [List.filterMap_eq_nil_iff]
    intro r mem
    obtain ⟨o, inside, _, k, _⟩ := row_of named mem
    unfold Join.brings
    rcases (each o inside).2 with is | is | ⟨is, _⟩ <;> rw [k, is]
    simp [later]
  case own =>
    intro r mem
    obtain ⟨o, inside, target, k, payload⟩ := row_of named mem
    refine .inl ⟨target.trans (each o inside).1, plain r mem, ?_⟩
    rw [k, payload]
    rcases (each o inside).2 with is | is | ⟨is, same⟩
    · exact .inl is
    · exact .inr (.inl is)
    · exact .inr (.inr ⟨is, .inr (.inl ⟨rfl, congrArg _ same⟩)⟩)
  case one =>
    intro r mem r' mem' is is' _ _
    refine only_one (f := fun r : EventProof.Recorded => kind r.event.kind) (v := .pacingTimer) ?_ mem mem' (by rw [is]; rfl) (by rw [is']; rfl)
    have := congrArg (List.map fun t : event.NodeId × event.EventKind × event.PayloadId => kind t.2.1) named
    simp only [List.map_map] at this
    exact (congrArg (List.count _) this).trans_le kinds
  case token =>
    intro inside
    obtain ⟨d, is, same⟩ := List.mem_map.mp inside
    have := (fresh d (by simpa using is)).1
    rw [same, stored] at this; cases this
  case distinct => cases data : step.data <;> simp [Born.ids]
  case absent =>
    intro p inside
    obtain ⟨d, is, rfl⟩ : ∃ d, step.data = some d ∧ d.id.val = p := by simpa [Born.ids] using inside
    have none' := (fresh d is).1
    exact ⟨none', fun same => by rw [same, stored] at none'; cases none'⟩
  case enters =>
    intro p inside
    obtain ⟨d, is, rfl⟩ : ∃ d, step.data = some d ∧ d.id.val = p := by simpa [Born.ids] using inside
    obtain ⟨flow, data, unmarked⟩ := made.packet d is
    refine ⟨d, some a.key.time_ns.val, by rw [(fresh d is).2.1, StoreSpec.Map.put, ite_eq_left rfl], ?_, .inl data, fun _ => data, nofun, unmarked⟩
    unfold TcpTimeout.sends
    rw [flow, List.any_eq_true]
    exact ⟨g, List.mem_of_getElem? L.generator, by simpa using finds L.index L.first L.generator⟩
  case grows =>
    change h.next_payload_seq.val ≤ seq.val
    cases data : step.data with
    | none => rw [data] at issued; rw [show seq = h.next_payload_seq from issued]
    | some d => have := (fresh d data).2.2.2.2; omega
  case numbered =>
    intro p inside
    obtain ⟨d, is, rfl⟩ : ∃ d, step.data = some d ∧ d.id.val = p := by simpa [Born.ids] using inside
    obtain ⟨_, _, l, r, more⟩ := fresh d is
    exact ⟨l, r.ge, by change _ < seq.val; omega⟩
  case chosen =>
    intro p inside
    obtain ⟨d, is, rfl⟩ := List.mem_map.mp inside
    have is : step.data = some d := by simpa [joining] using is
    exact (drawn d is).chosen (e := ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩) rfl
      (by rw [(fresh d is).2.1, StoreSpec.Map.put, ite_eq_left rfl])
  case paths =>
    cases data : step.data with
    | some d => exact (drawn d data).adds
    | none => exact .of rfl (rests data)
  case drives =>
    cases data : step.data with
    | some d =>
      change SwitchArm.Drives SPRAY x y [d]
      have table := table
      rw [data] at table
      have kind : ∀ q ∈ [d], kindOf q.kind = .data := fun q mem => by rw [List.mem_singleton.mp mem]; exact (made.packet d data).2.1
      have bare' : ∀ q ∈ [d], drawnFor x q.id = none := fun q mem => by
        obtain ⟨_, _, l, r, _⟩ := fresh d data
        rw [List.mem_singleton.mp mem]; exact unnoted (bare l r.ge)
      rcases plainly d (made.packet d data).1 with rfl | ⟨rfl, unrouted⟩
      · exact .all (Draws.injects table.1) kind bare' (List.nodup_singleton _)
      · refine fun before => ⟨[], [d], x, rfl, nofun, kind, .of rfl rfl, before, fun _ now => .inl now,
          bare', List.nodup_singleton _, ?_⟩
        cases on : SPRAY with
        | false => exact ⟨rfl, table.1.2⟩
        | true =>
          refine ⟨y, ?_, rfl, rfl⟩
          rcases unrouted.unsprayed before.steered with bare | off
          · exact .inl ⟨rfl, x, x, a.key.time_ns, rfl, rfl, by unfold scalar.TransitionState.spray_commit_injection; simp [bare], table.1.2⟩
          · exact .inr ⟨off, rfl, table.1.2⟩
    | none =>
      change SwitchArm.Drives SPRAY x y []
      exact .none (.of (x := x) rfl (rests data)) (fun _ => False.elim) nofun
  case noted =>
    intro p now
    cases data : step.data with
    | some d => exact ((drawn d data).noted p now).imp_right fun is => by simp [joining, is]
    | none => exact .inl (noted_same (y := y) (.of (x := x) rfl (rests data)) steers.choosing now)

/-! ## What the tick keeps of the senders -/

/-- Both searches agree. -/
theorem mut_found {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {found}
    (look : scalar.selective.find_sender sel flow = ok found) :
    ∃ back, scalar.selective.find_sender_mut sel flow = ok (found, back) := by
  cases sel with
  | none => cases same look; exact ⟨_, rfl⟩
  | some state =>
    unfold scalar.selective.find_sender at look
    unfold scalar.selective.find_sender_mut
    dsimp only at look ⊢
    obtain ⟨o, search, look⟩ := bound look
    rw [search, bind_ok]
    cases o with
    | none => cases same look; exact ⟨_, rfl⟩
    | some i =>
      obtain ⟨t, read, look⟩ := bound look
      cases same look
      unfold Slice.index_usize at read
      unfold Slice.index_mut_usize Slice.index_usize
      dsimp only at read ⊢
      split at read
      · simp at read
      · rename_i at'
        cases same read
        exact ⟨fun o => some { state with senders := state.senders.set i (o.getD t) }, by
          simp only [bind_tc_ok]
          rw [bind_ok]
          refine congrArg ok (congrArg (Prod.mk _) (funext fun o => ?_))
          cases o <;> rfl⟩

/-- The state of the step's transport is what the run needs. -/
theorem tick_keeps {HPCC : Bool} {found : Option roce_selective.RoceSelectiveSenderState} {c : scalar.host.pair.Context}
    {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {sel sel' : Option roce_selective.HostSelectiveRoceState}
    {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick} (own : g.flow = c.flow)
    (look : scalar.selective.find_sender sel c.flow = ok found) (start : Counted sel g)
    (run : scalar.host.pair.tick (transportOf g.kind found.isSome) HPCC c g next v link sel rows =
      ok (.Ok step, g', seq, sourced, pfc, sel', rows')) :
    fixedOf g' = fixedOf g ∧ recorded sel' = recorded sel ∧
      (Counted sel g → (Idle g → Idle g') ∧ Counted sel' g') ∧
      (∀ other, other.flow ≠ g.flow → Counted sel other → Counted sel' other) ∧ ¬∃ t, g.kind = .Tcp t := by
  have flow := (ticked run).flow
  by_cases hpcc : ∃ q, g.kind = .Hpcc q
  · obtain ⟨q, kind⟩ := hpcc
    rw [transport_hpcc kind, tick_hpcc] at run
    obtain ⟨⟨r, a, b, d, e⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨_, fixed, idle, counted⟩ := hpcc_keeps start one
    exact ⟨fixed, rfl, fun _ => ⟨idle, counted⟩, fun _ _ c => c, fun ⟨t, is⟩ => by cases kind.symm.trans is⟩
  by_cases swift : ∃ q, g.kind = .Swift q
  · obtain ⟨q, kind⟩ := swift
    rw [transport_swift kind, tick_swift] at run
    obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨fixed, idle, counted⟩ := swift_keeps start one
    exact ⟨fixed, rfl, fun _ => ⟨idle, counted⟩, fun _ _ c => c, fun ⟨t, is⟩ => by cases kind.symm.trans is⟩
  rw [transport_other hpcc swift] at run
  obtain ⟨back, find⟩ := mut_found look
  unfold scalar.host.pair.tick at run
  cases found with
  | none =>
    rw [show protocolOf (none : Option roce_selective.RoceSelectiveSenderState).isSome = scalar.host.pair.GO_BACK_N from rfl, ite_eq_left rfl] at run
    obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨r, r', K⟩ := go_back_n_keeps one
    obtain ⟨fixed, idle, counted⟩ := K.renews flow ⟨back, own ▸ find⟩
    exact ⟨fixed, rfl, fun c => ⟨fun i => idle i c, counted c⟩, fun _ _ c => c, fun ⟨t, is⟩ => by cases K.before.symm.trans is⟩
  | some s =>
    have ne : scalar.host.pair.SELECTIVE ≠ scalar.host.pair.GO_BACK_N := fun eq => by
      have := congrArg UScalar.val eq; simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N] at this
    rw [show protocolOf (some s).isSome = scalar.host.pair.SELECTIVE from rfl, ite_eq_right ne, ite_eq_left rfl] at run
    obtain ⟨r, r', s1, s2, back1, kind, find1, rfl, K⟩ := selective_repeat_keeps run
    obtain ⟨fixed, records, mine, others⟩ := K.renews kind flow (own ▸ find1)
    exact ⟨fixed, records, mine, others, fun ⟨t, is⟩ => by cases kind.symm.trans is⟩

/-- **The tick keeps what the run says of the host's senders.** -/
theorem PairTicks.renewed {HPCC : Bool} {flow : event.FlowId} {k : Kept} {free : Bool} {a : Raw} {b : Born} (does : PairTicks HPCC flow k free a b)
    (alone : ∀ {i : stage_index.HostStageSlot} {position : Usize}, k.index = some i →
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) →
      ∀ {j g}, k.state.generators.val[j]? = some g → (g.flow = flow ↔ j = position.val))
    (counted : ∀ g ∈ k.state.generators.val, Counted k.state.roce_selective g) : Renewed k { k with state := b.state, segments := b.segments } := by
  obtain ⟨found, position, g, count, step, g', seq, sourced, pfc, sel, ⟨i, index, first⟩, at', look, _, run, rfl⟩ := does
  have own : g.flow = flow := (alone index first at').mpr rfl
  obtain ⟨fixed, records, mine, others, plain⟩ := tick_keeps own look (counted g (List.mem_of_getElem? at')) run
  obtain ⟨idle, counted'⟩ := mine (counted g (List.mem_of_getElem? at'))
  have flow' := (ticked run).flow
  have away : ∀ {j other}, j ≠ position.val → k.state.generators.val[j]? = some other → other.flow ≠ g.flow :=
    fun ne there same => ne ((alone index first there).mp (same.trans own))
  refine .sends (fun j g0 there rests => ?_) (fun all g0 mem => ?_) ?_ records rfl rfl (fun j g0 g1 there now tcp => ?_)
  · by_cases here : j = position.val
    · subst here
      obtain rfl := Option.some.inj (at'.symm.trans there)
      refine ⟨g', ?_, flow', idle rests⟩
      simp only [alloc.vec.Vec.set_val_eq]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
    · refine ⟨g0, ?_, rfl, rests⟩
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm here)]
      exact there
  · simp only [alloc.vec.Vec.set_val_eq] at mem
    obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp mem
    by_cases here : j = position.val
    · subst here
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
      obtain rfl := Option.some.inj there
      exact counted'
    · rw [List.getElem?_set_ne (Ne.symm here)] at there
      exact others g0 (away here there) (all g0 (List.mem_of_getElem? there))
  · simp only [alloc.vec.Vec.set_val_eq]
    exact set_view at' _ fixed
  · simp only [alloc.vec.Vec.set_val_eq] at now
    by_cases here : j = position.val
    · subst here
      obtain rfl := Option.some.inj (at'.symm.trans there)
      exact absurd tcp plain
    · rw [List.getElem?_set_ne (Ne.symm here)] at now
      exact Option.some.inj (there.symm.trans now) ▸ .same

end DispatchProof.HostArm
