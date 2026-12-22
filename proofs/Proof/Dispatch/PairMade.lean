import Proof.Dispatch.PairTick
import Proof.Dispatch.Sizes

/-! # What a tick makes

One tick of a queue pair makes at most one packet: unmarked data of the pair's flow,
with the next id of the host's counter. The pair keeps its flow. This follows from the
success of the shipped step, for each of the four transports. -/

namespace DispatchProof.PairTick

open Aeneas Aeneas.Std Result RustTime Sizes

/-- The id of the new packet, if there is one, is the counter's next value. -/
def Issued (node : event.NodeId) (count next seq : U64) : Option event.PayloadId → Prop
  | none => seq = next
  | some id => event.PayloadId.from_node_sequence node count next = ok (some id) ∧ seq.val = next.val + 1

/-- What the step of the pair `g` leaves and makes. -/
structure Made (c : scalar.host.pair.Context) (g g' : image.FlowGeneratorState) (next seq : U64)
    (data : Option image.PacketDescriptor) : Prop where
  flow : g'.flow = g.flow
  issued : Issued c.node c.node_count next seq (data.map (·.id))
  packet : ∀ d, data = some d → d.flow = c.flow ∧ HostArm.kindOf d.kind = .data ∧ d.ecn_marked = false

/-- Both checked steps of the counters were possible. -/
private theorem counted {node : event.NodeId} {count next next' : U64} {id : event.PayloadId}
    {o o' : Option _} {r : core.result.Result event.PayloadId scalar.ExecutionError}
    {r' : core.result.Result U64 scalar.ExecutionError} {e e' : scalar.ExecutionError}
    (alloc : scalar.allocate_payload_id node count next = ok o) (named : core.option.Option.ok_or o e = ok r)
    (one : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue id))
    (grown : lift (U64.checked_add next 1#u64) = ok o') (room : core.option.Option.ok_or o' e' = ok r')
    (two : core.result.Result.Insts.CoreOpsTry.branch r' = ok (.Continue next')) :
    Issued node count next next' (some id) := by
  cases present one named
  cases present two room
  exact ⟨alloc, plus (Completion.same grown)⟩

section
attribute [local irreducible] U64.checked_add

local macro "allocates" f:ident : tactic => `(tactic| (
  unfold $f
  unwind
  all_goals intro id eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact counted ‹scalar.allocate_payload_id _ _ _ = _› ‹_› ‹_› ‹_› ‹_› ‹_›)))

theorem qp_allocates {node : event.NodeId} {count next sourced : U64} :
    Holds (scalar.qp.allocate node count next sourced) fun res =>
      ∀ id, res.1 = .Ok id → Issued node count next res.2.1 (some id) := by
  allocates scalar.qp.allocate

theorem hpcc_allocates {node : event.NodeId} {count next sourced : U64} :
    Holds (scalar.hpcc.allocate node count next sourced) fun res =>
      ∀ id, res.1 = .Ok id → Issued node count next res.2.1 (some id) := by
  allocates scalar.hpcc.allocate

theorem selective_allocates {node : event.NodeId} {count next sourced : U64} :
    Holds (scalar.selective.allocate node count next sourced) fun res =>
      ∀ id, res.1 = .Ok id → Issued node count next res.2.1 (some id) := by
  allocates scalar.selective.allocate

theorem swift_allocates {node : event.NodeId} {count next sourced : U64} :
    Holds (scalar.swift.allocate node count next sourced) fun res =>
      ∀ id, res.1 = .Ok id → Issued node count next res.2.1 (some id) := by
  allocates scalar.swift.allocate

end

/-! ## Go-back-N -/

theorem settled {g : image.FlowGeneratorState} {s : image.RoceGenerator} {status : image.GeneratorStatus} :
    Holds (scalar.settle_roce_sender g s status) fun g' => g'.flow = g.flow := by
  unfold scalar.settle_roce_sender
  unwind; rfl

theorem qp_sends {g : image.FlowGeneratorState} {r : image.RoceGenerator} {next sourced count now : U64}
    {node : event.NodeId} {flow : event.FlowId} :
    Holds (scalar.qp.send g r next sourced node count now flow) fun res =>
      ∀ e timer, res.1 = .Ok (e, timer) →
        Issued node count next res.2.2.2.1 (e.map (·.payload)) ∧ res.2.1.flow = g.flow := by
  unfold scalar.qp.send
  unwind
  all_goals intro e timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, rfl⟩)
    | (cases eq; exact ⟨qp_allocates _ ‹scalar.qp.allocate _ _ _ _ = _› _ (went ‹_›), rfl⟩)

theorem qp_reschedules {g : image.FlowGeneratorState} {r : image.RoceGenerator} {flow : event.FlowId}
    {e : Option roce.RoceEmission} {now stop : U64} :
    Holds (scalar.qp.reschedule g r flow e now stop) fun res => res.2.1.flow = g.flow := by
  unfold scalar.qp.reschedule
  dsimp only
  unwind
  all_goals rfl

theorem qp_paces {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {next sourced count stop : U64}
    {node : event.NodeId} {flow : event.FlowId} {parent : event.Event} {priority : T} :
    Holds (scalar.qp.pace cls g r next sourced node count parent flow stop priority) fun res =>
      ∀ tick, res.1 = .Ok tick →
        Issued node count next res.2.2.2.1 (tick.emission.map (·.payload)) ∧ res.2.1.flow = g.flow := by
  unfold scalar.qp.pace
  unwind
  all_goals intro tick eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       have settle := settled _ ‹scalar.settle_roce_sender _ _ _ = _›
       have plan := qp_reschedules _ ‹scalar.qp.reschedule _ _ _ _ _ _ = _›
       first
         | (have sent := qp_sends _ ‹scalar.qp.send _ _ _ _ _ _ _ _ = _› _ _ (went ‹_›)
            exact ⟨sent.1, settle.trans (plan.trans sent.2)⟩)
         | exact ⟨rfl, settle.trans plan⟩)
    | (cases eq; have settle := settled _ ‹scalar.settle_roce_sender _ _ _ = _›; exact ⟨rfl, settle⟩)

/-- One emission becomes one packet of the pair. -/
private theorem data_of {c : scalar.host.pair.Context} {next seq : U64} {e : Option roce.RoceEmission}
    {o : Option image.PacketDescriptor} (issued : Issued c.node c.node_count next seq (e.map (·.payload)))
    (map : match (generalizing := false) e with
      | none => o = none
      | some e => ∃ data, scalar.qp.data c.flow c.parent.key.time_ns e = ok data ∧ o = some data) :
    Issued c.node c.node_count next seq (o.map (·.id)) ∧
      ∀ d, o = some d → d.flow = c.flow ∧ HostArm.kindOf d.kind = .data ∧ d.ecn_marked = false := by
  cases e with
  | none => subst map; exact ⟨issued, fun _ eq => by cases eq⟩
  | some e =>
    obtain ⟨data, made, rfl⟩ := map
    cases Completion.same made
    exact ⟨issued, fun d eq => by cases eq; exact ⟨rfl, rfl, rfl⟩⟩

theorem parks {gate : scalar.pfc.park.Gate} {cls : U8} {position : Usize} {g : image.FlowGeneratorState}
    {s : image.RoceGenerator} : Holds (scalar.pfc.park.tick gate cls position g s) fun res => res.2.flow = g.flow := by
  unfold scalar.pfc.park.tick
  unwind
  all_goals first
    | rfl
    | (have settle := settled _ ‹scalar.settle_roce_sender _ _ _ = _›; exact settle)

theorem link_ticks {A B C : Type} {a : scalar.pfc.reception.Controllers A} {b : scalar.pfc.reception.Parked B}
    {c : core.ops.function.FnOnce C Unit (core.result.Result U8 scalar.ExecutionError)} {position : Usize}
    {g : image.FlowGeneratorState} {s : image.RoceGenerator} {link : Option (scalar.pfc.host.Link A B)} {cls : C} :
    Holds (scalar.pfc.host.tick a b c position g s link cls) fun res => res.2.1.flow = g.flow := by
  unfold scalar.pfc.host.tick
  unwind
  all_goals first
    | rfl
    | (have parked := parks _ ‹scalar.pfc.park.tick _ _ _ _ _ = _›; exact parked)

/-- The packet of an emission, from the closure that builds it. -/
private theorem mapped {F : Type} {f : F} {inst : core.ops.function.FnOnce F roce.RoceEmission image.PacketDescriptor}
    {e : Option roce.RoceEmission} {o : Option image.PacketDescriptor} {flow : event.FlowId} {now : U64}
    (run : core.option.Option.map inst e f = ok o)
    (call : ∀ e d, inst.call_once f e = ok d → scalar.qp.data flow now e = ok d) :
    match (generalizing := false) e with
      | none => o = none
      | some e => ∃ data, scalar.qp.data flow now e = ok data ∧ o = some data := by
  cases e with
  | none => exact (Completion.same run).symm
  | some e =>
    obtain ⟨d, made, run⟩ := Completion.bound run
    exact ⟨d, call _ _ made, (Completion.same run).symm⟩

theorem go_back_n_made {HPCC : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.go_back_n HPCC c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    Made c g g' next seq step.data := by
  obtain ⟨roce, controller, due, g1, _, _, _, case⟩ := go_back_n_ticked run
  have gate : ∀ {b}, scalar.host.link_gate HPCC (gateClass HPCC) link c.position g due (c.network, c.flow) =
      ok (.Ok b, pfc, g1) → g1.flow = g.flow := by
    intro b run
    have all : Holds (scalar.host.link_gate HPCC (gateClass HPCC) link c.position g due (c.network, c.flow))
        fun res => res.2.2.flow = g.flow := by
      unfold scalar.host.link_gate
      unwind
      all_goals first
        | rfl
        | (have ticked := link_ticks _ ‹scalar.pfc.host.tick _ _ _ _ _ _ _ _ = _›; exact ticked)
    exact all _ run
  rcases case with ⟨_, closed, rfl, rfl, rfl, rfl⟩ | ⟨opened, paced, roce', run, _, _, made⟩
  · have none' : scalar.host.pair.PARKED.data = none := by unfold scalar.host.pair.PARKED; rfl
    exact ⟨gate closed, by rw [none']; rfl, fun d eq => by rw [none'] at eq; cases eq⟩
  · obtain ⟨issued, flow⟩ := qp_paces _ run _ rfl
    obtain ⟨issued, packet⟩ := data_of issued made
    exact ⟨flow.trans (gate opened), issued, packet⟩

/-! ## HPCC -/

theorem hpcc_settled {g : image.FlowGeneratorState} {s : hpcc.HpccGenerator} {status : image.GeneratorStatus} :
    Holds (scalar.hpcc.settle_sender g s status) fun g' => g'.flow = g.flow := by
  unfold scalar.hpcc.settle_sender
  unwind; rfl

theorem hpcc_sends {g : image.FlowGeneratorState} {r : hpcc.HpccGenerator} {next sourced count now : U64}
    {node : event.NodeId} {flow : event.FlowId} :
    Holds (scalar.hpcc.pace_emit g r next sourced node count now flow) fun res =>
      ∀ e timer, res.1 = .Ok (e, timer) →
        Issued node count next res.2.2.2.1 (e.map (·.1.payload)) ∧ res.2.1.flow = g.flow := by
  unfold scalar.hpcc.pace_emit
  unwind
  all_goals intro e timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, rfl⟩)
    | (cases eq; exact ⟨hpcc_allocates _ ‹scalar.hpcc.allocate _ _ _ _ = _› _ (went ‹_›), rfl⟩)

theorem hpcc_reschedules {g : image.FlowGeneratorState} {r : hpcc.HpccGenerator} {flow : event.FlowId}
    {e : Bool} {now stop : U64} :
    Holds (scalar.hpcc.pace_reschedule g r e now flow stop) fun res => res.2.1.flow = g.flow := by
  unfold scalar.hpcc.pace_reschedule
  unwind
  all_goals rfl

theorem hpcc_paces {g : image.FlowGeneratorState} {r : hpcc.HpccGenerator} {next sourced count stop : U64}
    {node : event.NodeId} {flow : event.FlowId} {parent : event.Event} :
    Holds (scalar.hpcc.pace g r next sourced node count parent flow stop) fun res =>
      ∀ tick, res.1 = .Ok tick →
        Issued node count next res.2.2.2.1 (tick.emission.map (·.1.payload)) ∧ res.2.1.flow = g.flow := by
  unfold scalar.hpcc.pace
  unwind
  all_goals intro tick eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       have sent := hpcc_sends _ ‹scalar.hpcc.pace_emit _ _ _ _ _ _ _ _ = _› _ _ (went ‹_›)
       have settle := hpcc_settled _ ‹scalar.hpcc.settle_sender _ _ _ = _›
       have plan := hpcc_reschedules _ ‹scalar.hpcc.pace_reschedule _ _ _ _ _ _ = _›
       exact ⟨sent.1, settle.trans (plan.trans sent.2)⟩)
    | (cases eq; have settle := hpcc_settled _ ‹scalar.hpcc.settle_sender _ _ _ = _›; exact ⟨rfl, settle⟩)

theorem hpcc_gated {position : Usize} {net : image.SimulationImage} {flow : event.FlowId}
    {g : image.FlowGeneratorState} {r : hpcc.HpccGenerator} {link : Option image.HostPfcState} :
    Holds (scalar.hpcc.gate_tick position net flow g r link) fun res => res.2.1.flow = g.flow := by
  unfold scalar.hpcc.gate_tick
  unwind
  all_goals first
    | rfl
    | (have settle := hpcc_settled _ ‹scalar.hpcc.settle_sender _ _ _ = _›; exact settle)

theorem hpcc_data {flow : event.FlowId} {now wire : U64} {e : roce.RoceEmission} :
    Holds (scalar.hpcc.data_packet flow now e wire) fun res => ∀ d, res = .Ok d →
      d.id = e.payload ∧ d.flow = flow ∧ HostArm.kindOf d.kind = .data ∧ d.ecn_marked = false := by
  unfold scalar.hpcc.data_packet
  unwind
  all_goals intro d eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem hpcc_made {c : scalar.host.pair.Context} {g : image.FlowGeneratorState} {next v : U64}
    {link : Option image.HostPfcState} :
    Holds (scalar.host.pair.hpcc c g next v link) fun res =>
      ∀ step, res.1 = .Ok step → Made c g res.2.1 next res.2.2.1 step.data := by
  have none' : scalar.host.pair.PARKED.data = none := by unfold scalar.host.pair.PARKED; rfl
  unfold scalar.host.pair.hpcc
  unwind
  all_goals intro step eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       have gate := hpcc_gated _ ‹scalar.hpcc.gate_tick _ _ _ _ _ _ = _›
       exact ⟨gate, by rw [none']; rfl,
         fun d eq => by rw [none'] at eq; cases eq⟩)
    | (cases eq
       have gate := hpcc_gated _ ‹scalar.hpcc.gate_tick _ _ _ _ _ _ = _›
       have paced := hpcc_paces _ ‹scalar.hpcc.pace _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›)
       first
         | (have parked := ‹(_ : Option (_ × _)) = none›
            rw [parked] at paced
            exact ⟨paced.2.trans gate, paced.1, fun d eq => by cases eq⟩)
         | (have sent := ‹(_ : Option (_ × _)) = some _›
            rw [sent] at paced
            obtain ⟨id, packet⟩ := hpcc_data _ ‹scalar.hpcc.data_packet _ _ _ _ = _› _ (went ‹_›)
            exact ⟨paced.2.trans gate, by rw [Option.map_some, id]; exact paced.1,
              fun d eq => by cases eq; exact packet⟩))

/-! ## Swift -/

theorem swift_made {c : scalar.host.pair.Context} {g : image.FlowGeneratorState} {next v : U64}
    {link : Option image.HostPfcState} {rows : scalar.host.RoceRows} :
    Holds (scalar.host.pair.swift c g next v link rows) fun res =>
      ∀ step, res.1 = .Ok step → Made c g res.2.1 next res.2.2.1 step.data := by
  have paces : ∀ {full blocked : Bool} {s : image.SwiftGenerator},
      Holds (scalar.swift.pace c.node c.node_count c.parent c.flow c.network.stop_time_ns full blocked g s next v)
        fun res => ∀ out, res.1 = .Ok out → Made c g res.2.1 next res.2.2.2.1 out.data := by
    intro full blocked s
    unfold scalar.swift.pace
    unwind
    all_goals intro out eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact ⟨rfl, rfl, fun d eq => by cases eq⟩)
      | (cases eq
         have built := ‹scalar.swift.data_packet _ _ _ _ = _›
         cases Completion.same built
         exact ⟨rfl, swift_allocates _ ‹scalar.swift.allocate _ _ _ _ = _› _ (went ‹_›),
           fun d eq => by cases eq; exact ⟨rfl, rfl, rfl⟩⟩)
  unfold scalar.host.pair.swift
  unwind
  all_goals intro step eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact paces _ ‹scalar.swift.pace _ _ _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›))

/-! ## Selective retransmission -/

theorem selective_settled {g : image.FlowGeneratorState} {s : image.RoceGenerator}
    {sel : roce_selective.RoceSelectiveSenderState} {status : image.GeneratorStatus} :
    Holds (scalar.selective.settle_selective_sender g s sel status) fun g' => g'.flow = g.flow := by
  unfold scalar.selective.settle_selective_sender
  unwind; rfl

theorem selective_sends {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {next sourced count now : U64}
    {node : event.NodeId} {flow : event.FlowId} :
    Holds (scalar.selective.send g r s next sourced node count now flow) fun res =>
      ∀ e timer, res.1 = .Ok (e, timer) →
        Issued node count next res.2.2.2.2.1 (e.map (·.payload)) ∧ res.2.1.flow = g.flow := by
  unfold scalar.selective.send
  unwind
  all_goals intro e timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, rfl⟩)
    | (cases eq; exact ⟨selective_allocates _ ‹scalar.selective.allocate _ _ _ _ = _› _ (went ‹_›), rfl⟩)

/-- The choice of the next tick leaves the counter of the ids. -/
private theorem planned {p : Prop} [Decidable p] {q : Bool} {A B C D : Type} {next : U64}
    {a : A} {b : B} {v : C} {d : D} {inner : Result (A × B × U64 × C × Option U64)} {last : Option U64}
    {st : D} {x : A × B × U64 × C × D × Option U64}
    (run : (if p then ok (a, b, next, v, d, last) else do
      let (b6, b7, i, i1, o1) ← inner
      ok (b6, b7, i, i1, st, o1)) = ok x) (keep : Holds inner fun r => r.2.2.1 = next) : x.2.2.1 = next := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨r, step, run⟩ := Completion.bound run
    cases Completion.same run
    exact keep _ step

theorem selective_paces {T : Type}
    {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {next sourced count stop : U64} {node : event.NodeId} {flow : event.FlowId} {parent : event.Event}
    {before : Option roce_selective.RoceSelectiveSenderView} {priority : T} :
    Holds (scalar.selective.pace cls g r s next sourced node count parent flow stop before priority) fun res =>
      ∀ tick, res.1 = .Ok tick →
        Issued node count next res.2.2.2.2.1 (tick.emission.map (·.payload)) ∧ res.2.1.flow = g.flow := by
  unfold scalar.selective.pace
  unwind
  all_goals intro tick eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       have settle := selective_settled _ ‹scalar.selective.settle_selective_sender _ _ _ _ = _›
       have sent := selective_sends _ ‹scalar.selective.send _ _ _ _ _ _ _ _ _ = _› _ _ (went ‹_›)
       first
         | exact ⟨sent.1, settle.trans sent.2⟩
         | (have still := planned (q := true) ‹_› (by unwind; all_goals rfl)
            exact ⟨by rw [still]; exact sent.1, settle.trans sent.2⟩))
    | (cases eq; have settle := selective_settled _ ‹scalar.selective.settle_selective_sender _ _ _ _ = _›; exact ⟨rfl, settle⟩)

theorem selective_gated {a : event.Event} {flow : event.FlowId} {position : Usize}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {link : Option image.HostPfcState} {net : image.SimulationImage}
    {before : Option roce_selective.RoceSelectiveSenderView} :
    Holds (scalar.selective.gate_tick a flow position g r s link net before) fun res =>
      ∀ step, res.1 = .Ok step → res.2.1.flow = g.flow ∧ ∀ t, step = some t → t.emission = none := by
  unfold scalar.selective.gate_tick
  unwind
  all_goals intro step eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, fun _ eq => by cases eq⟩)
    | (cases eq
       have settle := selective_settled _ ‹scalar.selective.settle_selective_sender _ _ _ _ = _›
       exact ⟨settle,
         fun _ eq => by cases eq; rfl⟩)

theorem selective_made {c : scalar.host.pair.Context} {g : image.FlowGeneratorState} {next v : U64}
    {link : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {rows : scalar.host.RoceRows} :
    Holds (scalar.host.pair.selective_repeat c g next v link sel rows) fun res =>
      ∀ step, res.1 = .Ok step → Made c g res.2.1 next res.2.2.1 step.data := by
  have ticks : ∀ {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {before},
      Holds (scalar.selective.tick g r s next v link c.network c.node c.node_count c.parent c.flow c.position before)
        fun res => ∀ tick, res.1 = .Ok tick →
          Issued c.node c.node_count next res.2.2.2.2.1 (tick.emission.map (·.payload)) ∧ res.2.1.flow = g.flow := by
    intro r s before
    unfold scalar.selective.tick
    unwind
    all_goals intro tick eq
    all_goals first
      | (simp at eq; done)
      | (have gate := selective_gated _ ‹scalar.selective.gate_tick _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›)
         have paced := selective_paces _ ‹scalar.selective.pace _ _ _ _ _ _ _ _ _ _ _ _ _ = _› _ eq
         exact ⟨paced.1, paced.2.trans gate.1⟩)
      | (cases eq
         have gate := selective_gated _ ‹scalar.selective.gate_tick _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›)
         exact ⟨by rw [gate.2 _ rfl]; rfl, gate.1⟩)
  unfold scalar.host.pair.selective_repeat
  unwind
  all_goals intro step eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       obtain ⟨issued, flow⟩ := ticks _ ‹scalar.selective.tick _ _ _ _ _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›)
       have map := mapped (flow := c.flow) (now := c.parent.key.time_ns) ‹core.option.Option.map _ _ _ = _›
         fun _ _ call => call
       have made := data_of (c := c) issued map
       exact ⟨flow, made.1, made.2⟩)

/-! ## Every transport -/

/-- **What a tick makes**, whatever the transport. -/
theorem ticked {PAIR : U8} {HPCC : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState}
    {sel sel' : Option roce_selective.HostSelectiveRoceState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.tick PAIR HPCC c g next v link sel rows =
      ok (.Ok step, g', seq, sourced, pfc, sel', rows')) : Made c g g' next seq step.data := by
  unfold scalar.host.pair.tick at run
  split at run
  · obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := Completion.bound run
    cases Completion.same run
    exact go_back_n_made one
  · split at run
    · exact selective_made _ run _ rfl
    · split at run
      · obtain ⟨⟨r, a, b, d, e, f⟩, one, run⟩ := Completion.bound run
        cases Completion.same run
        exact swift_made _ one _ rfl
      · obtain ⟨⟨r, a, b, d, e⟩, one, run⟩ := Completion.bound run
        cases Completion.same run
        exact hpcc_made _ one _ rfl

end DispatchProof.PairTick
