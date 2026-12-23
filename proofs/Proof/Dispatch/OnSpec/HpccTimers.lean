import Proof.Dispatch.OnSpec.HpccReceiver
import Proof.Dispatch.OnSpec.HpccReply
import Proof.Dispatch.OnSpec.SelectiveRows

/-! # The timers of an HPCC sender

`hpcc_timeout` is the step of a retransmission timer (`HpccSpec.Sender.timeout`), and `hpcc_tick` the step of a pacing timer
(`HpccSpec.Sender.tick`, or `HpccSpec.Sender.pause` on a closed link). Neither reads the telemetry that the host keeps for the sender, so each
theorem holds for every `history`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open HpccProof (SenderHolds SenderStill senderOf linkClosed parkedAt)

/-! ## The retransmission timer -/

/-- The timer event is the current timeout of the sender. -/
def HpccDue (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (a : Raw) : Prop :=
  (senderOf g q []).deadline = some a.key.time_ns.val ∧ a.payload = q.pacing_timer_payload

/-- **A timeout is a step of the HPCC specification** (`HpccSpec.Sender.timeout`): the sender goes back to its oldest unacknowledged byte, and keeps its
    window and its rate. The new timers are those of the step, and the host has the position of the pair in the set of its class only as long as
    the pair needs a restart. -/
def HpccTimedOutOnSpec (net : image.SimulationImage) (flow : event.FlowId) (link : Option image.HostPfcState) (position : Usize)
    (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (a : Raw) (new : Renewal) (q' : hpcc.HpccGenerator) : Prop :=
  ∃ cls : U8, scalar.image_flow_priority net flow = ok (.Ok cls) ∧
    (∀ history, senderOf new.generator q' history =
      (senderOf g q history).timeout (HpccProof.flowOf q) a.key.time_ns.val net.stop_time_ns.val) ∧
    let s := (senderOf g q []).timeout (HpccProof.flowOf q) a.key.time_ns.val net.stop_time_ns.val
    new.deadline.map (·.val) = s.deadline ∧ new.tick.map (·.val) = HpccSpec.scheduled (senderOf g q []) s ∧
    new.generator.kind = .Hpcc q' ∧ SenderStill g q new.generator q' ∧
    HostArm.released link cls (if Pending (HpccProof.flowOf q) s then none else some position) = ok new.pfc

theorem Holding.expires {net : image.SimulationImage} {flow : event.FlowId} {link : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {a : Raw}
    {new : Renewal} (holding : Holding g q) (kind : g.kind = .Hpcc q) (run : hpccQp net flow link sel position g a (some new)) :
    HpccDue g q a ∧ new.selective = sel ∧ ∃ q', HpccTimedOutOnSpec net flow link position g q a new q' := by
  obtain ⟨q0, kind', live, cls, deadline, q', prio, late, left, same', due⟩ := run
  cases kind.symm.trans kind'
  refine ⟨(HpccProof.live_spec (history := []) live).mp rfl, same', q', cls, prio, fun history => (HpccProof.timeout_spec (holding.with history) live late).1, ?_⟩
  obtain ⟨state, time, tick, holds, is, still⟩ := HpccProof.timeout_spec holding live late
  refine ⟨by rw [due]; exact time.symm, tick, is, still, ?_⟩
  rw [← state, ← still.same, ← parks_pending holds, ← waits_parks]
  exact left

/-- **A timeout of an HPCC sender.** Nothing else changes at the host. -/
def HpccTimeout (net : image.SimulationImage) (a : Raw) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (position : Usize) (g : image.FlowGeneratorState) (q q' : hpcc.HpccGenerator) (new : Renewal),
    k.state.generators.val[position.val]? = some g ∧ g.kind = .Hpcc q ∧ HpccDue g q a ∧
    HpccTimedOutOnSpec net g.flow k.state.pfc position g q a new q' ∧
    Fires input a seq { k with state := { k.state with generators := k.state.generators.set position new.generator, pfc := new.pfc } }
      (Alarm.timers new.tick new.deadline) res

/-- **An HPCC sender whose timer is out of date** ignores it. -/
def HpccExpired (im : SimulationImage Rows) (a : Raw) (input : RoleState Rows .host) : Prop :=
  ∃ (position : Usize) (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator),
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow.val = tokenFlow im a ∧ g.kind = .Hpcc q ∧ ¬HpccDue g q a

/-- A timer of the flow `n` is for a Swift sender of the host. -/
def SwiftSender (k : HostArm.Kept) (n : Nat) : Prop := ∃ g ∈ k.state.generators.val, g.flow.val = n ∧ ∃ q, g.kind = .Swift q

/-- The image has no Swift sender. -/
def SwiftFree (im : image.SimulationImage) : Prop := ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind ≠ .Swift q

/-- No call changes the kind of a sender, so a run from such an image has no Swift sender. -/
theorem SwiftFree.here {net : image.SimulationImage} {slot n : Nat} {k : HostArm.Kept} {s₀ : image.HostState} (free : SwiftFree net)
    (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) : ¬SwiftSender k n := by
  rintro ⟨g, mem, _, q, is⟩
  obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
  obtain ⟨g₀, at₀, fixed⟩ := now.fixed_at first at'
  have kinds := congrArg Prod.snd fixed
  simp only [fixedOf, is] at kinds
  cases kind : g₀.kind <;> rw [kind] at kinds <;> try cases kinds
  exact free s₀ (List.mem_of_getElem? first) g₀ (List.mem_of_getElem? at₀) _ kind

variable {net : image.SimulationImage} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {a : Raw}

/-- **Each timer of an HPCC sender is a timeout of the specification**, or it is out of date and nothing changes. A timer that is not for a RoCE
    sender is for such a sender, or for one that uses Swift. -/
theorem hpcc_timeout {image : SimulationImage Rows} {h : model.TransitionHandler} {mark : Bool} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} (one : OneSender net) (now : OccursAt net slot input.privateState.rest)
    (all : Senders net ⟨id, .host, slot⟩ input)
    (call : Alarm.Alarms image (Renews (tokenFlow image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (other : OtherSender input.privateState.rest (tokenFlow image a)) :
    HpccTimeout net a seq input res ∨ HpccExpired image a input ∧ Fires input a seq input.privateState.rest [] res ∨
      SwiftSender input.privateState.rest (tokenFlow image a) := by
  obtain ⟨_, _, kind, _, _, _, _, _, _, rest, ops, last, out, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨flow, position, i, g, new, carried, index, first, at', step, how⟩ := renews
  have own : g.flow = flow := now.occurs.named index first at'
  subst own
  have mem := List.mem_of_getElem? at'
  rw [now.occurs.image] at step
  have here : Unpaired g := by
    obtain ⟨g', mem', token', not⟩ := other
    obtain ⟨j, at2⟩ := List.getElem?_of_mem mem'
    have same' : j = position.val := now.single one _ _ _ _ at2 at' (UScalar.eq_of_val_eq (token'.trans carried.symm))
    subst same'
    cases Option.some.inj (at2.symm.trans at')
    exact not
  rcases step with ⟨_, step⟩ | step | step | step
  · obtain ⟨r, is, _⟩ := step; exact absurd is (here r)
  · obtain ⟨r, _, _, is, _⟩ := step; exact absurd is (here r)
  · have ⟨q, is, how'⟩ := step
    cases new with
    | none =>
      obtain ⟨rfl, rfl⟩ := how
      exact .inr (.inl ⟨⟨position, g, q, at', carried, is, fun due => nomatch (HpccProof.live_spec (history := []) how').mpr due⟩, rfl, rfl, rfl⟩)
    | some new =>
      obtain ⟨rfl, rfl⟩ := how
      obtain ⟨due, kept, q', spec⟩ := (all.window now mem is).expires is step
      refine .inl ⟨position, g, q, q', new, at', is, due, spec, ?_, rfl, rfl⟩
      refine congrArg (fun rest => (Alarm.rung (n := ⟨id, .host, slot⟩) a seq.val input rest (Alarm.timers new.tick new.deadline)).nextState) ?_
      exact congrArg (fun s => ({ input.privateState.rest with state := { input.privateState.rest.state with
        generators := input.privateState.rest.state.generators.set position new.generator, pfc := new.pfc, roce_selective := s } } :
        HostArm.Kept)) kept
  · obtain ⟨q, is, _⟩ := step
    exact .inr (.inr ⟨g, mem, carried, q, is⟩)

/-! ## The pacing timer -/

/-- **The packet of a tick**: the data of the step, with the payload identifier `id` and the time of the tick. -/
def HpccPacket (flow : event.FlowId) (now : U64) (data : Option HpccSpec.Data) (id : event.PayloadId) (packet : Option image.PacketDescriptor) : Prop :=
  match data with
  | none => packet = none
  | some d => ∃ (p : image.PacketDescriptor) (header : hpcc.HpccDataHeader), packet = some p ∧ p.id = id ∧ p.flow = flow ∧ p.size_bytes.val = d.wire ∧
      p.ecn_marked = false ∧ p.kind = .HpccData header ∧ header.psn.val = d.psn ∧ header.sent_time_ns = now ∧ header.payload_bytes.val = d.bytes ∧
      header.retransmission = d.retransmission

/-- **A pacing tick is a step of the HPCC specification.** On a closed link the sender rests (`HpccSpec.Sender.pause`), and its position joins the set of
    its class if it needs a restart. On an open link the step is `HpccSpec.Sender.tick`, with its packet and its timers. A new packet has a new
    number of the host. -/
def HpccTickedOnSpec (net : image.SimulationImage) (position : Usize) (count : U64) (link link' : Option image.HostPfcState)
    (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (a : Raw) (next sourced next' sourced' : U64) (step : scalar.host.pair.Tick)
    (g' : image.FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop :=
  let f := HpccProof.flowOf q
  SenderStill g q g' q' ∧
  ((∃ (host host' : image.HostPfcState) (cls : U8), link = some host ∧ link' = some host' ∧ scalar.image_flow_priority net g.flow = ok (.Ok cls) ∧
      linkClosed host cls.val f (senderOf g q []) ∧ (∀ history, senderOf g' q' history = (senderOf g q history).pause) ∧
      (if (senderOf g q []).waits f then parkedAt host (core.convert.num.FromUsizeU8.from cls) position host' else host' = host) ∧
      step = scalar.host.pair.PARKED ∧ next' = next ∧ sourced' = sourced) ∨
    (∀ host, link = some host → ∀ cls : U8, scalar.image_flow_priority net g.flow = ok (.Ok cls) → ¬linkClosed host cls.val f (senderOf g q [])) ∧
      link' = link ∧
      (∀ history, senderOf g' q' history = ((senderOf g q history).tick f a.key.time_ns.val net.stop_time_ns.val).sender) ∧
      let t := (senderOf g q []).tick f a.key.time_ns.val net.stop_time_ns.val
      step.timer_ns.map (·.val) = t.timer ∧ step.tick_ns.map (·.val) = t.tick ∧
      ∃ id, HpccPacket g.flow a.key.time_ns t.data id step.data ∧
        (if t.data.isSome then id.val = idOf count.val a.target.val next.val ∧ next'.val = next.val + 1 ∧ sourced'.val = sourced.val + 1
          else next' = next ∧ sourced' = sourced))

theorem Holding.paces {net : image.SimulationImage} {flow : event.FlowId} {position : Usize} {count next sourced next' sourced' : U64}
    {link link' : Option image.HostPfcState} {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {a : Raw} {step : scalar.host.pair.Tick}
    (holding : Holding g q) (kind : g.kind = .Hpcc q) (own : g.flow = flow)
    (run : scalar.host.pair.hpcc { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g next sourced link = ok (.Ok step, g', next', sourced', link')) :
    a.payload = q.pacing_timer_payload ∧ (senderOf g q []).pacer = .armed a.key.time_ns.val ∧
      ∃ q', g'.kind = .Hpcc q' ∧ HpccTickedOnSpec net position count link link' g q a next sourced next' sourced' step g' q' := by
  subst own
  obtain ⟨armed, now, token⟩ := hpcc_due kind run
  obtain ⟨q0, g1, kind', how⟩ := PairTick.hpcc_ticked run
  cases kind.symm.trans kind'
  refine ⟨token.symm, ?_, ?_⟩
  · show HpccProof.pacerOf _ _ _ = _
    unfold HpccProof.pacerOf; rw [ite_eq_left armed, now]
  have free := holding.one armed
  rcases how with ⟨gate, rfl, rfl, rfl, rfl⟩ | ⟨gate, paced, q', pace, tick, timer, packet⟩
  · rcases HpccProof.gate_spec holding free gate with ⟨no, _⟩ | ⟨_, host, host', cls, is, is', prio, closed, _, holds, kind2, still, park⟩
    · cases no
    refine ⟨_, kind2, still, .inl ⟨host, host', cls, is, is', prio, closed, fun history => ?_, park, rfl, rfl, rfl⟩⟩
    rcases HpccProof.gate_spec (holding.with history) free gate with ⟨no, _⟩ | ⟨_, _, _, _, _, _, _, _, paused, _⟩
    · cases no
    · exact paused
  · rcases HpccProof.gate_spec holding free gate with ⟨_, eq, rfl, opened⟩ | ⟨no, _⟩
    · obtain rfl : g = g1 := eq.symm
      obtain ⟨_, data, timer', tick', _, kind2, still, alloc⟩ := HpccProof.pace_spec holding armed now pace
      refine ⟨q', kind2, still, .inr ⟨opened, rfl, fun history => (HpccProof.pace_spec (holding.with history) armed now pace).1, by rw [timer]; exact timer',
        by rw [tick]; exact tick', ?_⟩⟩
      have data : HpccProof.dataOf paced.emission = ((senderOf g q []).tick (HpccProof.flowOf q) a.key.time_ns.val net.stop_time_ns.val).data := data
      rw [← data]
      cases emission : paced.emission with
      | none =>
        rw [emission] at packet alloc
        exact ⟨a.payload, packet, by exact alloc⟩
      | some e =>
        obtain ⟨e, wire⟩ := e
        rw [emission] at packet alloc
        obtain ⟨p, made, is⟩ := packet
        obtain ⟨number, grows⟩ := hpcc_allocated alloc
        refine ⟨e.payload, ?_, by simpa [HpccProof.dataOf] using ⟨number, grows, hpcc_charged alloc⟩⟩
        obtain ⟨r, made', spec⟩ := HpccProof.data_packet_refines g.flow a.key.time_ns e wire
        cases same (made.symm.trans made')
        split at spec
        · obtain ⟨p', eq, one, two, three, four, header, five, six, seven, eight, nine⟩ := spec
          cases eq
          exact ⟨p, header, is, one, two, congrArg (·.val) three, four, five, congrArg (·.val) six, seven, eight, nine⟩
        · cases spec
    · cases no

/-- **A pacing tick of an HPCC sender.** The packet joins the queue at once. -/
def HpccTick (net : image.SimulationImage) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (position : Usize) (g g' : image.FlowGeneratorState) (q q' : hpcc.HpccGenerator) (count next sourced : U64)
    (step : scalar.host.pair.Tick) (pfc : Option image.HostPfcState) (b : Born),
    k.state.generators.val[position.val]? = some g ∧ g.kind = .Hpcc q ∧ count.val = net.nodes.val.length ∧
    a.payload = q.pacing_timer_payload ∧ (senderOf g q []).pacer = .armed a.key.time_ns.val ∧
    HpccTickedOnSpec net position count k.state.pfc pfc g q a k.state.next_payload_seq k.state.sourced_packets next sourced step g' q' ∧
    g'.kind = .Hpcc q' ∧
    b = ⟨{ k.state with
            generators := k.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced, pfc := pfc },
      k.segments, step.data.toList, [], timerOps a step.tick_ns step.timer_ns ++ readyOps a (idle input) step.data⟩ ∧
    Follows input a mark seq (takes input a none b) res

/-- **Each tick of an HPCC sender is a step of the specification.** A tick that is not for a RoCE sender is for such a sender, or for one that
    uses Swift. -/
theorem hpcc_tick {HPCC : Bool} {seq : Nat} {flow : event.FlowId} {b : Born} (one : OneSender net) (now : OccursAt net slot input.privateState.rest)
    (all : Senders net ⟨id, .host, slot⟩ input) (does : PairTicks HPCC flow input.privateState.rest (idle input) a b)
    (follows : Follows input a mark seq (takes input a none b) res) (other : OtherSender input.privateState.rest flow.val) :
    HpccTick net a mark seq input res ∨ SwiftSender input.privateState.rest flow.val := by
  obtain ⟨found, position, g, count, step, g', next, sourced, pfc, sel, finds, at', which, size, run, rfl⟩ := does
  have mem := List.mem_of_getElem? at'
  have own : g.flow = flow := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
  have here : Unpaired g := by
    obtain ⟨g', mem', token', not⟩ := other
    obtain ⟨j, at2⟩ := List.getElem?_of_mem mem'
    have same' : j = position.val := now.single one _ _ _ _ at2 at' ((UScalar.eq_of_val_eq token').trans own.symm)
    subst same'
    cases Option.some.inj (at2.symm.trans at')
    exact not
  rw [now.occurs.image] at run size
  by_cases swift : ∃ q, g.kind = .Swift q
  · exact .inr ⟨g, mem, congrArg (·.val) own, swift⟩
  by_cases hpcc : ∃ q, g.kind = .Hpcc q
  · obtain ⟨q, kind⟩ := hpcc
    rw [transport_hpcc kind, tick_hpcc] at run
    obtain ⟨⟨_, _, _, _, _⟩, inner, done⟩ := bound run
    cases same done
    obtain ⟨token, armed, q', kind', spec⟩ := (all.window now mem kind).paces kind own inner
    exact .inl ⟨position, g, g', q, q', count, next, sourced, step, pfc, _, at', kind, size, token, armed, spec, kind', rfl, follows⟩
  exfalso
  rw [transport_other hpcc swift] at run
  unfold scalar.host.pair.tick at run
  cases found with
  | none =>
    rw [ite_eq_left (by rfl)] at run
    obtain ⟨⟨_, _, _, _, _, _⟩, inner, done⟩ := bound run
    cases same done
    obtain ⟨r, _, _, _, kind, _⟩ := PairTick.go_back_n_ticked inner
    exact here r kind
  | some s =>
    rw [ite_eq_right (by simp [protocolOf, scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at run
    obtain ⟨_, _, _, _, _, kind, _⟩ := PairTick.selective_repeat_keeps run
    exact here _ kind

end DispatchProof.OnSpec
