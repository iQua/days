import Proof.Dispatch.Loaded
import Proof.Dispatch.Open
import Proof.Dispatch.PauseSound
import Proof.Dispatch.Restart
import Proof.Dispatch.Setup
import Proof.Dispatch.StartSpray
import Proof.Dispatch.Walks

/-! # What the arms ask of the image

`Open` ([Open.lean](Open.lean)) lists what the arms of a run still need. This file proves
the part of it that is a fact about the image: the channels cover each packet
(`Launch.covered`), no data packet of a TCP flow is empty (`Passed.nonempty`), each TCP
sender runs the congestion control of its flow (`Bound.controlled`), and the run starts with
the timer token of each queue pair (`Launch.loaded`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf pathsOf Known)

variable {HeapT M A Y : Type} {im : Image} {l : Launch HeapT M A Y}

/-- **What the validator checks of the senders** (`validate_generators`), beyond `Asked`: the data of a
    TCP flow are TCP segments, both ends of it agree on DCTCP, a TCP receiver has the sender of its flow and holds
    ranges of the bytes of the flow (`heard`), and the calls for a queue pair and
    for a DCQCN source returned without a refusal, and each PFC monitor of a switch has its thresholds in order (`paused`),
    and the queue pairs in the sets of the link of a host are the ones that wait for it (`waits`, by `expected_pause_parked` and
    `qp::schedule`). The last two also say that a set is in ascending order, as in each `BTreeSet`. The validator does not check `late`: a DCQCN
    source whose first tick is after the stop has room for the credit of one tick. The
    compiler starts each source without credit. The calls for an HPCC sender returned without a refusal (`windows`). The validator does not
    check the last part of `windows`: a sender whose window is closed is `Blocked`. The compiler starts each sender with an open window. -/
structure Bound (im : Image) : Prop where
  segments : ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val,
    g.flow = q.flow → (∃ t, g.kind = .Tcp t) → ∃ d, q.kind = .TcpData d
  echoes : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t → ∀ f,
    scalar.image_flow im g.flow = ok (.Ok f) → validate.tcp.dctcp t f.dctcp = ok true
  heard : ∀ s ∈ im.host_states.val, ∀ r ∈ s.tcp_receivers.val, ∃ h ∈ im.host_states.val, ∃ g ∈ h.generators.val,
    g.flow = r.flow ∧ ∃ t, g.kind = .Tcp t ∧
      validate.tcp.receive_ranges r.next_expected_sequence r.out_of_order.deref t.total_bytes = ok (.Ok ())
  pairs : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ r, g.kind = .Roce r → validate.qp.mode r = ok (.Ok ()) ∧
    r.controller.config.validate = ok (.Ok ()) ∧ validate.dcqcn.controller_state r.controller = ok (.Ok ())
  rated : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ d, g.kind = .Dcqcn d →
    ∃ (P T : Type) (read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor))
      (count : core.ops.function.Fn T (event.PayloadId × U64) Usize) (packets : P) (ticks : T) (active : Bool),
      validate.dcqcn.sender read count g d im.stop_time_ns packets ticks = ok (.Ok active)
  late : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ d, g.kind = .Dcqcn d →
    im.stop_time_ns.val < g.next_emission.departure_time_ns.val →
      d.rate.credit_quanta.val + d.controller.config.maximum_rate_bps.val * d.rate.pacing_interval_ns.val ≤ 2 ^ 128 - 1
  paused : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p, pfcOf q.pfc = some p → PauseSound p
  waits : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → HostArm.LinkSound im s s.generators.val s.stages.deref l
  windows : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind = .Hpcc q →
    (∃ path every, validate.hpcc.validate_config q.config path q.pacer.mtu_bytes q.pacer.total_bytes q.rto_ns every q.pacer.pacing_interval_ns
      q.int_wire_bytes = ok none) ∧
    (∃ hops history, validate.hpcc.validate_generator_state g q hops history = ok none) ∧
    (q.window_parked = true → g.next_emission.status = .Blocked)

/-- **Each TCP sender runs the congestion control of its flow.** -/
theorem Bound.controlled (bound : Bound im) : HostArm.Controlled im := fun s inS g inG t f kind flow =>
  TcpProof.mode_of_admission t f.dctcp (bound.echoes s inS g inG t kind f flow)

/-- **No two senders of an accepted image have one flow.** This is `one` in `Accepted`. -/
theorem Passed.single {via : Wiring.Choices} (p : Passed im via) : HostArm.OneSender im :=
  fun hi hj hp hq same => Senders.lone p.ids p.exact.1 p.sends hi hj hp hq same

/-- **Each sender of an accepted image is at the source of its flow.** This is `placed` in `Decoding.mapped`. -/
theorem Passed.placed {via : Wiring.Choices} (p : Passed im via) : ∀ n ∈ im.nodes.val, n.kind = .Host →
    ∀ h, im.host_states.val[n.state_slot.val]? = some h →
      ∀ g ∈ h.generators.val, ∃ f ∈ im.flows.val, f.id = g.flow ∧ f.source = n.id := by
  intro n declared kind h here g mem
  obtain ⟨m, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨f, source, label, place, _⟩ := Senders.placed_at p.sends declared kind here at'
  exact ⟨f, List.mem_of_getElem? place, label, source⟩

/-- Each sender of an accepted image has a flow. -/
theorem Passed.flowed {via : Wiring.Choices} (p : Passed im via) :
    ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, ∃ f ∈ im.flows.val, f.id = g.flow := by
  intro t inT g inG
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inT
  obtain ⟨n, declared, is⟩ := List.mem_filterMap.mp ((p.exact.1.2 i).mpr (List.getElem?_eq_some_iff.mp at').1)
  obtain ⟨id, k, slot⟩ := n
  cases k with
  | Switch => simp [EventProof.role] at is
  | Host =>
    obtain rfl : slot.val = i := by simpa using is
    exact (p.placed _ declared rfl t at' g inG).imp fun _ found => ⟨found.1, found.2.1⟩

theorem Passed.flow_of {via : Wiring.Choices} (p : Passed im via) :
    ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, ∃ f, HostArm.flowOf im g.flow = some f := fun t inT g inG => by
  obtain ⟨f, mem, id⟩ := p.flowed t inT g inG
  exact ⟨f, id ▸ flow_found p.flowIds mem⟩

/-- **Each packet of an accepted image has a flow** (`packets::check`). -/
theorem Passed.known {via : Wiring.Choices} (p : Passed im via) : ∀ q ∈ im.initial_packets.val, ∃ f, HostArm.flowOf im q.flow = some f :=
  p.carried.known p.flowIds p.flowed

/-- **No data packet of a TCP flow is empty.** -/
theorem Passed.nonempty {via : Wiring.Choices} (p : Passed im via) (one : HostArm.OneSender im) (bound : Bound im) :
    Edges.Nonempty im (Edges.Fits im) := by
  rintro t (⟨⟨q, mem, rfl⟩, _⟩ | fits) kind s inS g inG flow ⟨u, tcp⟩
  · obtain ⟨d, is⟩ := bound.segments q mem kind s inS g inG flow ⟨u, tcp⟩
    exact p.full q mem d is
  · have := fits.2
    simp only [kind] at this
    obtain ⟨s₀, inS₀, g₀, inG₀, own, _, least, _⟩ := this
    cases HostArm.OneSender.single one s₀ inS₀ g₀ inG₀ s inS g inG (own.trans flow.symm)
    simpa only [HostArm.fixedOf, tcp, HostArm.Transport.least] using least

/-- **`Open.covered`**: a declared channel covers each packet that the run stores. `walks` and `ledger` are the walks of
    `validate_packets_and_derive_delays` and the use of their notes in `validate_channels`. -/
theorem Launch.covered [Ord M] {mode : scalar.ObservationMode} (moded : l.SPRAY = l.im.spray.isSome) (spraying : Sprayable l.im)
    {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x)
    (fits : l.fits = Edges.Fits l.im) {t : Tables l.setting.d l.setting.image}
    (tabled : Wiring.Tabled l.setting.d l.setting.image l.setting.net t) {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last l.im)
    (stored : ∀ p, Known l.setting.During p → ∃ t, l.setting.values.identity p = some t ∧
      (SwitchArm.Given l.setting.net t ∨ l.setting.fits t)) :
    Wiring.Covered l.setting.image l.setting.net (pathsOf l.setting.values.chosen) (Known l.setting.During) := by
  refine Wiring.covered_run tabled ledger walks Launch.listed spraying.woven (fun f on mem => ?_) (fun q known => ?_)
    fun d _ tells way is => ?_
  · rw [slice_val] at mem
    obtain ⟨plan, is, on⟩ := (Option.any_eq_true ..).mp on
    obtain ⟨s, at', routed⟩ := (Option.any_eq_true ..).mp on
    obtain ⟨way, run, route⟩ := (spraying.seated plan is).first f mem s at' routed
    exact ⟨way, ⟨plan, s, 0#u32, is, at', routed, run⟩, route⟩
  · obtain ⟨u, is, _⟩ := stored q known
    refine ⟨u, is, ((identified_iff.mp is).2).imp (fun held => ?_) fun new => ?_⟩
    · obtain ⟨d, inside, id, facts⟩ := start.identity held
      exact ⟨d, image_packet inside, id, facts, p.keeps moded start inside⟩
    · replace new : l.fits u := new
      rw [fits] at new; exact new
  · obtain ⟨u, known, _, data, on, each⟩ := Launch.offered is
    have packet := Launch.listed.packet known
    have flow : u.flow = d.flow := UScalar.eq_of_val_eq (by rw [← tells.flow, packet])
    exact ⟨tells.data.mp (by rw [packet]; exact data), flow ▸ on, fun f own => each f (own.trans flow.symm)⟩

/-- **What the run proves about the paths of its sprayed packets.** -/
theorem Launch.decoding [Ord M] {mode : scalar.ObservationMode} (moded : l.SPRAY = l.im.spray.isSome) (spraying : Sprayable l.im) {via : Wiring.Choices} (p : Passed l.im via)
    (start : Starts l.im mode l.x) {t : Tables l.setting.d l.setting.image} (o : Driven l.setting t) : Decoding l.setting t :=
  { o with
    decoded := Launch.decoded spraying p o.tabled o.nodes
    choices := spraying.lively.decodes start p.few p.packets
    mode := fun on => moded.trans on }

/-- `Open.declared`. -/
theorem Launch.declared : ∀ n ∈ l.setting.net.nodes.val, descriptor n ∈ l.setting.image.nodes :=
  fun _ mem => List.mem_map_of_mem mem

/-- **The link out of each switch port starts at the LP of the port**, for `Receiving.rooted`. -/
theorem Launch.rooted {HPCC : Bool} {claimed : List (Nat × Nat × Nat)} (linking : Linking HPCC l.im claimed) :
    SwitchArrive.Rooted l.setting.image l.im := by
  intro id slot s mem found q inside _
  obtain ⟨n, own, is⟩ := List.mem_map.mp (show _ ∈ l.im.nodes.val.map descriptor from mem)
  obtain ⟨n, kind, place⟩ := n
  simp only [descriptor, NodeDescriptor.mk.injEq] at is
  obtain ⟨label, side, rfl⟩ := is
  obtain rfl : n = id := UScalar.eq_of_val_eq label
  cases kind with
  | Host => cases side
  | Switch => exact linking.homed _ own rfl s found q inside

/-- `Switching.frames`: a control frame meets the validator's channel check. -/
theorem frame_fits (im : Image) (flow : event.FlowId) (h : DaysExecutor.PfcHeader) : Edges.Fits im ⟨64#u64, flow, .pfc h, none⟩ :=
  ⟨fun _ is => by simp at is, trivial⟩

/-- No arm makes a timer token. -/
theorem Launch.unmade (fits : l.fits = Edges.Fits l.im) (t : SwitchArm.Facts) (made : l.fits t) : t.kind ≠ .rocePacingTimer := fun is => by
  have := (show Edges.Fits l.im t from fits ▸ made).2; simp only [is] at this

/-- **The run starts with the token of each queue pair**, one of RoCE or HPCC, for `Loaded`. `plain` says that
    only an image of a run with HPCC has tokens of HPCC, and no image has those of Swift. -/
theorem Launch.loaded {mode : scalar.ObservationMode} (start : Starts l.im mode l.x) (fits : l.fits = Edges.Fits l.im)
    (plain : ∀ d ∈ l.im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token l.HPCC d.kind) :
    Assembly.Loaded l.setting :=
  fun p token => start.tokens (Token := HostArm.Token l.HPCC) (Launch.unmade fits) plain p token

end DispatchProof.Start
