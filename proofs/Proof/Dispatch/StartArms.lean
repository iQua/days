import Proof.Dispatch.Loaded
import Proof.Dispatch.Open
import Proof.Dispatch.PauseSound
import Proof.Dispatch.SackRanges
import Proof.Dispatch.Setup
import Proof.Dispatch.StartSteers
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
open HostArm (Identified kindOf pathsOf)

variable {HeapT M A Y : Type} {im : Image} {l : Launch HeapT M A Y}

/-- **What the validator checks of the senders** (`validate_generators`), beyond `Asked`: both ends of a TCP flow agree on DCTCP, a TCP
    receiver has the sender of its flow and holds ranges of the bytes of the flow (`heard`), and the calls for a RoCE queue pair
    and an HPCC sender (`windows`) returned without a refusal. -/
structure Bounded (im : Image) : Prop where
  echoes : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t → ∀ f,
    scalar.image_flow im g.flow = ok (.Ok f) → validate.tcp.dctcp t f.dctcp = ok true
  heard : ∀ s ∈ im.host_states.val, ∀ r ∈ (HostArm.tcpRows s.tcp_receivers).val, ∃ h ∈ im.host_states.val, ∃ g ∈ h.generators.val,
    g.flow = r.flow ∧ ∃ t, g.kind = .Tcp t ∧
      validate.tcp.receive_ranges r.next_expected_sequence r.out_of_order.deref t.total_bytes = ok (.Ok ())
  /-- A TCP receiver is at the target of its flow (`owns TCP receiver for flow`, in `validate_generators`). -/
  aimed : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s → ∀ r ∈ (HostArm.tcpRows s.tcp_receivers).val,
    ∀ f, HostArm.flowOf im r.flow = some f → f.target = d.id
  pairs : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ r, g.kind = .Roce r → validate.qp.mode r = ok (.Ok ()) ∧
    r.controller.config.validate = ok (.Ok ()) ∧ validate.dcqcn.controller_state r.controller = ok (.Ok ())
  windows : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind = .Hpcc q →
    (∃ path every, validate.hpcc.validate_config q.config path q.pacer.mtu_bytes q.pacer.total_bytes q.rto_ns every q.pacer.pacing_interval_ns
      q.int_wire_bytes = ok none) ∧
    (∃ hops history, validate.hpcc.validate_generator_state g q hops history = ok none)

/-- `Bounded`, and four facts that follow from other calls (`Accept.Accepted.bounds`): the data of a TCP flow is TCP segments, each PFC
    monitor of a switch has its thresholds in order, and the sets of controllers at a host are in order, and a TCP flow has bytes to send. -/
structure Bound (im : Image) : Prop extends Bounded im where
  segments : ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val,
    g.flow = q.flow → (∃ t, g.kind = .Tcp t) → ∃ d, q.kind = .TcpData d
  paused : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p, pfcOf q.pfc = some p → PauseSound p
  ascending : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → ∀ c ∈ l.paused_by_controller.val, SwitchArm.Ascending c
  /-- `tcp::positive_sizes`. -/
  positive : HostArm.Positive im
  /-- The ranges of each receiver with SACK (`sack::receiver`). -/
  ranged : ∀ s ∈ im.host_states.val, HostArm.Ranged im s.tcp_receivers

/-- **Each TCP sender runs the congestion control of its flow.** -/
theorem Bound.controlled (bound : Bound im) : HostArm.Controlled im := fun s inS g inG t f kind flow =>
  TcpProof.mode_of_admission t f.dctcp (bound.echoes s inS g inG t kind f flow)

/-- **Each TCP receiver is at the target of its flow**, in the model's image. -/
theorem Bounded.aims (bound : Bounded im) {image : SimulationImage Rows} (nodes : image.nodes = im.nodes.val.map descriptor) :
    HostArm.Aimed image im := by
  intro m mem kind s here r inside f flow
  obtain ⟨n, own, rfl⟩ := List.mem_map.mp (nodes ▸ mem)
  exact congrArg UScalar.val (bound.aimed n own (HostArm.hosted_by kind.symm) s here r inside f flow)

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

/-- **No data packet of a TCP flow is empty.** A packet that was cut belongs to a RoCE pair. -/
theorem Passed.nonempty {via : Wiring.Choices} (p : Passed im via) (one : HostArm.OneSender im) (bound : Bound im) (cutting : Cutting im via) :
    Edges.Nonempty im (Edges.Fits im) := by
  rintro t (⟨⟨q, mem, rfl⟩, _⟩ | fits) kind s inS g inG flow ⟨u, tcp⟩
  · rw [SwitchArm.Facts.original_flow] at flow
    by_cases cut : kindOf q.kind = .roceTrimmed
    · obtain ⟨h, is⟩ : ∃ h, q.kind = .RoceTrimmed h := by cases k : q.kind <;> rw [k] at cut <;> first | exact ⟨_, rfl⟩ | cases cut
      obtain ⟨_, _, s', inS', g', inG', flow', r, roce, _⟩ := cutting.sized q mem h is
      cases HostArm.OneSender.single one s' inS' g' inG' s inS g inG (flow'.trans flow.symm)
      rw [tcp] at roce; cases roce
    · rw [SwitchArm.Facts.intact (t := SwitchArm.factsOf q) cut] at kind ⊢
      obtain ⟨d, is⟩ := bound.segments q mem kind s inS g inG flow ⟨u, tcp⟩
      exact p.full q mem d is
  · have := fits.2.2
    simp only [kind] at this
    obtain ⟨s₀, inS₀, g₀, inG₀, own, _, least, _⟩ := this
    cases HostArm.OneSender.single one s₀ inS₀ g₀ inG₀ s inS g inG (own.trans flow.symm)
    simpa only [HostArm.fixedOf, tcp, HostArm.Transport.least] using least

theorem Bound.segments_positive {fits : SwitchArm.Facts → Prop} (bound : Bound im)
    (full : Edges.Nonempty im fits) : HostArm.NonemptySegments im fits := by
  intro t known data s mem r inside flow
  obtain ⟨h, mh, g, mg, same, tcp, kind, _⟩ := bound.heard s mem r inside
  exact full t known data h mh g mg (same.trans flow) ⟨tcp, kind⟩

/-- **`Open.covered`**: a declared channel covers each packet that the run knows. `walks` and `ledger` are the walks of
    `validate_packets_and_derive_delays` and the use of their notes in `validate_channels`, and `short` is its last loop, about the
    packets that a port cuts. -/
theorem Launch.covered [Ord M] {mode : scalar.ObservationMode} (moded : l.SPRAY = l.im.spray.isSome) (spraying : Sprayable l.im)
    {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x)
    (fits : l.fits = Edges.Fits l.im) {t : Tables l.setting.d l.setting.image}
    (tabled : Wiring.Tabled l.setting.d l.setting.image l.setting.net t) {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last l.im)
    (short : 0 < headerSize l.im → Wiring.Shortened n last l.im (headerSize l.im)) (unique : UniqueNodeIds l.setting.image)
    (cutting : Cutting l.im via) (single : Edges.Single l.im) (loaded : ∀ q, l.setting.image.cut q = some .imported ↔ IsHeader l.x q) :
    Wiring.Covered l.setting.image l.setting.net (pathsOf l.setting.values.chosen)
      (Identified l.setting.net l.setting.fits l.setting.values.identity) := by
  refine Wiring.covered_run tabled unique ledger walks (fun t is => ?_) Launch.listed (fun q mem cut t is _ => ?_) (fun q mem cut i => ?_) spraying.woven
    (fun f on mem => ?_) (fun q known => ?_) fun d _ tells way is => ?_
  · have some' : 0 < headerSize l.im := by
      refine Nat.pos_of_ne_zero fun no => ?_
      change (if headerSize l.im = 0 then none else some _) = some t at is
      rw [no] at is; cases is
    rw [runImage_size is]
    exact short some'
  · obtain ⟨c, kind⟩ : ∃ c, q.kind = .RoceTrimmed c := by cases k : q.kind <;> rw [k] at cut <;> first | exact ⟨_, rfl⟩ | cases cut
    have length := (cutting.attempt single mem kind).1
    rw [runImage_size is]
    simp only [Facts.original, factsOf, kind, kindOf, edgeOf, ite_true, Option.getD_some]
    exact length.le
  · have inside : q ∈ imported l.im := List.mem_filter.mpr ⟨mem, by cases k : q.kind <;> rw [k] at cut <;> first | (simp [isTcpData, k]; done) | cases cut⟩
    have header := (loaded q.id.val).mpr ((start.header).mpr ⟨q, inside, rfl, cut⟩)
    unfold SimulationImage.headerAt
    rw [header]
  · rw [slice_val] at mem
    obtain ⟨plan, is, on⟩ := (Option.any_eq_true ..).mp on
    obtain ⟨s, at', routed⟩ := (Option.any_eq_true ..).mp on
    intro data
    cases data with
    | true =>
      obtain ⟨way, run, route⟩ := (spraying.seated plan is).first f mem s at' routed
      exact ⟨way, ⟨plan, s, 0#u32, is, at', routed, run⟩, route⟩
    | false =>
      obtain ⟨way, run, route⟩ := (spraying.seated plan is).back f mem s at' routed
      exact ⟨way, ⟨plan, s, 0#u32, is, at', routed, run⟩, route⟩
  · obtain ⟨u, is, _⟩ := known
    refine ⟨u, is, (identified_source is).imp (fun held => ?_) fun new => ?_⟩
    · obtain ⟨e, stored, facts⟩ := Option.map_eq_some_iff.mp held
      obtain ⟨inside, id, _⟩ := start.entry stored
      exact ⟨e.descriptor, image_packet inside, id, facts, p.keeps moded start inside⟩
    · replace new : l.fits u := new
      rw [fits] at new; exact new
  · obtain ⟨u, known, _, data, on, each⟩ := Launch.offered is
    have packet := Launch.listed.packet known
    have flow : u.flow = d.flow := UScalar.eq_of_val_eq (by rw [← tells.flow, packet])
    have dir : decide (u.kind = .data) = HostArm.forward d.kind := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← tells.data, packet]
    exact ⟨flow ▸ on, fun f own => dir ▸ each f (own.trans flow.symm)⟩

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
theorem frame_fits (im : Image) (flow : event.FlowId) (h : DaysExecutor.PfcHeader) : Edges.Fits im ⟨64#u64, flow, .pfc h, none, false, false, false⟩ :=
  ⟨fun _ is => by simp at is, nofun, trivial⟩

/-- No arm makes a timer token. -/
theorem Launch.unmade (fits : l.fits = Edges.Fits l.im) (t : SwitchArm.Facts) (made : l.fits t) : t.kind ≠ .rocePacingTimer := fun is => by
  have := (show Edges.Fits l.im t from fits ▸ made).2.2; simp only [is] at this

/-- **The run starts with the token of each queue pair**, one of RoCE or HPCC, and with the packet of each departure event of BBR, for `Loaded`.
    `plain` says that only an image of a run with HPCC has tokens of HPCC, and no image has those of Swift. -/
theorem Launch.loaded {mode : scalar.ObservationMode} (start : Starts l.im mode l.x) (fits : l.fits = Edges.Fits l.im)
    (plain : ∀ d ∈ l.im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token l.HPCC d.kind ∨ d.kind = .TcpPacingTimer)
    (initial : ∀ d ∈ l.im.initial_packets.val, falconPacket d.kind = false) : Tokens l.im → Assembly.Loaded l.setting := by
  intro tokens
  refine ⟨⟨?_, initial⟩, fun p token => start.tokens (Token := fun k => HostArm.Token l.HPCC k ∨ k = .TcpPacingTimer) (Launch.unmade fits) plain p token⟩
  intro s host g mem h kind
  obtain ⟨d, given, _, _, pacing, falcon⟩ := tokens s host g mem h.pacing_timer_payload (by simp [tokenOf, kind])
  have tok := plain d given pacing
  rw [falcon h kind] at tok
  rcases tok with (is | ⟨_, is⟩) | is <;> cases is

/-- **The packets of BBR's departure events are the ones that the image names**, for `PacingOpen.departing`. -/
theorem Launch.departing [Ord M] {mode : scalar.ObservationMode} {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x) :
    HostArm.Departing l.setting.image l.im l.setting.values.loaded l.setting.values.identity where
  armed := runImage_armed
  ticks := runImage_ticks
  owner {q u} loaded kind := by
    have loaded : content l.x q.val = some u := loaded
    obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp loaded
    split at is <;> cases is
    obtain ⟨mem, id, _⟩ := start.entry stored
    obtain rfl : e.descriptor.id = q := UScalar.eq_of_val_eq id
    exact p.ticking.owners _ (image_packet mem) kind
  pinned {n} mem host {s} here e row := by
    obtain ⟨d, inside, id, _, kind⟩ := p.ticking.named s (List.mem_of_getElem? here) e row
    rw [← id]
    exact p.pins_at mem host inside (by rw [kind]; rfl)
  attempts known data host paced := runImage_attempt known data host paced

end DispatchProof.Start
