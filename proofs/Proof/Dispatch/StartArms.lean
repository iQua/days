import Proof.Dispatch.Flat
import Proof.Dispatch.Open
import Proof.Dispatch.Restart
import Proof.Dispatch.Setup
import Proof.Dispatch.Walks

/-! # What the arms ask of the image

`Open` ([Open.lean](Open.lean)) lists what the arms of a run still need. This file proves
the part of it that is a fact about the image: the channels cover each packet
(`Launch.covered`), no data packet of a TCP flow is empty (`Passed.nonempty`), each TCP
sender runs the congestion control of its flow (`Bound.controlled`), and the run starts with
the timer token of each queue pair (`Launch.tokens`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf pathsOf Known)

variable {HeapT M A Y : Type} {im : Image} {l : Launch HeapT M A Y}

/-- **What the validator checks of the packets and the sender of a TCP flow**
    (`validate_generators`): its data are TCP segments, and both ends agree on DCTCP. -/
structure Bound (im : Image) : Prop where
  segments : ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val,
    g.flow = q.flow → (∃ t, g.kind = .Tcp t) → ∃ d, q.kind = .TcpData d
  echoes : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t → ∀ f,
    scalar.image_flow im g.flow = ok (.Ok f) → validate.tcp.dctcp t f.dctcp = ok true

/-- **Each TCP sender runs the congestion control of its flow.** -/
theorem Bound.controlled (bound : Bound im) : HostArm.Controlled im := fun s inS g inG t f kind flow =>
  TcpProof.mode_of_admission t f.dctcp (bound.echoes s inS g inG t kind f flow)

/-- **No two senders of an accepted image have one flow.** This is `one` in `Accepted`. -/
theorem Passed.single {via : Wiring.Choices} (p : Passed im via) : HostArm.OneSender im :=
  fun hi hj hp hq same => Senders.lone p.ids p.exact.1 p.sends hi hj hp hq same

/-- **Each sender of an accepted image is at the source of its flow.** This is `placed` in `Driven.mapped`. -/
theorem Passed.placed {via : Wiring.Choices} (p : Passed im via) : ∀ n ∈ im.nodes.val, n.kind = .Host →
    ∀ h, im.host_states.val[n.state_slot.val]? = some h →
      ∀ g ∈ h.generators.val, ∃ f ∈ im.flows.val, f.id = g.flow ∧ f.source = n.id := by
  intro n declared kind h here g mem
  obtain ⟨m, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨f, source, label, place, _⟩ := Senders.placed_at p.sends declared kind here at'
  exact ⟨f, List.mem_of_getElem? place, label, source⟩

/-- **No data packet of a TCP flow is empty.** -/
theorem Passed.nonempty {via : Wiring.Choices} (p : Passed im via) (one : HostArm.OneSender im) (bound : Bound im) :
    Edges.Nonempty im (Edges.Fits im) := by
  rintro t (⟨⟨q, mem, rfl⟩, _⟩ | fits) kind s inS g inG flow ⟨u, tcp⟩
  · obtain ⟨d, is⟩ := bound.segments q mem kind s inS g inG flow ⟨u, tcp⟩
    exact p.full q mem d is
  · have := fits.2
    simp only [kind] at this
    obtain ⟨s₀, inS₀, g₀, inG₀, own, _, least⟩ := this
    cases HostArm.OneSender.single one s₀ inS₀ g₀ inG₀ s inS g inG (own.trans flow.symm)
    simpa only [HostArm.fixedOf, tcp, HostArm.Transport.least] using least

/-- Without per-packet spraying no packet has a path of its own. -/
theorem Launch.unsprayed (off : l.SPRAY = false) (id : event.PayloadId) : pathsOf l.setting.values.chosen id = none := by
  have none' {x : State} {p : Nat} {v : Option spray.DecodedPath} (is : chosenPath false x p = some v) : v = none := by
    obtain ⟨e, _, is⟩ := Option.bind_eq_some_iff.mp is
    simp only [HostArm.decodes, Bool.false_eq_true, ↓reduceIte, Result.match.ok, Bool.false_and, Option.some.injEq] at is
    exact is.symm
  unfold pathsOf
  cases is : l.setting.values.chosen id.val with
  | none => rfl
  | some v =>
    obtain ⟨x, _, read⟩ := List.exists_of_findSome?_eq_some
      (show (l.x :: l.log.map Visit.shown).findSome? (chosenPath l.SPRAY · id.val) = some v from is)
    rw [off] at read
    exact none' read

/-- **`Open.covered` of a run without spraying**: a declared channel covers each packet
    that the run stores. `walks` and `ledger` are the walks of
    `validate_packets_and_derive_delays` and the use of their notes in `validate_channels`. -/
theorem Launch.covered [Ord M] (off : l.SPRAY = false) (fits : l.fits = Edges.Fits l.im) {t : Tables l.setting.d l.setting.image}
    (tabled : Wiring.Tabled l.setting.d l.setting.image l.setting.net t) {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last l.im)
    (stored : ∀ p, Known l.setting.During p → ∃ t, l.setting.values.identity p = some t ∧
      (SwitchArm.Given l.setting.net t ∨ l.setting.fits t)) :
    Wiring.Covered l.setting.image l.setting.net (pathsOf l.setting.values.chosen) (Known l.setting.During) :=
  Wiring.covered_run tabled ledger walks Launch.listed
    (fun p known => by have := stored p known; rwa [show l.setting.fits = Edges.Fits l.im from fits] at this)
    fun p _ _ own => absurd (Launch.unsprayed off p.id) own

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

/-- **The run starts with the token of each queue pair**, for `Setting.Tokens`. -/
theorem Launch.tokens {mode : scalar.ObservationMode} (start : Starts l.im mode l.x) (fits : l.fits = Edges.Fits l.im)
    (plain : ∀ d ∈ l.im.initial_packets.val, kindOf d.kind = .rocePacingTimer → d.kind = .RocePacingTimer) (p : Nat)
    (token : (l.setting.image.packetIdentity p).kind = .rocePacingTimer) :
    ∃ u, l.setting.values.loaded p = some u ∧ u.2.kind = .RocePacingTimer :=
  start.tokens (Token := (· = .RocePacingTimer)) (Launch.unmade fits) plain p token

/-- **The run starts with the token of each queue pair**, one of RoCE or HPCC, for `Loaded`. `plain` says that
    only an image of a run with HPCC has tokens of HPCC, and no image has those of Swift. -/
theorem Launch.loaded {mode : scalar.ObservationMode} (start : Starts l.im mode l.x) (fits : l.fits = Edges.Fits l.im)
    (plain : ∀ d ∈ l.im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token l.HPCC d.kind) :
    Assembly.Loaded l.setting :=
  fun p token => start.tokens (Token := HostArm.Token l.HPCC) (Launch.unmade fits) plain p token

end DispatchProof.Start
