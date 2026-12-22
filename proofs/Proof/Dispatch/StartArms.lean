import Proof.Dispatch.Open
import Proof.Dispatch.Setup
import Proof.Dispatch.Walks

/-! # What the arms ask of the image

`Open` ([Open.lean](Open.lean)) lists what the arms of a run still need. This file proves
the part of it that is a fact about the image: the channels cover each packet
(`Launch.covered`), no data packet of a TCP flow is empty (`Passed.nonempty`), and each TCP
sender runs the congestion control of its flow (`Bound.controlled`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf pathsOf Known)

variable {HeapT M A Y : Type} [Ord M] {im : Image} {l : Launch HeapT M A Y}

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
theorem Launch.covered (off : l.SPRAY = false) (fits : l.fits = Edges.Fits l.im) {t : Tables l.setting.d l.setting.image}
    (tabled : Wiring.Tabled l.setting.d l.setting.image l.setting.net t) {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last l.im)
    (stored : ∀ p, Known l.setting.During p → ∃ t, l.setting.values.identity p = some t ∧
      (SwitchArm.Given l.setting.net t ∨ l.setting.fits t)) :
    Wiring.Covered l.setting.image l.setting.net (pathsOf l.setting.values.chosen) (Known l.setting.During) :=
  Wiring.covered_run tabled ledger walks Launch.listed
    (fun p known => by have := stored p known; rwa [show l.setting.fits = Edges.Fits l.im from fits] at this)
    fun p _ _ own => absurd (Launch.unsprayed off p.id) own

end DispatchProof.Start
