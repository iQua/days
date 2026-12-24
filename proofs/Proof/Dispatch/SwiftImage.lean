import Proof.Dispatch.Senders
import Proof.Dispatch.Edges

/-! # The two ends of a Swift flow in the image

A packet of Swift leaves the source or the target of its flow. The first has a Swift sender and the second a Swift receiver. So no packet of Swift leaves a host
without Swift. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std RustTime EventProof DispatchProof.SwitchArm

/-- **Each Swift sender has a Swift receiver at the target of its flow** (`validate.rs`, "a Swift flow needs one receiver at its target host"). -/
def Targeted (im : image.SimulationImage) : Prop :=
  ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, ∀ q f, g.kind = .Swift q → flowOf im g.flow = some f →
    ∃ d ∈ im.nodes.val, d.id = f.target ∧ d.kind = .Host ∧ ∃ s, im.host_states.val[d.state_slot.val]? = some s ∧ ∃ r ∈ (receiversOf s).swift, r.flow = g.flow

/-- **A flow of Swift has a Swift sender at its source and a Swift receiver at its target.** -/
def SwiftEnds (im : image.SimulationImage) : Prop :=
  ∀ flow, Edges.Swifted im flow → ∃ f ∈ im.flows.val, f.id = flow ∧
    (∃ d ∈ im.nodes.val, d.id = f.source ∧ d.kind = .Host ∧ ∃ s, im.host_states.val[d.state_slot.val]? = some s ∧ ∃ g ∈ s.generators.val, ∃ q, g.kind = .Swift q) ∧
    ∃ d ∈ im.nodes.val, d.id = f.target ∧ d.kind = .Host ∧ ∃ s, im.host_states.val[d.state_slot.val]? = some s ∧ (receiversOf s).swift ≠ []

/-- `SwiftEnds`, if each packet of Swift in the image has a Swift sender. -/
theorem swift_ends {im : image.SimulationImage} (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Start.Sends im)
    (found : ∀ {f}, f ∈ im.flows.val → flowOf im f.id = some f) (targeted : Targeted im)
    (sent : ∀ q ∈ im.initial_packets.val, dated q.kind = true → ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧ ∃ p, g.kind = .Swift p) :
    SwiftEnds im := by
  intro flow swift
  obtain ⟨s, inS, g, inG, own, q, kind⟩ : ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧ ∃ p, g.kind = .Swift p := by
    rcases swift with one | ⟨q, mem, flow, dates⟩
    · exact one
    · exact flow ▸ sent q mem dates
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp inS
  obtain ⟨m, at'⟩ := List.mem_iff_getElem?.mp inG
  obtain ⟨d, declared, host, rfl, f, source, label, place, _⟩ := Senders.placed hosts sends here at'
  have mem := List.mem_of_getElem? place
  obtain ⟨d', declared', target, host', s', here', r, inR, _⟩ := targeted s inS g inG q f kind (label ▸ found mem)
  exact ⟨f, mem, label.trans own, ⟨d, declared, source.symm, host, s, here, g, inG, q, kind⟩, d', declared', target, host', s', here', List.ne_nil_of_mem inR⟩

end DispatchProof.HostArm
