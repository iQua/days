import Proof.Accept.Accepted
import Proof.Dispatch.SwiftImage

/-! # The two ends of a Swift flow in an accepted image -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime EventProof DispatchProof.Start DispatchProof.HostArm DispatchProof.SwitchArm

/-- **`swift::validate_packet` accepted each packet of Swift**, with the sender of its flow (`validate.rs`, "Swift packet … is inconsistent with its queue
    pair"). A flow without a sender is refused. -/
def Swiftly (im : Start.Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, dated q.kind = true → ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧
    ∃ expected size arrival, validate.swift.validate_packet q g expected size arrival = ok (.Ok ())

/-- The check refuses a sender of another kind. -/
theorem swift_checked {q : image.PacketDescriptor} {g : image.FlowGeneratorState} {expected size : U64} {arrival : Option U64}
    (run : validate.swift.validate_packet q g expected size arrival = ok (.Ok ())) : ∃ p, g.kind = .Swift p := by
  unfold validate.swift.validate_packet at run
  cases kind : g.kind <;> simp only [kind] at run <;> first | exact ⟨_, rfl⟩ | cases Completion.same run

/-- **A flow of Swift in an accepted image has a Swift sender at its source and a Swift receiver at its target.** -/
theorem Accepted.swift_ends {HPCC SPRAY SWIFT : Bool} {im : Start.Image} {last : Notes} (a : Accepted HPCC SPRAY SWIFT im last) (targeted : Targeted im)
    (swiftly : Swiftly im) : SwiftEnds im :=
  HostArm.swift_ends (by simpa [slice_val] using (Slots.state_slots a.slots).1) a.sends (fun mem => flow_found a.flowIds mem) targeted fun q mem dates => by
    obtain ⟨s, inS, g, inG, flow, _, _, _, run⟩ := swiftly q mem dates
    exact ⟨s, inS, g, inG, flow, swift_checked run⟩

end DispatchProof.Accept
