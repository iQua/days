import Proof.Accept.Accepted
import Proof.Dispatch.SwiftImage

/-! # The two ends of a Swift flow in an accepted image -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime EventProof DispatchProof.Start DispatchProof.HostArm DispatchProof.SwitchArm

/-- The check refuses a sender of another kind. -/
theorem swift_checked {q : image.PacketDescriptor} {g : image.FlowGeneratorState} {expected size : U64} {arrival : Option U64}
    (run : validate.swift.validate_packet q g expected size arrival = ok (.Ok ())) : ∃ p, g.kind = .Swift p := by
  unfold validate.swift.validate_packet at run
  cases kind : g.kind <;> simp only [kind] at run <;> first | exact ⟨_, rfl⟩ | cases Completion.same run

/-- **A flow of Swift in an accepted image has a Swift sender at its source and a Swift receiver at its target.** -/
theorem Accepted.swift_ends {HPCC SPRAY SWIFT TRIM : Bool} {im : Start.Image} {last : Notes} (a : Accepted HPCC SPRAY SWIFT TRIM im last) : SwiftEnds im :=
  HostArm.swift_ends a.hosts a.sends (fun mem => flow_found a.flowIds mem) (fun _ mt _ mg _ _ kind found => a.swift_target mt mg kind found) fun q mem dates => by
    obtain ⟨s, inS, g, inG, flow, _, _, _, run⟩ := a.swifts q mem dates
    exact ⟨s, inS, g, inG, flow, swift_checked run⟩

end DispatchProof.Accept
