import Proof.Accept.Swift
import Proof.Accept.SwiftEnds

/-! # The two ends of the Swift flow of a compiled image

Flow 0 of the image goes from host 0, which has its sender, to host 1, which has its receiver. -/

namespace DispatchProof.Accept.Swift

open Aeneas Aeneas.Std Result RustTime EventProof DispatchProof.Start DispatchProof.HostArm DispatchProof.SwitchArm
open DispatchProof.Small

theorem targeted : Targeted compiled := by
  obtain ⟨_, a⟩ := image_accepted
  have first := flow_found a.flowIds (f := flows[0]) (by look [])
  look [Targeted, receiversOf]
  rintro q f - sent
  obtain rfl := Option.some.inj (first.symm.trans sent)
  look []

/-- The image has no packet of Swift but its timers. -/
theorem swiftly : Swiftly compiled := by
  unfold Swiftly
  look [dated]

/-- The image meets the premises of `Accepted.swift_ends`. -/
theorem ends : SwiftEnds compiled := have ⟨_, a⟩ := image_accepted; a.swift_ends targeted swiftly

end DispatchProof.Accept.Swift
