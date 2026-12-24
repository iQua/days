import Proof.Accept.Swift
import Proof.Accept.SwiftEnds

/-! # The two ends of the Swift flow of a compiled image

Flow 0 of the image goes from host 0, which has its sender, to host 1, which has its receiver. -/

namespace DispatchProof.Accept.Swift

open Aeneas Aeneas.Std Result RustTime EventProof DispatchProof.Start DispatchProof.HostArm DispatchProof.SwitchArm
open DispatchProof.Small

/-- The flow of the image has both ends, by `Accepted.swift_ends`. -/
theorem ends : SwiftEnds compiled := have ⟨_, a⟩ := image_accepted; a.swift_ends

end DispatchProof.Accept.Swift
