import Proof.Dispatch.OnSpec.SelectiveSound
import Proof.Dispatch.OnSpec.SourceRate
import Proof.Dispatch.OnSpec.SwiftSound

/-! # What the validator checks of the senders and receivers

The theorems about the steps of a run need more of the image than the theorem about the run does: each sender and each
receiver starts in a state of its specification. `Checked` joins these facts, one field for each part of the validator. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

/-- **The checks of the validator hold for the senders and receivers of the image.** [ASSUMPTIONS.md](../ASSUMPTIONS.md) says
    for each field what the shipped code checks, and what only the compiler guarantees. -/
structure Checked (im : image.SimulationImage) : Prop where
  recovery : Recovery im
  vetted : Vetted im
  constants : Constants im
  rates : Rates im
  silent : Silent im

end DispatchProof.OnSpec
