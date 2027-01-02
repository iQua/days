import Proof.Accept.AdaptiveChecks
import Proof.Accept.Flags
import Proof.Accept.Handlers
import Proof.Dispatch.PortFacts

/-! # Adaptive routing excludes link credits -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime Completion

theorem Planned.uncontrolled {im : image.SimulationImage} (plans : Planned im) :
    Routing.Uncontrolled im := by
  intro on s member q port
  obtain ⟨plan, has, mode⟩ := Routing.adaptive_iff.mp on
  have checked : AdaptiveProof.Initial.Passed im plan :=
    ⟨has, mode, (plans plan has).1, (plans plan has).2⟩
  exact credit_none checked.no_credit s member q port

end DispatchProof.Accept
