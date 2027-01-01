import Proof.Accept.AdaptiveChecks
import Proof.Accept.Flags
import Proof.Accept.Handlers
import Proof.Dispatch.PortFacts

/-! # The current boundary between adaptive routing and link control -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime Completion

theorem Planned.uncontrolled {im : image.SimulationImage} (plans : Planned im) :
    Routing.Uncontrolled im := by
  intro on s member q port
  obtain ⟨plan, has, mode⟩ := Routing.adaptive_iff.mp on
  have checked : AdaptiveProof.Initial.Passed im plan :=
    ⟨has, mode, (plans plan has).1, (plans plan has).2⟩
  refine ⟨?_, credit_none checked.no_credit s member q port⟩
  have state := checked.no_pfc member port
  unfold image.SwitchQueueState.pfc_state image.SwitchLinkControl.pfc_in at state
  rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | entry) <;> simp only [h] at state
  case some.Sack =>
    cases both : entry.pfc <;> simp only [both, core.option.Option.as_deref] at state
    · exact both
    · obtain ⟨_, _, state⟩ := bound state
      cases same state
  all_goals first | rfl | cases same state

end DispatchProof.Accept
