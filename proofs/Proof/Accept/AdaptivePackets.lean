import Proof.Accept.Records
import Proof.Dispatch.OnSpec.AdaptiveTraffic

/-! # The initial packets of an adaptive image -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.Completion
open HostArm (kindOf needsChoice forward)
open OnSpec.Adaptive (Eligible)

variable {im : Image} {plan : spray.SprayImage}

/-- The only replies exempt from a path choice are cumulative RoCE and
    HPCC. The validated initial table contains neither. -/
theorem eligible (off : scalar.image_has_hpcc im = ok false) (replied : Replied im)
    (fabric : Woven im plan) (mode : plan.config.mode = .Adaptive) :
    ∀ q ∈ im.initial_packets.val, Eligible q := by
  intro q mq feedback
  have no (is : (∃ h, q.kind = .RoceAck h) ∨ ∃ h, q.kind = .RoceNack h) : False := by
    obtain ⟨s, ms, r, mr, flow⟩ := replied.receiver mq is
    have other := (fabric.neighbour (flow := q.flow) ⟨s, ms, .inl ⟨r, mr, flow⟩⟩).1
    cases mode.symm.trans other
  have hpcc := ((hpcc_none off).2 q mq).2
  cases k : q.kind <;> rw [k] at feedback <;> try first | rfl | (cases feedback; done)
  · exact (no (.inl ⟨_, k⟩)).elim
  · exact (no (.inr ⟨_, k⟩)).elim
  · exact (hpcc.1 _ k).elim
  · exact (hpcc.2 _ k).elim

end DispatchProof.Accept
