import Proof.Dispatch.Fabric
import Proof.Dispatch.Edges

/-! # Which replies can enter an adaptive switch

Cumulative RoCE and HPCC acknowledgments use the ordinary return
route. The image checks exclude those receivers and their old packets.
The identity of a packet retains its cumulative edge across the run. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor
open Completion SwitchArm HostArm

variable {d : image.PacketDescriptor} {net : image.SimulationImage} {plan : spray.SprayImage}

def Eligible (d : image.PacketDescriptor) : Prop :=
  kindOf d.kind = .feedback → needsChoice d.kind = true

theorem Eligible.service (good : Eligible d) (travels : (factsOf d).travels) :
    needsChoice d.kind = true := by
  change (kindOf d.kind).deliveryLane = some .service at travels
  have lane : kindOf d.kind = .data ∨ kindOf d.kind = .feedback ∨ kindOf d.kind = .roceTrimmed := by
    cases k : kindOf d.kind <;> simp [k, PacketKind.deliveryLane] at travels ⊢
  rcases lane with data | reply | cut
  · exact choice_forward (by simp [forward, data])
  · exact good reply
  · exact choice_forward (by simp [forward, cut])

theorem feedback_choice (kind : kindOf d.kind = .feedback) :
    needsChoice d.kind = true ↔ edgeOf d = none := by
  unfold edgeOf
  cases k : d.kind <;> rw [k] at kind <;> first | (cases kind; done) | simp [needsChoice, forward, kindOf]

/-- A feedback packet either has the identity of a validated initial
    packet or came from an actual receiver. -/
theorem eligible (woven : Woven net plan) (has : net.spray = some plan) (mode : plan.config.mode = .Adaptive)
    (original : ∀ q ∈ net.initial_packets.val, Eligible q)
    (known : Given net ((factsOf d).original net) ∨ Edges.Fits net ((factsOf d).original net)) :
    Eligible d := by
  intro kind
  apply (feedback_choice kind).mpr
  have is : (factsOf d).kind = .feedback := kind
  rw [Facts.intact (by rw [is]; decide)] at known
  rcases known with ⟨⟨q, mem, eq⟩, _⟩ | issued
  · rw [original_eq_of_not_data (by rw [eq, is]; decide)] at eq
    have feedback : kindOf q.kind = .feedback := (congrArg Facts.kind eq).trans is
    exact (congrArg Facts.edge eq).symm.trans ((feedback_choice feedback).mp (original q mem feedback))
  · have reply := issued.2.2
    simp only [is] at reply
    cases k : edgeOf d with
    | none => rfl
    | some n =>
      obtain ⟨s, ms, b, mb, row⟩ := (reply.2.2.1 n k).2 (Routing.adaptive_iff.mpr ⟨plan, has, mode⟩)
      cases mode.symm.trans (woven.neighbour ⟨s, ms, .inl ⟨b, mb, row⟩⟩).1

end DispatchProof.OnSpec.Adaptive
