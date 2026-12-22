import Proof.Dispatch.Senders
import Proof.Dispatch.Wired
import Proof.Tcp.Control

/-! # The congestion control of a TCP sender is the one of its flow

An arm reads this in every state: a run never changes the mode of a sender
(`HostArm.Still.fixed`). -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model Start
open Completion hiding bound same

namespace Start

/-- **The validator compared the congestion control of each TCP sender with its flow.** -/
def Moded (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t →
    ∃ f ∈ im.flows.val, f.id = g.flow ∧ validate.tcp.dctcp t f.dctcp = ok true

end Start

namespace Senders

theorem mode {im : Image} (ids : (im.flows.val.map (·.id.val)).Nodup) (moded : Moded im) :
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t →
      ∀ f, scalar.image_flow im g.flow = ok (.Ok f) → TcpProof.mode t.control = f.dctcp := by
  intro s host g mem t kind f look
  obtain ⟨f', mf', id', run⟩ := moded s host g mem t kind
  have found : HostArm.flowOf im g.flow = some f := by unfold HostArm.flowOf; rw [look]; rfl
  obtain ⟨mf, id⟩ := Wiring.flow_known found
  rw [slice_val] at mf
  have : f' = f := List.inj_on_of_nodup_map ids mf' mf (congrArg UScalar.val (id'.trans id.symm))
  exact this ▸ TcpProof.mode_of_admission _ _ run

end Senders

end DispatchProof
