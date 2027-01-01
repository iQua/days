import Proof.Dispatch.Begin

/-! # The high-priority byte counter in a saved queue -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std RustTime SwitchArm

/-- Every waiting header or control packet contributes its resident
    length. This is the equality checked by validate::trim::high. -/
def Tallied (im : Image) : Prop :=
  ∀ sw ∈ im.switch_states.val, ∀ q ∈ sw.queues.val, ∀ port, trimOf q.pfc = some port →
    ∃ sizes : event.PayloadId → Nat,
      port.high_bytes.val = (port.high.contents.map sizes).sum ∧
      ∀ id ∈ port.high.contents, ∃ d ∈ im.initial_packets.val,
        d.id = id ∧ sizes id = d.size_bytes.val

end DispatchProof.Start
