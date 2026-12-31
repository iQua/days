import Proof.Accept.Together
import Proof.Dispatch.SwiftImageWitness

/-! # The Swift image of the main lane is accepted

[SwiftImageWitness.lean](../Dispatch/SwiftImageWitness.lean) proves the premises of `whole_run` about the image. Here the other calls of
`Accepted` return. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift

export DispatchProof.Small.Swift (compiled nodes hosts switches flows packets links channels events)

attribute [local congr] lazy
set_option maxHeartbeats 4000000

extra_premises
options_premise
answered_premise
notes_premise
sender_premises
durations_premise

/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false true false compiled last := by
  obtain ⟨last, packetChecks⟩ := noted
  exact ⟨last, accepted_of rfl (claimed := []) ⟨rfl, Small.Swift.approved⟩ Small.Swift.watching listened received carded vetted constants shaped depending rested awake timed numbered durations routed packetChecks answered links_ok trimmed queued sacked labelled alone tokened hears ticked paused unstarted attempted recorded kept own_origins crossed plain replied (by handlers_chosen) questioned typed streamed swifts metered calm
    (by look [AckPackets, HostArm.nsccAck])
    (by plain_controllers) (by no_falcon)⟩

end DispatchProof.Accept.Swift
