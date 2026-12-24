import Proof.Accept.Together
import Proof.Dispatch.DcqcnImageWitness

/-! # The plain DCQCN image of the main lane is accepted

[DcqcnImageWitness.lean](../Dispatch/DcqcnImageWitness.lean) proves the premises of `whole_run` about the image. Here the other calls of
`Accepted` return. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Dcqcn

export DispatchProof.Small.Dcqcn (compiled nodes hosts switches flows packets links channels events)

attribute [local congr] lazy
set_option maxHeartbeats 4000000

extra_premises
answered_premise
notes_premise
sender_premises Small.Dcqcn.asked
durations_premise

/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false compiled last := by
  obtain ⟨last, packets⟩ := noted
  exact ⟨last, accepted_of rfl (claimed := []) Small.Dcqcn.approved Small.Dcqcn.watching listened received parking vetted constants rates shaped depending rested awake timed numbered durations routed packets answered alone tokened hears ticked paused unstarted attempted recorded plain replied (by handlers_chosen) questioned typed streamed swifts metered calm⟩

end DispatchProof.Accept.Dcqcn
