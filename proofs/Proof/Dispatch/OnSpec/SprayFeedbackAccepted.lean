import Proof.Accept.Sprayed
import Proof.Dispatch.OnSpec.SprayFeedbackImage

/-! # The image in the mode `Feedback` is accepted

`image_accepted` is the theorem, about the image of [SprayFeedbackImage.lean](SprayFeedbackImage.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.FeedbackWitness

attribute [local congr] lazy
-- `compute` unfolds the lists of an image only in the folder of `Accept/`.
attribute [local simp] compiled nodes hosts switches flows packets links channels events
set_option maxHeartbeats 4000000

/-- The checker of the queue of penalties starts with one mark for each value. -/
@[local simp] theorem marks (h) : alloc.vec.from_elem_global core.clone.CloneBool false (UScalar.ofNat 4 h) = ok (vec [false, false, false, false]) := by
  obtain ⟨v, run, all, _⟩ := Protocols.success (alloc.vec.from_elem_global_spec core.clone.CloneBool false (UScalar.ofNat 4 h) rfl)
  rw [run]
  exact congrArg ok (alloc.vec.Vec.ext _ _ (all.trans (by simp [vec_val, List.replicate])))

list_premises
extra_premises
answered_premise
table_premises 12#u64
path_premises
selective_premises
transport_premises false
spray_premises [(0#u64, 3#u64), (3#u64, 9#u64), (9#u64, 5#u64), (0#u64, 4#u64), (4#u64, 11#u64), (11#u64, 5#u64), (5#u64, 1#u64)]
staging_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false true false compiled last := by accepted_spray

end DispatchProof.Accept.FeedbackWitness
