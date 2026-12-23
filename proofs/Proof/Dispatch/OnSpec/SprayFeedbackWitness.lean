import Proof.Dispatch.OnSpec.SprayFeedbackAccepted
import Proof.Dispatch.OnSpec.SprayFeedbackRun

/-! # A compiled image meets the premises about the mode `Feedback`

The compiler makes the image of [SprayFeedbackImage.lean](SprayFeedbackImage.lean) from the configuration there: one flow over the two paths of a
rail fabric, with four values and a hold time of 5000 ns. The validator accepts it (`image_accepted`), and it has all premises of `feedback_run` about an image. The
last theorem evaluates the specification on it: a congestion note blocks the value of the first packet, and the selection leaves it out
until the hold time is over. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion Assembly Start SwitchArm
open HostArm (kindOf pathsOf sprays)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.FeedbackWitness

open OnSpec SpraySpec SprayProof

attribute [local congr] lazy

/-- **The premises of `feedback_run` about the image hold together.** -/
theorem feedback_applies : Woven compiled plan ∧ compiled.spray = some plan ∧ plan.config.mode = .Feedback ∧
    spray.config_valid plan.config = ok true ∧ Unblocked plan ∧ plan.packet_choices.val.length ≤ 2 ^ 30 := by
  refine ⟨woven, planned, rfl, ?_, ?_, by decide +kernel⟩
  · obtain ⟨b, run, iff⟩ := config_valid_iff plan.config
    rw [run, show b = true from iff.mpr (show _ ∧ _ by decide +kernel)]
  · intro f mem fb is
    look [plan] at mem
    subst mem
    cases is
    rfl

/-- The entry of the flow of the image. -/
def entry : spray.SprayFlowState := plan.flows.val.head (by simp [plan, compiled, Small.vec_val])

/-- The specification's selection for the flow of the image. -/
def select (now : Nat) (st : FeedbackState) : Option (Nat × FeedbackState) :=
  selectFeedback compiled.seed.val entry.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now st

/-- **The note changes the choice.** The specification gives the first two packets the values 0 and 3. After a congestion note of 3 at the time 100,
    the second packet gets the value 2 at the time 200. When the hold time is over, at 5100, it gets 3. -/
theorem note_steers :
    let first := select 0 (stateOf entry)
    let second := fun now st => (select now st).map (·.1)
    let noted := fun v st => onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val 100 v st
    first.map (·.1) = some 0 ∧
      (first.bind fun a => second 200 a.2) = some 3 ∧
      (first.bind fun a => (noted 3 a.2).bind (second 200)) = some 2 ∧
      (first.bind fun a => (noted 3 a.2).bind (second 5100)) = some 3 := by
  decide +kernel

end DispatchProof.Accept.FeedbackWitness
