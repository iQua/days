import Proof.Dispatch.OnSpec.SprayFeedbackWitness
import Proof.Dispatch.OnSpec.SprayModes
import Proof.Dispatch.OnSpec.SprayWitness

/-! # Compiled images meet the premises of `spraying_on_spec`

The images of [Spray.toml](../../../../tests/accept/Spray.toml), in the mode `permute`, and of
[SprayFeedback.toml](../../../../tests/accept/SprayFeedback.toml) have all premises of the theorem about an image. The last theorem
evaluates `nextChoice` for packets of the flow in each of the four modes. -/

open Aeneas Aeneas.Std Result RustTime DispatchProof SpraySpec
open DispatchProof.Start SwitchArm Completion Model Assembly

namespace DispatchProof.OnSpec.SprayModesWitness

/-- **The premises of `spraying_on_spec` about the image hold together in the mode `Permute`.** -/
theorem permute_applies : Woven Accept.Spray.compiled Accept.Spray.plan ∧ Accept.Spray.compiled.spray = some Accept.Spray.plan ∧
    Accept.Spray.plan.packet_choices.val.length ≤ 2 ^ 30 ∧ (Accept.Spray.plan.config.mode = .Feedback →
      spray.config_valid Accept.Spray.plan.config = ok true ∧ Unblocked Accept.Spray.plan) :=
  ⟨Accept.Spray.woven, Accept.Spray.planned, by decide +kernel, nofun⟩

/-- **And in the mode `Feedback`.** -/
theorem feedback_applies : Woven Accept.SprayFeedback.compiled Accept.SprayFeedback.plan ∧
    Accept.SprayFeedback.compiled.spray = some Accept.SprayFeedback.plan ∧
    Accept.SprayFeedback.plan.packet_choices.val.length ≤ 2 ^ 30 ∧ (Accept.SprayFeedback.plan.config.mode = .Feedback →
      spray.config_valid Accept.SprayFeedback.plan.config = ok true ∧ Unblocked Accept.SprayFeedback.plan) := by
  obtain ⟨woven, has, _, valid, unblocked, few⟩ := Accept.SprayFeedback.feedback_applies
  exact ⟨woven, has, few, fun _ => ⟨valid, unblocked⟩⟩

/-- The plan of the image in the mode `Feedback`, with another mode. -/
def inMode (mode : spray.SprayMode) : spray.SprayImage :=
  { Accept.SprayFeedback.plan with config := { Accept.SprayFeedback.plan.config with mode } }

/-- The value that the specification draws for the packet with the ordinal `j` of the flow. -/
def choice (mode : spray.SprayMode) (j : U64) : Option Nat :=
  (nextChoice Accept.SprayFeedback.compiled (inMode mode) 0 { Accept.SprayFeedback.entry with send_ordinal := j }).map (·.1)

/-- **Each mode draws its own values** for the same flow: three path numbers at random, three by the permutation, and three entropy values of
    `Ecmp`. The first value of `Feedback` is the one of `Ecmp`, because no value is blocked yet. -/
theorem modes_differ :
    [0#u64, 1#u64, 4#u64].map (choice .Random) = [some 0, some 0, some 1] ∧
    [0#u64, 1#u64, 4#u64].map (choice .Permute) = [some 0, some 1, some 1] ∧
    [0#u64, 1#u64, 4#u64].map (choice .Ecmp) = [some 0, some 3, some 0] ∧
    choice .Feedback 0#u64 = some 0 := by
  decide +kernel

end DispatchProof.OnSpec.SprayModesWitness
