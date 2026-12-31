import Proof.Accept.Sprayed
import Proof.Accept.PlbChecks
import Proof.Accept.Images.PlbRail

/-! # The image PlbRail is accepted

`image_accepted` is the theorem. The image is that of [PlbRail.toml](../../../tests/accept/PlbRail.toml): one Swift flow with PLB over the two paths
of a rail fabric. The image has no data packet yet. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.PlbRail

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
links_premise
untrimmed_premise
unsacked_premise
plb_row (UScalar.ofNat 4000 (by decide)) (UScalar.ofNat 3999 (by decide))
theorem one_sender : ∀ h ∈ compiled.host_states.val, ∀ g ∈ h.generators.val, g = generator := by
  each []
  all_goals rfl
/-- **The rows of PLB**: the flow has one, for its Swift sender. -/
theorem labelled : Labelled compiled := by
  intro plan is h mh g mg f at' r has
  obtain rfl : sprayPlan = plan := Option.some.inj is
  obtain rfl := one_sender h mh g mg
  have slot : (UScalar.cast .Usize generator.flow : Usize).val = 0 := by
    rw [show generator.flow = 0#u64 from rfl]; simp
  rw [slot] at at'
  obtain rfl : entry = f := Option.some.inj at'
  obtain rfl : row = r := Option.some.inj has
  exact .inl ⟨sender, rfl, labelled_row⟩
answered_premise
table_premises 12#u64
path_premises
transport_premises false
sprayed_rows
theorem plan_accepted : ∀ p, compiled.spray = some p → validate.spray.plan compiled p = ok (.Ok ()) := by
  intro p is
  rw [planned] at is
  cases is
  refine plan_accepted_of (labels := true) ?_ nofun (fun _ => ?_) flag ?_ ((plan_fits_iff _ _).mpr ⟨?_, ?_⟩) ?_ ?_ ?_
  · compute
  · compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
  · unfold plan
    compute
  · look [plan]
  · look [plan]
  · unfold plan
    compute [four_fit]
  · exact UScalar.eq_of_val_eq rfl
  · exact UScalar.eq_of_val_eq rfl
sprayed_notes
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false true true true compiled last := by accepted_spray

end DispatchProof.Accept.PlbRail
