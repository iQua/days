import Proof.Accept.Evaluate
import Proof.Accept.PlbRows
import Proof.Accept.Images.Plb

/-! # The check of PLB accepts a compiled image

The image is that of `configs/roce/plb.toml`: one Swift flow with PLB over a fat tree. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept

set_option hygiene false in
/-- The check of the one row of PLB, for an image with one Swift sender of `total` bytes. `last` is `total - 1`. -/
macro "plb_row" total:term:max last:term:max : command => `(
/-- The plan of the image, the entry of its flow, the row of PLB, the sender and the seed of its random numbers. -/
def sprayPlan : spray.SprayImage := compiled.spray.get (by decide +kernel)
def entry : spray.SprayFlowState := sprayPlan.flows.val.head (by decide +kernel)
def row : plb.PlbFlow := entry.plb.get (by decide +kernel)
def generator : image.FlowGeneratorState := (hosts.flatMap fun h => h.generators.val).head (by decide +kernel)
def swiftOf (g : image.FlowGeneratorState) : Option image.SwiftGenerator := match g.kind with | .Swift s => some s | _ => none
def sender : image.SwiftGenerator := (swiftOf generator).get (by decide +kernel)

theorem forward_key : spray.flow_key compiled.seed generator.rng_state spray.DIR_FORWARD row.src_host row.dst_host = ok entry.flow_key := by
  obtain ⟨k, run, is⟩ := SprayProof.flow_key_refines compiled.seed generator.rng_state spray.DIR_FORWARD row.src_host row.dst_host
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (is.trans (by simp only [spray.DIR_FORWARD]; decide +kernel)))

theorem back_key : plb.feedback_key compiled.seed generator.rng_state row.src_host row.dst_host = ok row.feedback_key := by
  obtain ⟨k, run, is⟩ := SprayProof.flow_key_refines compiled.seed generator.rng_state plb.DIR_FEEDBACK row.dst_host row.src_host
  unfold plb.feedback_key
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (is.trans (by simp only [plb.DIR_FEEDBACK]; decide +kernel)))

/-- **The validator accepts the row.** -/
theorem labelled_row : validate.spray.labelled_row compiled.seed sprayPlan.fabric entry row (PlbRows.swiftBounds sender) generator.rng_state = ok true := by
  unfold validate.spray.labelled_row
  simp only [forward_key, back_key]
  have bytes : core.num.U64.saturating_sub $total 0#u64 = $total := by
    apply UScalar.eq_of_val_eq; rw [HpccProof.u64_saturating_sub_val]; simp
  have left : core.num.U64.saturating_sub $total 1#u64 = $last := by
    apply UScalar.eq_of_val_eq; rw [HpccProof.u64_saturating_sub_val]; simp
  compute [PlbRows.swiftBounds, sprayPlan, bytes, left, entry, row, sender, swiftOf, generator, hosts, compiled, core.result.Result.is_ok])

end DispatchProof.Accept

namespace DispatchProof.Accept.Plb

attribute [local congr] lazy
set_option maxHeartbeats 4000000

plb_row (UScalar.ofNat 32000 (by decide)) (UScalar.ofNat 31999 (by decide))

/-- **The validator accepts the row of `configs/roce/plb.toml`.** -/
theorem row_accepted : validate.spray.labelled_row compiled.seed sprayPlan.fabric entry row (PlbRows.swiftBounds sender) generator.rng_state = ok true := labelled_row

/-- So its parameters are valid, and its counters have room until the end of the flow. -/
theorem row_holds : PlbRows.Row compiled.seed sprayPlan.fabric entry row sender generator.rng_state := PlbRows.labelled labelled_row

theorem counts : PlbRows.remaining sender = 31 := by decide +kernel

end DispatchProof.Accept.Plb
