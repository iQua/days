import Proof.Accept.Evaluate
import Proof.Accept.PortRows
import Proof.Accept.Images.Departure

/-! # The checks of marking at departure accept a compiled image

The image is that of [Departure.toml](../../../../tests/accept/Departure.toml): the flows of `configs/roce/trim.toml`, and ports that mark
a packet when it leaves instead of cutting it. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Departure

attribute [local congr] lazy
set_option maxHeartbeats 4000000

/-- No port of this image trims. -/
theorem trims : image.SimulationImage.trim_config compiled = ok none := by
  unfold compiled; compute [core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem all_alike : ∀ s ∈ compiled.switch_states.val, ∀ q ∈ s.queues.val, validate.trim.alike q none = ok true := by
  each []
  all_goals compute

theorem marks : ∃ s ∈ compiled.switch_states.val, ∃ q ∈ s.queues.val, PortRows.Departs q := by
  refine ⟨switches[0], ?_, ?_⟩
  · simp only [compiled, vec_val]; exact List.getElem_mem _
  · simp [switches, PortRows.Departs, vec_val]

/-- **The validator accepts the marks.** -/
theorem departs : validate.departure compiled = ok (.Ok ()) := by
  compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

/-- The driver sets its flag for this image. -/
theorem raises_flag : scalar.port_options compiled = ok true := by
  unfold scalar.port_options; rw [trims]; compute

end DispatchProof.Accept.Departure
