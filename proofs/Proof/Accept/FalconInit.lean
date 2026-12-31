import Proof.Accept.Concrete
import Proof.Swift.Scale
import Proof.Accept.Images.Falcon

/-! # The initial state of the Falcon image -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

image_tables_at 20000#u64

/-- The flow-scale delay is zero in this fixture. Use the proved construction
    of the scale table to avoid carrying 130 array updates into every call. -/
theorem table_built : swift.build_scale_table_loop 66#u64 (UScalar.ofNat 524288 (by decide)) 0#u64
    (Array.repeat 130#usize 0#u64) 0#usize = ok (Array.repeat 130#usize 0#u64) := by
  obtain ⟨t, made, spec⟩ := SwiftProof.build_scale_table_refines 66#u64 524288#u64 0#u64 (by decide) (by decide)
  rw [show RustSwift.swift.build_scale_table = swift.build_scale_table by with_unfolding_all rfl] at made
  unfold swift.build_scale_table at made
  obtain ⟨rows, run, eq⟩ := Start.bound made
  cases Completion.same eq
  rw [run, ok.injEq]
  apply Aeneas.Std.Array.ext
  rw [Aeneas.Std.Array.repeat_val]
  apply List.ext_getElem
  · simp
  intro i left right
  have lt : i < SwiftSpec.scaleTableLen := by simpa [SwiftSpec.scaleTableLen] using left
  have value := spec i lt
  change (rows.val[i]?.getD 0#u64).val = _ at value
  rw [List.getElem?_eq_getElem left] at value
  rw [List.getElem_replicate]
  apply UScalar.eq_of_val_eq
  simpa [SwiftSpec.scaleTableEntry, SwiftSpec.flowScaleExact] using value

evaluation start.state := started compiled using [started, table_built, Cloned.copiedControl, Cloned.copiedTrim, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

end DispatchProof.Accept.Falcon
