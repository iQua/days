import Proof.Round.Adaptive.First

/-! The source injects two segments at rank zero. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step one false false spraying ← start

/-- The initial packet and the next packet from host 0 both start at rank zero. -/
theorem one.choices :
    drawnFor one.state 0#u64 = some 0#u32 ∧ drawnFor one.state 6#u64 = some 0#u32 := by
  simp only [one.state, drawnFor, Option.bind_some, choiceAt, StoreProof.storeMap]
  rw [vec_lit _ rfl]
  exact ⟨rfl, rfl⟩

end DispatchProof.Accept.Adaptive.Whole
