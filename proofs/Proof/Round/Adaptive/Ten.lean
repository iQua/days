import Proof.Round.Adaptive.Nine

/-! The leaf starts sending packet 6 to spine 4. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
attribute [local simp] Array.to_slice_mut Array.to_slice Array.empty Array.from_slice
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step ten false false spraying ← nine

theorem ten.transmission :
    (ten.children.val.map fun e => (e.kind, e.payload, e.target, e.key.time_ns)) =
      [(.TxComplete, 6#u64, 2#u64, 250#u64), (.RemoteArrival, 6#u64, 4#u64, 350#u64)] := by
  simp only [ten.children]
  rw [vec_lit _ rfl]
  rfl

end DispatchProof.Accept.Adaptive.Whole
