import Proof.Round.Adaptive.Six

/-! The leaf starts sending packet 0 to spine 5. -/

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

driver_step seven false false spraying ← six

theorem seven.transmission :
    (seven.children.val.map fun e => (e.kind, e.payload, e.target, e.key.time_ns)) =
      [(.TxComplete, 0#u64, 2#u64, 200#u64), (.RemoteArrival, 0#u64, 5#u64, 300#u64)] := by
  simp only [seven.children]
  rw [vec_lit _ rfl]
  rfl

end DispatchProof.Accept.Adaptive.Whole
