import Proof.Round.Adaptive.Three

/-! The host starts sending packet 6 to leaf 2. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step four false false spraying ← three

theorem four.transmission :
    (four.children.val.map fun e => (e.kind, e.payload, e.target, e.key.time_ns)) =
      [(.TxComplete, 6#u64, 0#u64, 100#u64), (.RemoteArrival, 6#u64, 2#u64, 200#u64)] := by
  simp only [four.children]
  rw [vec_lit _ rfl]
  rfl

end DispatchProof.Accept.Adaptive.Whole
