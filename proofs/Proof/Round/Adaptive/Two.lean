import Proof.Round.Adaptive.One

/-! The host starts sending packet 0 to leaf 2. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step two false false spraying ← one

theorem two.transmission :
    (two.children.val.map fun e => (e.kind, e.payload, e.target, e.key.time_ns)) =
      [(.TxComplete, 0#u64, 0#u64, 50#u64), (.RemoteArrival, 0#u64, 2#u64, 150#u64)] := by
  simp only [two.children]
  rw [vec_lit _ rfl]
  rfl

end DispatchProof.Accept.Adaptive.Whole
