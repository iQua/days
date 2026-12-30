import Proof.Round.SprayTcp.One
import Proof.Round.SprayTcp.Route

/-! # The second step of the sprayed run

The port of the host starts to send the first packet. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step two false false spraying ← one

/-- The port finishes payload 0 at 1000 ns. Its first hop reaches switch LP 3 at 1100 ns. -/
theorem two.transmission :
    (two.children.val.map fun e => (e.kind, e.payload, e.target, e.key.time_ns)) =
      [(.TxComplete, 0#u64, 0#u64, 1000#u64), (.RemoteArrival, 0#u64, 3#u64, 1100#u64)] := by
  simp only [two.children]
  rw [vec_lit _ rfl]
  rfl

end DispatchProof.Accept.SprayTcp.Whole
