import Proof.Accept.NsccIngress

/-! # Both flows reach the port to host 2 -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e11 false false trimming ← e10
driver_step e12 false false trimming ← e11
driver_step e13 false false trimming ← e12
driver_step e14 false false trimming ← e13
driver_step e15 false false trimming ← e14
driver_step e16 false false trimming ← e15
driver_step e17 false false trimming ← e16
driver_step e18 false false trimming ← e17
driver_step e19 false false trimming ← e18
driver_step e20 false false trimming ← e19

nscc_steps bottleneck from e10 through e11 e12 e13 e14 e15 e16 e17 e18 e19 e20

/-- When host 1's first packet reaches the bottleneck, the plain
    packet has filled its queue. The high queue gets the cut packet. -/
theorem cut : ∃ s, e19.state.switch_states.val[8]? = some s ∧ ∃ q, s.queues.val[0]? = some q ∧
    ∃ t, q.pfc = some (.Trim t) ∧ t.trimmed_packets.val = 1 ∧
      t.high.contents = [e19.event.payload] ∧ e19.event.payload = 13#u64 := by
  simp [e19.state, vec_lit, e19.event]

end DispatchProof.Accept.Nscc
