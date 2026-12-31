import Proof.Accept.FalconTick

/-! # The first Falcon frame departs -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e02 true false trimming ← e01
driver_step e03 true false trimming ← e02

falcon_steps departing from e01 through e02 e03

theorem first_data : e02.event.target = 1#u64 ∧ e02.event.key.time_ns.val = 0 ∧
    ∃ p, StoreProof.storeView e02.state.packets e03.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconData h ∧
        h.psn.val = 0 ∧ h.ack_request = true := by
  refine ⟨rfl, rfl, ?_⟩
  simp [e02.state, e03.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]

end DispatchProof.Accept.Falcon
