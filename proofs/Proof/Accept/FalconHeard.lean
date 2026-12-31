import Proof.Accept.FalconReturn

/-! # The sender receives the first ACK -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e25 true false trimming ← e24
driver_step e26 true false trimming ← e25

falcon_steps hearing from e24 through e25 e26

/-- The first ACK has traversed the reverse path. The ordinary frame was
    injected at host 0 at this same instant. -/
theorem first_ack : e26.event.payload = e14.event.payload ∧ e26.event.target = 1#u64 ∧
    e26.event.key.time_ns.val = 5176 ∧ e25.event.key.time_ns = e26.event.key.time_ns ∧
    ∃ p, StoreProof.storeView e25.state.packets e26.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconAck h ∧ h.acknowledgment.val = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [e25.state, e26.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]

end DispatchProof.Accept.Falcon
