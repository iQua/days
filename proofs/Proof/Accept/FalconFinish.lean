import Proof.Accept.FalconLastAck

/-! # The sender finishes the flow -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e92 true false trimming ← e91

falcon_steps finishing from e91 through e92

/-- The retransmission reached host 2 and the final cumulative ACK
    advanced the sender's base to the end of the flow. -/
theorem confirmed : e80.event.payload = e70.event.payload ∧ e80.event.target = 2#u64 ∧
    e80.event.key.time_ns.val = 15912 ∧ e92.event.target = 1#u64 ∧ e92.event.key.time_ns.val = 16688 ∧
    (∃ p, StoreProof.storeView e91.state.packets e92.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconAck h ∧ h.acknowledgment.val = 3) ∧
    ∃ t, e92.state.hosts = .TableSwift t ∧ ∃ s tx, t.tables.states.val[1]? = some s ∧
      FalconProof.senderAt s.swift_receivers 1#u64 = some tx ∧
      tx.window.base.val = 3 ∧ tx.window.next.val = 3 ∧ tx.window.unacknowledged.val = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, _, rfl, ?_⟩
  · simp [e91.state, e92.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  · simp [vec_lit, FalconProof.senderAt, FalconProof.endsOf, FalconProof.entry]

end DispatchProof.Accept.Falcon
