import Proof.Accept.FalconOvertake

/-! # The receiver reports the gap with a bitmap -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e56 true false trimming ← e55
driver_step e57 true false trimming ← e56
driver_step e58 true false trimming ← e57

falcon_steps reporting from e55 through e56 e57 e58

/-- PSN 2 passed the gap. The extended ACK for base 1 carries bit 1,
    in the side table at the receiver under the reply's payload ID. -/
theorem gap : e56.event.target = 2#u64 ∧ e56.event.key.time_ns.val = 10576 ∧
    (∃ p, StoreProof.storeView e55.state.packets e56.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconData h ∧ h.psn.val = 2) ∧
    (∃ p, StoreProof.storeView e57.state.packets e57.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconExtendedAck h ∧ h.acknowledgment.val = 1) ∧
    ∃ t, e56.state.hosts = .TableSwift t ∧ ∃ s row, t.tables.states.val[2]? = some s ∧
      (HostArm.bitmapsOf s.swift_receivers).entries = [(e57.event.payload, row)] ∧
      image.SackReply.bitmap row = ok (Array.make 2#usize [2#u64, 0#u64]) := by
  refine ⟨rfl, rfl, ?_, ?_, _, rfl, ?_⟩
  · simp [e55.state, e56.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  · simp [e57.state, e57.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  · simp [e57.event, vec_lit, HostArm.bitmapsOf]
    engine_ev [image.SackReply.bitmap]

end DispatchProof.Accept.Falcon
