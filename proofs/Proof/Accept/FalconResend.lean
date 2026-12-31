import Proof.Accept.FalconReverse

/-! # The extended ACK triggers a retransmission -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e68 true false trimming ← e67
driver_step e69 true false trimming ← e68
driver_step e70 true false trimming ← e69

falcon_steps repairing from e67 through e68 e69 e70

def hostRow (x : State) (n : Nat) (rows : List (event.PayloadId × image.SackReply)) : Prop :=
  ∃ t, x.hosts = .TableSwift t ∧ ∃ s, t.tables.states.val[n]? = some s ∧
    (HostArm.bitmapsOf s.swift_receivers).entries = rows

def portRow (x : State) (n : Nat) (rows : List (event.PayloadId × image.SackReply)) : Prop :=
  ∃ s q, x.switch_states.val[n]? = some s ∧ s.queues.val[0]? = some q ∧
    (SwitchArm.optionsOf q.pfc).entries = rows

/-- One row travels from the receiving host through the three switches
    to the sender. It leaves the sender's table at the reply call. -/
theorem relay : ∃ row, let rows := [(e57.event.payload, row)]
    hostRow e56.state 2 rows ∧ hostRow e57.state 2 [] ∧ portRow e57.state 5 rows ∧
    portRow e60.state 7 rows ∧ portRow e63.state 2 rows ∧ hostRow e67.state 1 rows ∧
    hostRow e68.state 1 [] := by
  simp [hostRow, portRow, e56.state, e57.state, e60.state, e63.state, e67.state, e68.state, e57.event,
    vec_lit, HostArm.bitmapsOf, SwitchArm.optionsOf]

/-- The sender receives the extended ACK and immediately sends PSN 1 again. -/
theorem repair : e68.event.payload = e57.event.payload ∧ e68.event.target = 1#u64 ∧
    e68.event.key.time_ns.val = 11512 ∧ e69.event.key.time_ns = e68.event.key.time_ns ∧
    (∃ p, StoreProof.storeView e67.state.packets e68.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconExtendedAck h ∧ h.acknowledgment.val = 1) ∧
    ∃ p, StoreProof.storeView e69.state.packets e70.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconData h ∧
        h.psn.val = 1 ∧ h.t1_ns = e68.event.key.time_ns := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [e67.state, e68.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  · simp [e69.state, e70.event, e68.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]

end DispatchProof.Accept.Falcon
