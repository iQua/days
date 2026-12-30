import Proof.Accept.NsccReturn

/-! # The NACK retires the old timer and prompts a repair -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The negative acknowledgment removes one MTU from the flight estimate. -/
@[scoped simp] theorem nacked : 8000#i64 - UScalar.hcast .I64 4000#u64 = ok 4000#i64 := rfl

@[scoped simp] theorem offByte : UScalar.cast_fromBool .U8 false = 0#u8 := rfl
@[scoped simp] theorem onByte : UScalar.cast_fromBool .U8 true = 1#u8 := rfl

attribute [scoped simp] pure_tc_eq

driver_step e66 false false trimming retiring ← e65
driver_step e67 false false trimming ← e66
driver_step e68 false false trimming ← e67
driver_step e69 false false trimming ← e68
driver_step e70 false false trimming ← e69
driver_step e71 false false trimming ← e70
driver_step e72 false false trimming ← e71
driver_step e73 false false trimming ← e72

nscc_steps repairing from e65 through e66 e67 e68 e69 e70 e71 e72 e73

/-- The NACK reaches the NSCC sender. In the same nanosecond the
    sender puts packet zero back on the wire, with the retransmit bit. -/
theorem resent : e66.event.payload = e33.event.payload ∧ e66.event.target = 1#u64 ∧
    e66.event.key.time_ns.val = 4676 ∧ e71.event ∈ e67.children.val ∧
    ∃ p, StoreProof.storeView e67.state.packets e71.event.payload.val = some p ∧
      p.descriptor.flow = source.generator.flow ∧
      ∃ h, p.descriptor.kind = .RoceData h ∧ h.psn.val = 0 ∧
        h.sent_time_ns = e66.event.key.time_ns ∧ h.retransmission = true := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp [e71.event, e67.children, vec_lit]
  · simp [e67.state, e71.event, e66.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
    rfl

end DispatchProof.Accept.Nscc
