import Proof.Accept.NsccForward

/-! # Host 2 answers the trimmed NSCC packet -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

attribute [scoped simp] List.resize

driver_step e32 false false trimming ← e31
driver_step e33 false false trimming ← e32
driver_step e34 false false trimming ← e33
driver_step e35 false false trimming ← e34
driver_step e36 false false trimming ← e35
driver_step e37 false false trimming ← e36

nscc_steps answering from e31 through e32 e33 e34 e35 e36 e37

/-- Host 2 receives the short packet and queues the NACK for PSN zero. -/
theorem nack : e32.event.target = 2#u64 ∧ e32.event.payload = e19.event.payload ∧
    ∃ p, StoreProof.storeView e32.state.packets e33.event.payload.val = some p ∧
      p.descriptor.flow = source.generator.flow ∧
      ∃ h, p.descriptor.kind = .RoceSelectiveNack h ∧ h.acknowledgment.val = 0 ∧ h.retransmission = false := by
  refine ⟨rfl, rfl, ?_⟩
  simp [e32.state, e33.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  rfl

end DispatchProof.Accept.Nscc
