import Proof.Accept.NsccResend

/-! # The plain ACK retires its timer and host 1 receives the stamped ACK -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The plain ACK encodes trigger zero relative to ordinal one. -/
@[scoped simp] theorem back_one : (-.IScalar.cast .I64 (IScalar.ofInt (-1) : I32)) = ok 1#i64 := rfl
@[scoped simp] theorem one_delta : IScalar.hcast .U64 1#i64 = 1#u64 := rfl

/-- 4,000 bytes round up to sixteen 256-byte units in the first ACK. -/
@[scoped simp] theorem debit : 8000#i64 - UScalar.hcast .I64 4096#u64 = ok 3904#i64 := rfl
@[scoped simp] theorem decode : IScalar.cast .I32 (UScalar.hcast .I16 1#u16) = 1#i32 := rfl
@[scoped simp] theorem one_forward : IScalar.hcast .U64 1#i32 = 1#u64 := rfl

@[scoped simp] theorem no_pending : 8000#i64 + UScalar.hcast .I64 0#u64 = ok 8000#i64 := rfl

driver_step e74 false false trimming ← e73
driver_step e75 false false trimming retiring ← e74
driver_step e76 false false trimming ← e75
driver_step e77 false false trimming ← e76
driver_step e78 false false trimming ← e77

nscc_steps hearing from e73 through e74 e75 e76 e77 e78

/-- The earlier NACK and this first stamped ACK have both reached host 1.
    Its NSCC row accounts for the reported bytes. -/
theorem heard : e78.event.payload = e46.event.payload ∧ e78.event.target = 1#u64 ∧
    e78.event.key.time_ns.val = 5630 ∧
    ∃ t, e78.state.hosts = .Table t ∧ ∃ h, t.states.val[1]? = some h ∧
      ∃ n, HostArm.controlFor h.roce_selective 1#u64 = some n ∧
        n.state.prev_rcvd_units.val = 16 ∧ n.state.inflight.val = 3904 := by
  refine ⟨rfl, rfl, rfl, _, rfl, ?_⟩
  simp [vec_lit, HostArm.controlFor, SelectiveProof.controlOf, SelectiveProof.tableOf, SelectiveProof.entry]

end DispatchProof.Accept.Nscc
