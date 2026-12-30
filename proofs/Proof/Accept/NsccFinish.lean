import Proof.Accept.NsccRepair

/-! # Receipt of the final NSCC ACK -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

@[scoped simp] theorem last_trigger : IScalar.cast .I32 (UScalar.hcast .I16 65534#u16) =
    IScalar.ofInt (-2) := rfl
@[scoped simp] theorem to_zero : (-.IScalar.cast .I64 (IScalar.ofInt (-2) : I32)) = ok 2#i64 := rfl
@[scoped simp] theorem two_delta : IScalar.hcast .U64 2#i64 = 2#u64 := rfl

/-- The final ACK raises the count from 16 to 32 units. -/
@[scoped simp] theorem no_wait : 3904#i64 + UScalar.hcast .I64 0#u64 = ok 3904#i64 := rfl
@[scoped simp] theorem final_debit : 3904#i64 - UScalar.hcast .I64 4096#u64 =
    ok (IScalar.ofInt (-192)) := rfl

driver_step e89 false false trimming ← e88
driver_step e90 false false trimming ← e89
driver_step e91 false false trimming ← e90
driver_step e92 false false trimming ← e91
driver_step e93 false false trimming ← e92
driver_step e94 false false trimming ← e93
driver_step e95 false false trimming ← e94
driver_step e96 false false trimming ← e95
driver_step e97 false false trimming ← e96
driver_step e98 false false trimming retiring ← e97

nscc_steps finishing from e88 through e89 e90 e91 e92 e93 e94 e95 e96 e97 e98

/-- The ACK for the repair reaches the sender. Its recovery frontier
    has caught up to the high ordinal and its peer has counted all 8,000 bytes. -/
theorem confirmed : e98.event.payload = e87.event.payload ∧ e98.event.target = 1#u64 ∧
    e98.event.key.time_ns.val = 9980 ∧
    ∃ t, e98.state.hosts = .Table t ∧ ∃ a b, t.states.val[1]? = some a ∧ t.states.val[2]? = some b ∧
      HostArm.receivedFor b.roce_selective 1#u64 = some 8000#u64 ∧
      ∃ rows control, a.roce_selective = some (.WithNscc (rows, control)) ∧
      ∃ s, rows.senders.val[0]? = some s ∧ s.flow = 1#u64 ∧ s.una_ord.val = 2 ∧ s.high_ord.val = 2 := by
  refine ⟨rfl, rfl, rfl, _, rfl, ?_⟩
  simp [vec_lit, lit_val, HostArm.receivedFor, SelectiveProof.receivedOf, SelectiveProof.tableOf, SelectiveProof.entry]

end DispatchProof.Accept.Nscc
