import Proof.Accept.NsccPlainAck

/-! # The out-of-order packet and its stamped ACK -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- With the first packet missing, the trigger in the ACK of the second
    packet is one past the cumulative ACK. -/
@[scoped simp] theorem ahead : IScalar.hcast .U16 (IScalar.cast .I16 (UScalar.hcast .I32 1#u64)) = 1#u16 := rfl

@[scoped simp] theorem offBit : UScalar.cast_fromBool .U64 false = 0#u64 := rfl
@[scoped simp] theorem onBit : UScalar.cast_fromBool .U64 true = 1#u64 := rfl

driver_step e45 false false trimming ← e44
driver_step e46 false false trimming ← e45
driver_step e47 false false trimming ← e46
driver_step e48 false false trimming ← e47
driver_step e49 false false trimming ← e48
driver_step e50 false false trimming ← e49
driver_step e51 false false trimming ← e50
driver_step e52 false false trimming ← e51
driver_step e53 false false trimming ← e52

nscc_steps outOfOrder from e44 through e45 e46 e47 e48 e49 e50 e51 e52 e53

/-- The receiver still lacks ordinal zero. Its first stamped ACK
    reports ordinal one in the bitmap. -/
theorem first_ack : ∃ p, StoreProof.storeView e46.state.packets e46.event.payload.val = some p ∧
    p.descriptor.flow = source.generator.flow ∧
    ∃ h, p.descriptor.kind = .RoceNsccAck h ∧ h.expected_ord.val = 0 ∧ h.sack_bitmap.val = 2 ∧
      h.departed = ok true := by
  simp [e46.state, e46.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  have flag : (1#u64 <<< 41#i32 : Result U64) = ok 2199023255552#u64 := rfl
  exact ⟨rfl, by compute [flag]⟩

end DispatchProof.Accept.Nscc
