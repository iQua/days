import Proof.Accept.NsccHeard

/-! # Host 2 receives the repair and acknowledges both packets -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The retransmission of ordinal zero completes the two packets in the
    receiver's prefix. The ACK encodes its offset as a signed 16-bit word. -/
@[scoped simp] theorem behind_two : (-.UScalar.hcast .I32 2#u64) = ok (IScalar.ofInt (-2)) := rfl
@[scoped simp] theorem signed_word :
    IScalar.hcast .U16 (IScalar.cast .I16 (IScalar.ofInt (-2) : I32)) = 65534#u16 := rfl

driver_step e79 false false trimming ← e78
driver_step e80 false false trimming ← e79
driver_step e81 false false trimming ← e80
driver_step e82 false false trimming ← e81
driver_step e83 false false trimming ← e82
driver_step e84 false false trimming ← e83
driver_step e85 false false trimming ← e84
driver_step e86 false false trimming ← e85
driver_step e87 false false trimming ← e86
driver_step e88 false false trimming ← e87

nscc_steps receiving from e78 through e79 e80 e81 e82 e83 e84 e85 e86 e87 e88

/-- The receiver gets the retransmission, then acknowledges both
    packets. This ACK carries the retransmission and departure bits. -/
theorem delivered : e86.event.payload = e71.event.payload ∧ e86.event.target = 2#u64 ∧
    e86.event.key.time_ns.val = 7956 ∧
    ∃ p, StoreProof.storeView e87.state.packets e87.event.payload.val = some p ∧
      p.descriptor.flow = source.generator.flow ∧
      ∃ h, p.descriptor.kind = .RoceNsccAck h ∧ h.expected_ord.val = 2 ∧ h.rcvd_units.val = 32 ∧
        h.retransmission = ok true ∧ h.departed = ok true := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [e87.state, e87.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  have departure : (1#u64 <<< 41#i32 : Result U64) = ok 2199023255552#u64 := rfl
  have repair : (1#u64 <<< 43#i32 : Result U64) = ok 8796093022208#u64 := rfl
  exact ⟨rfl, by compute [repair], by compute [departure]⟩

end DispatchProof.Accept.Nscc
