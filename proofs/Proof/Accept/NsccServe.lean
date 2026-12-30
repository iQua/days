import Proof.Accept.NsccTick

/-! # Both host ports start transmitting -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- After the first transmission, the next window test includes that packet. -/
theorem second_mtu : 4000#i64 + UScalar.hcast .I64 4000#u64 = ok 8000#i64 := rfl

theorem first_bit : (1#u64 <<< 0#u32 : Result U64) = ok 1#u64 := rfl

attribute [local simp] first_mtu second_mtu first_bit EventProof.key DaysExecutor.EventKey.mk.injEq

driver_step three false false trimming ← two
driver_step four false false trimming ← three

end DispatchProof.Accept.Nscc
