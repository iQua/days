import Proof.Accept.NsccServe
import Proof.Accept.DriverSteps

/-! # Checking the events of the NSCC example in order -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The second original packet uses bit one of the ring. -/
theorem second_bit : (1#u64 <<< UScalar.cast .U32 (1#u64 &&& 63#u64) : Result U64) = ok 2#u64 := rfl

attribute [scoped simp] first_mtu second_mtu first_bit second_bit EventProof.key DaysExecutor.EventKey.mk.injEq
attribute [scoped simp] Aeneas.Std.Array.to_slice_mut Aeneas.Std.Array.to_slice Aeneas.Std.Array.empty Aeneas.Std.Array.from_slice

macro "nscc_steps " group:ident " from " a:ident " through " bs:ident+ : command =>
  `(driver_steps $group false 10001#u64 from $a through $bs*)

nscc_steps sending from start through one two three four

end DispatchProof.Accept.Nscc
