import Proof.Accept.FalconLaunch
import Proof.Accept.DriverSteps

/-! # Sending packet zero -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

attribute [scoped simp] EventProof.key DaysExecutor.EventKey.mk.injEq
attribute [scoped simp] Aeneas.Std.Array.to_slice_mut Aeneas.Std.Array.to_slice Aeneas.Std.Array.empty Aeneas.Std.Array.from_slice

driver_step e01 true false trimming ← start

macro "falcon_steps " group:ident " from " a:ident " through " bs:ident+ : command =>
  `(driver_steps $group true 20001#u64 from $a through $bs*)

falcon_steps sending from start through e01

end DispatchProof.Accept.Falcon
