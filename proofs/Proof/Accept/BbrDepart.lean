import Proof.Accept.BbrValues

/-! # The first packets of both flows leave -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e001 false false trimming ← start
driver_step e002 false false trimming ← e001
driver_step e003 false false trimming ← e002
driver_step e004 false false trimming ← e003
driver_step e005 false false trimming ← e004
driver_step e006 false false trimming ← e005
driver_step e007 false false trimming ← e006
driver_step e008 false false trimming ← e007
driver_step e009 false false trimming ← e008
driver_step e010 false false trimming ← e009

driver_steps departing false 200001#u64 from start through e001 e002 e003 e004 e005 e006 e007 e008 e009 e010

end DispatchProof.Accept.Bbr
