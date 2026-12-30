import Proof.Accept.NsccNack

/-! # The other sender's ACK beside the trim NACK -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

attribute [scoped simp] LocalCase.lower LocalCase.raise LocalCase.masked LocalCase.joined LocalCase.word

/-- An immediate ACK for packet zero has its trigger one before the cumulative ACK. -/
@[scoped simp] theorem behind : (-.UScalar.hcast .I32 1#u64) = ok (IScalar.ofInt (-1)) := rfl

driver_step e38 false false trimming ← e37
driver_step e39 false false trimming ← e38
driver_step e40 false false trimming ← e39
driver_step e41 false false trimming ← e40
driver_step e42 false false trimming ← e41
driver_step e43 false false trimming ← e42
driver_step e44 false false trimming ← e43

nscc_steps plainReply from e37 through e38 e39 e40 e41 e42 e43 e44

end DispatchProof.Accept.Nscc
