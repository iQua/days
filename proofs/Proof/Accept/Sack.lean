import Proof.Accept.SackTable

/-! # The image Sack is accepted

`image_accepted` is the theorem. The image is that of `configs/tcp_sack.toml`. The SACK calls are in
[SackChecks](SackChecks.lean) and the table and port checks are in [SackTable](SackTable.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Sack

attribute [local congr] lazy
set_option maxHeartbeats 4000000

path_premises
transport_premises false
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false true compiled last := by accepted

end DispatchProof.Accept.Sack
