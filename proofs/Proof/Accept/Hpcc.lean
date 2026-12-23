import Proof.Accept.Together
import Proof.Accept.Images.Hpcc

/-! # The image Hpcc is accepted

`image_accepted` is the theorem. The image is that of [Hpcc.toml](../../../tests/accept/Hpcc.toml). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
answered_premise
table_premises 6#u64
notes_premise
path_premises
asked_premises
transport_premises true
staging_premise
theorem hpcc_checked : OnSpec.HpccChecked compiled where
  receivers := by unfold OnSpec.Receiving; look [RoceProof.receiverConfig, RoceProof.receiverState, LeanGuard.Days.Roce.validReceiverState]
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted true false false compiled last := by accepted

end DispatchProof.Accept.Hpcc
