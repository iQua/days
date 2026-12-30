import Proof.Accept.Together
import Proof.Round.Hpcc.Names

/-! # The premises about the image of the run with HPCC -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 6#u64
notes_premise
path_premises
transport_premises true
sender_premises
durations_premise

theorem paced : Start.Paced compiled := trimmed.choose_spec.paced clocked

theorem hpcc_checked : OnSpec.HpccChecked compiled where
  receivers := by
    look []
    compute

end DispatchProof.Accept.Hpcc.Whole
