import Proof.Accept.Images.SwiftShort
import Proof.Round.RenoRounds
import Proof.Round.Setup.Workers

/-! # The premises about the image of the run with Swift

The image is that of [SmallSwiftImage.lean](../../Dispatch/SmallSwiftImage.lean) with an earlier stop ([SwiftShort.lean](../../Accept/Images/SwiftShort.lean)): two hosts, each at its
own switch, and one Swift flow. The checks of the validator return for it. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 6#u64
path_premises
transport_premises false
sender_premises
durations_premise

end DispatchProof.Accept.Swift.Whole
