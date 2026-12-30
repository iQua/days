import Proof.Round.SprayTcp.Names
import Proof.Accept.Sprayed

/-! # The premises about the image of the sprayed run

What the validator checks for the image `SprayShort`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises

-- Keep the check named `sacked` distinct from the sender test in `Rounds.handed`.
namespace PortChecks
options_premise
end PortChecks
open PortChecks (untrimmed trimmed sacked)

answered_premise
table_premises 12#u64
path_premises

/-- The computed clocks and the trim checks also rule out high packets at a WFQ port. -/
theorem paced : Start.Paced compiled := by
  obtain ⟨_, t⟩ := trimmed
  exact t.paced clocked

transport_premises false
spray_premises
sender_premises
durations_premise

end DispatchProof.Accept.SprayTcp.Whole
