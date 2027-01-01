import Proof.Accept.Sprayed
import Proof.Accept.Images.Adaptive

/-! # The image Adaptive is accepted

`image_accepted` is the theorem. The image is that of [Adaptive.toml](../../../tests/accept/Adaptive.toml): one TCP flow over the
two paths of a rail fabric. The first leaf chooses a different uplink for each of its two segments. Both choices are still in flight at the stop. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 6#u64
path_premises
transport_premises false
/-- Both choices of the leaf lead through physical switch LPs. -/
def railHops (reply : Bool) : List (event.LinkId × event.NodeId) :=
  if reply then
    [(1#u64, 3#u64), (6#u64, 4#u64), (8#u64, 2#u64), (1#u64, 3#u64), (7#u64, 5#u64), (10#u64, 2#u64), (2#u64, 0#u64)]
  else
    [(0#u64, 2#u64), (3#u64, 4#u64), (9#u64, 3#u64), (0#u64, 2#u64), (4#u64, 5#u64), (11#u64, 3#u64), (5#u64, 1#u64)]

spray_premises
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false true false false compiled last := by accepted_spray

end DispatchProof.Accept.Adaptive
