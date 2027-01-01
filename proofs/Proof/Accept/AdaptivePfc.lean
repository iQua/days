import Proof.Accept.Sprayed
import Proof.Accept.Images.AdaptivePfc
import Proof.Dispatch.OnSpec.PfcEnabled

/-! # Acceptance of an adaptive image with shared PFC

The two uplinks of the first leaf in `tests/accept/AdaptivePfc.toml`
can pause the same host. `AdaptiveCrossings` checks the observed
crossings on this compiled image. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.AdaptivePfc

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

/-- This image exercises the PFC conclusion of both adaptive run
    theorems. The first leaf's first uplink already enables it. -/
theorem image_enabled :
    (∃ plan, compiled.spray = some plan ∧ plan.config.mode = .Adaptive) ∧
    OnSpec.Adaptive.Pause.Enabled compiled := by
  exact ⟨⟨_, rfl, rfl⟩, switches[0], List.mem_of_getElem? (i := 0) rfl,
    switches[0].queues.val[1], List.mem_of_getElem? (i := 1) rfl, _, rfl⟩

end DispatchProof.Accept.AdaptivePfc
