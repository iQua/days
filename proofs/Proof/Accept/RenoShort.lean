import Proof.Accept.Concrete
import Proof.Accept.Together
import Proof.Accept.Images.RenoShort

/-! # Validating the short Reno image and checking its tables

The run to the stop in [RenoWhole.lean](RenoWhole.lean) uses these
checks, including the delay notes, on the image with stop time 499 ns. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

list_premises
extra_premises
options_premise
answered_premise
table_premises 6#u64
notes_premise
path_premises
transport_premises false
sender_premises
durations_premise

/-- The notes of the validator. -/
def written : Notes where
  possible := [((4#u64, 1#u64), 1#u64), ((3#u64, 4#u64), 1#u64), ((0#u64, 3#u64), 1#u64), ((2#u64, 0#u64), 40#u64),
    ((5#u64, 2#u64), 40#u64), ((1#u64, 5#u64), 40#u64), ((4#u64, 1#u64), 1000#u64), ((3#u64, 4#u64), 1000#u64), ((0#u64, 3#u64), 1000#u64)]
  required := [(4#u64, 1#u64), (3#u64, 4#u64), (0#u64, 3#u64), (2#u64, 0#u64), (5#u64, 2#u64), (1#u64, 5#u64), (4#u64, 1#u64),
    (3#u64, 4#u64), (0#u64, 3#u64)]

notes_are written
table_checks

image_tables_at 499#u64

theorem accepts : Accepted false false false false compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl)

end DispatchProof.Accept.Reno.Whole
