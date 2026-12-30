import Proof.Round.Hpcc.Premises

/-! # What the validator leaves for the image of the run with HPCC

The notes of the validator, and the few returns of `Checks`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The notes of the validator. -/
def written : Notes where
  possible := [((4#u64, 1#u64), 1016#u64), ((3#u64, 4#u64), 1016#u64), ((0#u64, 3#u64), 1016#u64), ((2#u64, 0#u64), 80#u64),
    ((5#u64, 2#u64), 80#u64), ((1#u64, 5#u64), 80#u64)]
  required := [(4#u64, 1#u64), (3#u64, 4#u64), (0#u64, 3#u64), (2#u64, 0#u64), (5#u64, 2#u64), (1#u64, 5#u64)]

notes_are written
table_checks

theorem accepts : Accepted true false false false compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl)

end DispatchProof.Accept.Hpcc.Whole
