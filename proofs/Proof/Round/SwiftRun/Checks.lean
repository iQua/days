import Proof.Round.SwiftRun.Premises

/-! # The validator accepts the image of the run with Swift

The notes of the validator, and the few returns of `Checks`. The network is the one of `Reno.toml`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The notes of the validator. -/
def written : Notes where
  possible := [((4#u64, 1#u64), 1000#u64), ((3#u64, 4#u64), 1000#u64), ((0#u64, 3#u64), 1000#u64), ((2#u64, 0#u64), 64#u64), ((5#u64, 2#u64), 64#u64), ((1#u64, 5#u64), 64#u64)]
  required := [(4#u64, 1#u64), (3#u64, 4#u64), (0#u64, 3#u64), (2#u64, 0#u64), (5#u64, 2#u64), (1#u64, 5#u64)]

notes_are written
table_checks

theorem accepts : Accepted false false true false compiled written := accepted_with noted_at (imagePath_off rfl) (.off rfl)

end DispatchProof.Accept.Swift.Whole
