import Proof.Accept.Concrete
import Proof.Accept.RunOnSpec
import Proof.Accept.Reno

/-! # Checking the Reno image and its initial timers -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The notes of the validator. -/
def written : Notes where
  possible := [((4#u64, 1#u64), 1#u64), ((3#u64, 4#u64), 1#u64), ((0#u64, 3#u64), 1#u64), ((2#u64, 0#u64), 40#u64),
    ((5#u64, 2#u64), 40#u64), ((1#u64, 5#u64), 40#u64), ((4#u64, 1#u64), 1000#u64), ((3#u64, 4#u64), 1000#u64), ((0#u64, 3#u64), 1000#u64)]
  required := [(4#u64, 1#u64), (3#u64, 4#u64), (0#u64, 3#u64), (2#u64, 0#u64), (5#u64, 2#u64), (1#u64, 5#u64), (4#u64, 1#u64),
    (3#u64, 4#u64), (0#u64, 3#u64)]

notes_are written
table_checks
image_tables

/-! ## The initial state and timers -/

evaluation start.state := started compiled using [started]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)

end DispatchProof.Accept.Reno
