import Proof.Accept.Concrete
import Proof.Accept.Together
import Proof.Accept.Images.Falcon

/-! # The forward and reverse delays of the Falcon fixture -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

untrimmed_premise

/-- Two forward paths share their last two links. Only flow 1 needs a reverse path. -/
def written : Notes where
  possible := [((6#u64, 11#u64), 1100#u64), ((1#u64, 6#u64), 1100#u64),
    ((5#u64, 1#u64), 194#u64), ((10#u64, 5#u64), 194#u64), ((8#u64, 10#u64), 194#u64),
    ((2#u64, 8#u64), 194#u64), ((7#u64, 2#u64), 1100#u64), ((11#u64, 7#u64), 1100#u64),
    ((4#u64, 11#u64), 1100#u64), ((0#u64, 4#u64), 1100#u64)]
  required := [(7#u64, 2#u64), (11#u64, 7#u64), (6#u64, 11#u64), (1#u64, 6#u64),
    (5#u64, 1#u64), (10#u64, 5#u64), (8#u64, 10#u64), (2#u64, 8#u64),
    (7#u64, 2#u64), (11#u64, 7#u64), (4#u64, 11#u64), (0#u64, 4#u64),
    (7#u64, 2#u64), (11#u64, 7#u64), (4#u64, 11#u64), (0#u64, 4#u64)]

attribute [local simp] falconReceiver FalconProof.receiverAt FalconProof.entry FalconProof.endsOf

notes_are written

end DispatchProof.Accept.Falcon
