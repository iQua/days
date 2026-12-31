import Proof.Accept.Concrete
import Proof.Accept.Together
import Proof.Accept.Images.Bbr

/-! # The forward and reverse delays of the image with BBR -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

untrimmed_premise

/-- Two forward paths share their last two links. Only flow 1 needs a reverse path. -/
def written : Notes where
  possible := [((7#u64, 2#u64), 101#u64), ((11#u64, 7#u64), 101#u64), ((6#u64, 11#u64), 101#u64), ((1#u64, 6#u64), 101#u64),
    ((5#u64, 1#u64), 140#u64), ((10#u64, 5#u64), 140#u64), ((8#u64, 10#u64), 140#u64), ((2#u64, 8#u64), 140#u64),
    ((6#u64, 11#u64), 1100#u64), ((1#u64, 6#u64), 1100#u64), ((7#u64, 2#u64), 1100#u64), ((11#u64, 7#u64), 1100#u64),
    ((4#u64, 11#u64), 1100#u64), ((0#u64, 4#u64), 1100#u64)]
  required := [(7#u64, 2#u64), (11#u64, 7#u64), (6#u64, 11#u64), (1#u64, 6#u64),
    (5#u64, 1#u64), (10#u64, 5#u64), (8#u64, 10#u64), (2#u64, 8#u64),
    (7#u64, 2#u64), (11#u64, 7#u64), (4#u64, 11#u64), (0#u64, 4#u64),
    (7#u64, 2#u64), (11#u64, 7#u64), (6#u64, 11#u64), (1#u64, 6#u64),
    (7#u64, 2#u64), (11#u64, 7#u64), (4#u64, 11#u64), (0#u64, 4#u64)]

/-- The number of the flow is found in the table of BBR. -/
theorem found : event.FlowId.Insts.CoreCmpOrd.cmp 1#u64 1#u64 = ok .eq := by
  simp [event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

attribute [local simp] image.SimulationImage.bbr_sender image.TcpReceivers.sack image.SackHost.bbr_sender found Result.match.ok

notes_are written

end DispatchProof.Accept.Bbr
