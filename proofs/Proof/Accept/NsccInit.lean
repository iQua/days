import Proof.Accept.Concrete
import Proof.Accept.Images.Nscc

/-! # The initial state of the mixed image -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

image_tables_at 10000#u64

evaluation start.state := started compiled using [started, Cloned.copiedControl, Cloned.copiedTrim, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

end DispatchProof.Accept.Nscc
