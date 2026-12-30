import Proof.Accept.NsccChecks
import Proof.Accept.NsccDelays

/-! # Acceptance of a plain selective pair and an NSCC pair sharing a trim port -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
attribute [local simp] first_mtu
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

list_premises
extra_premises
links_premise
unsacked_premise
unlabelled_premise
answered_premise
table_premises 12#u64
path_premises
transport_premises false
sender_premises
durations_premise

/-- Every check, including the controller and the delay notes for a cut header. -/
theorem image_accepted : Accepted false false false true compiled written :=
  accepted_with noted_at (imagePath_off rfl) (.off rfl)

end DispatchProof.Accept.Nscc
