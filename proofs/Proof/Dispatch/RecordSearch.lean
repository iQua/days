import Proof.Dispatch.Armed
import Proof.Dispatch.Unrecorded

/-! # The selective record of a flow

The validator's search and the engine's search always give the recovery row named by
`recordFor`. The mutable search also lends the flow's controller. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime

variable {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}

theorem record_search (sel : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) :
    scalar.selective.find_sender sel flow = ok (recordFor sel flow) := by
  obtain ⟨_, look⟩ := record_search_ends sel flow
  rw [recordFor_of look]
  exact look

theorem borrow_record {s} (has : recordFor sel flow = some s) :
    ∃ back, scalar.selective.find_sender_mut sel flow = ok (some (s, controlFor sel flow), back) := by
  have look := record_search sel flow
  rw [has] at look
  exact mut_found look

end DispatchProof.HostArm
