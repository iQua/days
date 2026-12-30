import Proof.Dispatch.Facts
import Proof.Dispatch.SwitchArm

/-! # What the image of a run says of its switch ports

A port marks at departure, trims and carries SACK options in the whole run or not at all
(`Still.switches`). `Tuned` compares this with the model image: with its table of the LPs that mark
at departure, and with its header size. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec
open Model Completion

/-- **The switch ports of the image `net`.** `TRIM` is the flag of the driver for a run with a port that
    trims, marks at departure or carries SACK options. -/
structure Tuned {R : NodeKind → Type} (image : SimulationImage (family R)) (net : RustTime.image.SimulationImage)
    (TRIM : Bool) : Prop where
  nodes : net.nodes.val.map descriptor = image.nodes
  departs : ∀ n ∈ image.nodes, n.kind = .switch → ∀ w, (HostArm.wires net.switch_states.val)[n.stateSlot]? = some [w] →
    image.markAtDeparture n.id = w.2.2.departs
  /-- The validator accepts the same header size at all ports or none. -/
  trims : image.trimming ≠ none → ∀ ws ∈ HostArm.wires net.switch_states.val, ∀ w ∈ ws, w.2.2.trims = true
  /-- A port cuts to the header size of the run. -/
  cuts : ∀ ws ∈ HostArm.wires net.switch_states.val, ∀ w ∈ ws, ∀ size, w.2.2.cut = some size →
    ∃ t, image.trimming = some t ∧ t.sizeBytes = size.val
  plain : TRIM = false → ∀ ws ∈ HostArm.wires net.switch_states.val, ∀ w ∈ ws, w.2.2.departs = false ∧ w.2.2.trims = false ∧ w.2.2.sacks = false

variable {H : Type} {sentBits : SentBits} {hosts : Rust → List (Model.Row H)}

/-- A port of a reached state is one of the image. -/
theorem port_kept {net : RustTime.image.SimulationImage} {x : Rust} (still : HostArm.Still net x) {slot : Nat} {R : Model.Row Kept}
    (at' : ((storage sentBits hosts).rows x .switch)[slot]? = some R) {q : RustTime.image.SwitchQueueState}
    (one : R.rest.queues = [q]) :
    (HostArm.wires net.switch_states.val)[slot]? = some [(q.egress_link, q.pfc.isSome, tuningOf q)] := by
  have at' : (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image) :
    List (Model.Row Kept))[slot]? = some R := at'
  rw [List.getElem?_mapIdx] at at'
  obtain ⟨s, there, rfl⟩ := Option.map_eq_some_iff.mp at'
  rw [← still.switches]
  simp only [HostArm.wires, List.getElem?_map, there, Option.map_some]
  obtain ⟨q0, lone, rfl⟩ := List.map_eq_singleton_iff.mp (show s.queues.val.map erase = [q] from one)
  rw [lone]
  simp only [HostArm.wiresOf, List.map_cons, List.map_nil, tuningOf_erase]
  simp only [erase, unrecorded_isSome]

end DispatchProof.SwitchArm
