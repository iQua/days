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
  /-- Nonmarking queues can share a switch with either kind of ramp. -/
  points : ∀ n ∈ image.nodes, n.kind = .switch → ∀ ws, (HostArm.wires net.switch_states.val)[n.stateSlot]? = some ws →
    image.markAtDeparture n.id = ws.any (·.2.2.departs) ∧
      ∀ w ∈ ws, w.2.2.arrives = true → image.markAtDeparture n.id = false
  /-- The validator accepts the same header size at all ports or none. -/
  trims : image.trimming ≠ none → ∀ ws ∈ HostArm.wires net.switch_states.val, ∀ w ∈ ws, w.2.2.trims = true
  /-- A port cuts to the header size of the run. -/
  cuts : ∀ ws ∈ HostArm.wires net.switch_states.val, ∀ w ∈ ws, ∀ size, w.2.2.cut = some size →
    ∃ t, image.trimming = some t ∧ t.sizeBytes = size.val
  plain : TRIM = false → ∀ ws ∈ HostArm.wires net.switch_states.val, ∀ w ∈ ws, w.2.2.departs = false ∧ w.2.2.trims = false ∧ w.2.2.sacks = false

theorem Tuned.departs {R : NodeKind → Type} {image : SimulationImage (family R)}
    {net : RustTime.image.SimulationImage} {TRIM : Bool} (tuned : Tuned image net TRIM)
    (n : NodeDescriptor) (mem : n ∈ image.nodes) (switch : n.kind = .switch)
    (w : Option event.LinkId × Bool × Tuning) (at' : (HostArm.wires net.switch_states.val)[n.stateSlot]? = some [w]) :
    image.markAtDeparture n.id = w.2.2.departs := by
  simpa using (tuned.points n mem switch [w] at').1

variable {H : Type} {sentBits : SentBits} {hosts : Rust → List (Model.Row H)}

/-- This restriction comes from the Adaptive check. The representation of
    a port and the invariant for its queue do not depend on it. -/
def _root_.DispatchProof.Routing.Uncontrolled (net : RustTime.image.SimulationImage) : Prop :=
  Routing.adaptive net = true → ∀ s ∈ net.switch_states.val, ∀ q ∈ s.queues.val,
    pfcOf q.pfc = none ∧ creditOf q.pfc = none

theorem unmonitored {net : RustTime.image.SimulationImage} {x : Rust}
    (checked : Routing.Uncontrolled net) (on : Routing.adaptive net = true)
    (still : HostArm.Still net x)
    {s : RustTime.image.SwitchState} (mem : s ∈ x.switch_states.val)
    {q : RustTime.image.SwitchQueueState} (port : q ∈ s.queues.val) :
    pfcOf q.pfc = none ∧ creditOf q.pfc = none := by
  have member : HostArm.wiresOf s.queues.val ∈ HostArm.wires net.switch_states.val := by
    rw [← still.switches]
    exact List.mem_map_of_mem mem
  obtain ⟨s', here, eq⟩ := List.mem_map.mp member
  have has : (q.egress_link, q.pfc.isSome, tuningOf q) ∈ HostArm.wiresOf s'.queues.val := by
    change HostArm.wiresOf s'.queues.val = HostArm.wiresOf s.queues.val at eq
    rw [eq]
    exact List.mem_map_of_mem port
  obtain ⟨q', at', same⟩ := List.mem_map.mp has
  have tuned : tuningOf q' = tuningOf q := (Prod.mk.inj (Prod.mk.inj same).2).2
  have controls := congrArg Tuning.controlled tuned
  obtain ⟨p, c⟩ := checked on _ here _ at'
  have off : ((pfcOf q.pfc).isSome || (creditOf q.pfc).isSome) = false :=
    controls.symm.trans (by simp only [tuningOf, p, c]; rfl)
  simpa using off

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
