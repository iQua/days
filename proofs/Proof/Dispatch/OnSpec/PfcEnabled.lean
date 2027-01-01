import Proof.Dispatch.OnSpec.PfcData
import Proof.Dispatch.StartTuned

/-! # Every output of a switch in a PFC image

The validator tests for PFC at the switch queues. Host state alone
does not distinguish PFC from an image with RoCE senders. Uniformity
of the trim setting extends the absence of a high FIFO to the whole
image. The wires persist through all calls, including at ports the
routing policy does not sample. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof.Live
open Model Completion SwitchArm Assembly SwitchArrive
open scoped HostArm

def Enabled (im : image.SimulationImage) : Prop :=
  ∃ s ∈ im.switch_states.val, ∃ q ∈ s.queues.val, ∃ p, pfcOf q.pfc = some p

variable {im : image.SimulationImage} {TRIM : Bool}

theorem Enabled.no_trim (enabled : Enabled im) (checks : Start.Choosing TRIM im)
    {s : image.SwitchState} (mem : s ∈ im.switch_states.val)
    {q : image.SwitchQueueState} (inside : q ∈ s.queues.val) : trimOf q.pfc = none := by
  obtain ⟨w, here, v, port, p, control⟩ := enabled
  have mix := checks.mix w here v port
  have clear : trimOf v.pfc = none := by
    by_contra cut
    have off : pfcOf v.pfc = none := by
      rcases h : v.pfc with _ | (_ | _ | _ | _ | _ | _ | ctl) <;> rw [h] at mix cut <;>
        first | exact absurd rfl cut | rfl | exact (mix cut).1
    cases control.symm.trans off
  obtain ⟨_, alike⟩ := checks.alike
  have eq := (alike s mem q inside).trans (alike w here v port).symm
  rw [clear] at eq
  simpa using eq

variable {H M A Y : Type} {r : Setting H M A Y} {slot : Nat} {a : Raw}
    {x : Rust} {w : Row Kept} {q : image.SwitchQueueState}

theorem installed (enabled : Enabled r.net) (checks : Start.Choosing r.TRIM r.net)
    (roots : Rooted r.image r.net)
    (member : (⟨a.target.val, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (still : HostArm.Still r.net x)
    (row : ((hostStorage r.values.sent).rows x .switch)[slot]? = some w)
    (inside : q ∈ w.rest.queues) :
    trimOf q.pfc = none ∧ (q.pfc.isSome = true →
      ∃ e l, q.egress_link = some e ∧ HostArm.linkOf r.net e = some l ∧ l.source = a.target) := by
  have wires : (HostArm.wires r.net.switch_states.val)[slot]? = some (HostArm.wiresOf w.rest.queues) := by
    rw [← still.switches, HostArm.wires_rows r.values.sent (HostArm.hosts r.values.sent), List.getElem?_map]
    exact congrArg (Option.map fun R : Row Kept => HostArm.wiresOf R.rest.queues) row
  rw [HostArm.wires, List.getElem?_map] at wires
  obtain ⟨s, found, same⟩ := Option.map_eq_some_iff.mp wires
  have entry : (q.egress_link, q.pfc.isSome, tuningOf q) ∈ HostArm.wiresOf s.queues.val := by
    rw [same]
    exact List.mem_map_of_mem inside
  obtain ⟨v, old, eq⟩ := List.mem_map.mp entry
  obtain ⟨out, flags⟩ := Prod.mk.inj eq
  obtain ⟨on', tuning⟩ := Prod.mk.inj flags
  constructor
  · have cut := congrArg Tuning.cut tuning
    have off := enabled.no_trim checks (List.mem_of_getElem? found) old
    simpa [tuningOf, off] using cut.symm
  · intro on
    obtain ⟨e, l, id, link, src⟩ := roots a.target slot s member found v old (on'.trans on)
    exact ⟨e, l, out.symm.trans id, link, src⟩

end DispatchProof.OnSpec.Adaptive.Pause
