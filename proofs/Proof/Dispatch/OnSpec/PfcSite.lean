import Proof.Dispatch.OnSpec.PfcLabels
import Proof.Dispatch.OnSpec.PfcEquipped

/-! # The site of a switch for the whole run

All lists below are determined by the static image. In particular,
the other ports in the request scan are the full outgoing table,
including outputs outside the routing comparison. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)

def outputs (im : image.SimulationImage) (slot : Nat) := outgoing im.nodes.val im.links.val slot

noncomputable def names (im : image.SimulationImage) (f : spray.SprayFabric) (slot : Nat) :=
  (outputs im slot).map (portName f (endsOf im) slot)

noncomputable def outLink (im : image.SimulationImage) (f : spray.SprayFabric)
    (slot : Nat) (n : Node) : DaysExecutor.LinkDescriptor :=
  let j := (names im f slot).idxOf n
  (((outputs im slot)[j]?.bind (HostArm.linkOf im)).map TimeProof.link).getD ⟨0, 0, 0, 0, 0⟩

noncomputable def siteOf {H M A Y : Type} (r : Setting H M A Y) (plan : spray.SprayImage)
    (owner slot : Nat) : Site where
  node := owner
  count := r.net.nodes.val.length
  ports := names r.net plan.fabric slot
  out := outLink r.net plan.fabric slot
  peer := fun n => (outLink r.net plan.fabric slot n).physicalTarget
  into := fun n => ((AdaptiveArm.cable plan.fabric n slot).map UScalar.val).getD r.net.links.val.length
  port := fun l => ((outputs r.net slot).find? fun k => k.val == l).map
    (portName plan.fabric (endsOf r.net) slot)
  lane := lane r.image owner

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {slot owner j : Nat} {id : event.LinkId} {n : Node}

theorem siteAddress (r : Setting H M A Y) (plan : spray.SprayImage) (slot : Nat) (a : Raw) :
    Address r a (siteOf r plan a.target.val slot) := ⟨rfl, rfl, rfl⟩

theorem outputs_distinct {im : image.SimulationImage} (ids : AdaptiveArm.Numbered im) (slot : Nat) :
    (outputs im slot).Nodup := by
  have all : im.links.val.Pairwise (fun l k => l.id ≠ k.id) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have a := ids i _ (List.getElem?_eq_getElem hi)
    have b := ids j _ (List.getElem?_eq_getElem hj)
    exact lt.ne (a.symm.trans ((congrArg UScalar.val eq).trans b))
  exact List.pairwise_map.mpr (all.filter _)

theorem ports_distinct (ids : AdaptiveArm.Numbered r.net)
    (shape : Shape plan.fabric) (joined : Joined r.net plan.fabric) (owner slot : Nat) :
    (siteOf r plan owner slot).ports.Nodup :=
  (outputs_distinct ids slot).map (name_injective shape joined.wired slot)

theorem siteInto (edge : table plan.fabric (endsOf r.net) id = (n, .switch slot)) :
    (siteOf r plan owner slot).into n = id.val := by
  simp only [siteOf, (table_iff.mp edge).2, Option.map_some, Option.getD_some]

theorem port_at (link : (outputs r.net slot)[j]? = some id) :
    (siteOf r plan owner slot).ports[j]? = some (portName plan.fabric (endsOf r.net) slot id) := by
  rw [siteOf, names, List.getElem?_map, link]; rfl

theorem sitePort (link : (outputs r.net slot)[j]? = some id)
    (port : (siteOf r plan owner slot).ports[j]? = some n) :
    (siteOf r plan owner slot).port id.val = some n := by
  have found : ((outputs r.net slot).find? fun k => k.val == id.val) = some id := by
    cases read : (outputs r.net slot).find? (fun k => k.val == id.val) with
    | none => exact (List.find?_eq_none.mp read id (List.mem_of_getElem? link) (by simp)).elim
    | some k =>
      have eq := List.find?_some read
      exact congrArg some (UScalar.eq_of_val_eq (eq_of_beq eq))
  simp only [siteOf, found, Option.map_some]
  exact (port_at (plan := plan) (owner := owner) link).symm.trans port

theorem siteOut {l : image.LinkDescriptor}
    (distinct : (siteOf r plan owner slot).ports.Nodup)
    (link : (outputs r.net slot)[j]? = some id)
    (port : (siteOf r plan owner slot).ports[j]? = some n)
    (known : HostArm.linkOf r.net id = some l) :
    (siteOf r plan owner slot).out n = TimeProof.link l := by
  have idx : (names r.net plan.fabric slot).idxOf n = j := index distinct port
  simp only [siteOf, outLink, idx, link, Option.bind_some, known, Option.map_some, Option.getD_some]

end DispatchProof.OnSpec.Adaptive.Pause
