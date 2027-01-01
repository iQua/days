import Proof.Dispatch.OnSpec.PfcPeer
import Proof.Dispatch.StartSpray

/-! # A packet's committed path is one of the accepted fabric paths -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime
open AdaptiveProof Completion AdaptiveArm
open SprayProof (decodedLinks)
open RailSpec (Node)
open Assembly SwitchArm HostArm

structure Routes {H M A Y : Type} (r : Setting H M A Y) : Prop where
  checked : Start.Sprayable r.net
  offered : ∀ {d : image.PacketDescriptor} {path : Trip.Path} {f : image.FlowDescriptor},
    r.values.identity d.id.val = some ((factsOf d).original r.net) →
    pathsOf r.values.chosen d.id = some path → f.id = d.flow →
    Start.Offered r.net f (HostArm.forward d.kind) path

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {d : image.PacketDescriptor} {path : Trip.Path} {f : image.FlowDescriptor}

theorem routes_of [Ord M] {l : Start.Launch H M A Y} (checked : Start.Sprayable l.im) :
    Routes l.setting where
  checked := checked
  offered {d path f} identity at' flow := by
    obtain ⟨t, same, _, _, _, each⟩ := Start.Launch.offered at'
    cases Option.some.inj (same.symm.trans identity)
    have dir : decide (((factsOf d).original l.im).kind = .data) = HostArm.forward d.kind := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact original_data l.im d
    rw [← dir]
    exact each f (by rw [Facts.original_flow]; exact flow)

theorem Routes.path_info (routes : Routes r) (net : Network r plan)
    (mem : f ∈ r.net.flows.val) (offered : Start.Offered r.net f (HostArm.forward d.kind) path) :
    ∃ (src dst : Usize) (rank : U32), src.val < plan.fabric.host_switch.length ∧ dst.val < plan.fabric.host_switch.length ∧
      spray.decode_path_links plan.fabric src dst rank = ok (some path) ∧
      ∀ u, Completion.placeOf r.net u = some (.host dst.val) →
        u = if HostArm.forward d.kind then f.target else f.source := by
  obtain ⟨other, s, rank, current, row, active, decode⟩ := offered
  cases Option.some.inj (current.symm.trans net.checked.present)
  obtain ⟨hs, hd, _, src, _, dst⟩ := Start.seats net.prepared.placing net.prepared.joining
    routes.checked.woven routes.checked.seated net.checked.present mem row active
  obtain ⟨one, two⟩ := slot_bounds (HostArm.forward d.kind) hs hd
  refine ⟨_, _, rank, one, two, decode, ?_⟩
  cases dir : HostArm.forward d.kind <;>
    simp only [toSlot, SprayProof.u32_to_usize_val, Bool.false_eq_true, ite_false, ite_true]
  · exact src
  · exact dst

end DispatchProof.OnSpec.Adaptive.Pause
