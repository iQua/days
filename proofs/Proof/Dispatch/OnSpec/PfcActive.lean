import Proof.Dispatch.OnSpec.PfcFlow
import Proof.Dispatch.OnSpec.PfcFlight

/-! # Why a one-output data arrival also has a decoded path

A packet with neither a chosen path nor a static route can only
visit a host. A nonempty route requires a spray entry, as does a
chosen path offered by the launch. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)
open Aeneas.Std.Result
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {x w : Rust} {before : MachineState Rows} {node : image.NodeDescriptor} {a : Raw}
    {mark : Bool} {e : StoreSpec.Entry image.PacketDescriptor}

theorem data_active (net : Network r plan) (routes : Routes r) (point : Point r.net plan node)
    (h : Incoming r x before node a mark e)
    (lane : (r.image.packetIdentity a.payload.val).kind.deliveryLane = some .service) :
    HostArm.sprays r.net e.descriptor = true := by
  have need := (needed net h.sync h.stored lane).1
  obtain ⟨f, found, last⟩ := flow_at net point h lane
  obtain ⟨mem, own⟩ := Wiring.flow_known found
  have use : ∃ s, Start.entryOf plan f.id = some s ∧ usesPaths s = true := by
    cases choice : HostArm.pathsOf r.values.chosen e.descriptor.id with
    | some path =>
      have known := known_of h.during h.stored
      rw [← h.named] at known
      obtain ⟨other, s, rank, here, row, uses, _⟩ := routes.offered known choice own
      cases here.symm.trans net.checked.present
      exact ⟨_, row, uses⟩
    | none =>
      obtain ⟨t, mapped⟩ := net.mapped
      have ids := flow_ids_unique t.channels.notifies.ids
      rw [mapped.tabled.flows] at ids
      have eq : (r.image.packetIdentity a.payload.val).flow = f.id.val := by
        rw [net.listed.packet (known_of h.during h.stored), Facts.original_flow, own]; rfl
      have visits := h.visits
      rw [mapped.course, Wiring.course_travels lane (Wiring.found_at ids mem eq),
        Wiring.chosen_eq, ← h.named, choice] at visits
      apply net.uses f (by rw [← Start.slice_val]; exact mem)
      by_cases empty : f.route.val = []
      · refine .inr (fun reverse => ?_)
        simp only [Wiring.trip, empty, reverse, ite_self, ite_true, List.mem_singleton] at visits
        split at visits
        · exact last false (UScalar.eq_of_val_eq visits.symm)
        · exact last true (UScalar.eq_of_val_eq visits.symm)
      · exact .inl empty
  obtain ⟨s, row, uses⟩ := use
  rw [own] at row
  exact Start.sprays_iff.mpr ⟨need, _, s, net.checked.present, row, uses⟩

end DispatchProof.OnSpec.Adaptive.Pause
