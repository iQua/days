import Proof.Dispatch.OnSpec.AdaptiveAir
import Proof.Dispatch.Returned

/-! # Resolving the flow at an adaptive data arrival -/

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

theorem data_lane (net : Network r plan) (point : Point r.net plan node)
    (h : Incoming r x before node a mark e) (routed : e.descriptor.kind.is_control_frame = ok false) :
    (factsOf e.descriptor).travels ∧
    (r.image.packetIdentity a.payload.val).kind.deliveryLane = some .service := by
  obtain ⟨notice, token⟩ := h.lane net point
  have travels : (factsOf e.descriptor).travels := SwitchArrive.queueing_travels
    (fun _ eq => by simp [eq, image.PacketKind.is_control_frame] at routed)
    (fun _ eq => by simp [eq, image.PacketKind.is_control_frame] at routed) notice token
  refine ⟨travels, ?_⟩
  rw [net.listed.packet (known_of h.during h.stored), Facts.original_kind]
  split
  · rfl
  · exact travels

theorem flow_at (net : Network r plan) (point : Point r.net plan node)
    (h : Incoming r x before node a mark e)
    (lane : (r.image.packetIdentity a.payload.val).kind.deliveryLane = some .service) :
    ∃ f, HostArm.flowOf r.net e.descriptor.flow = some f ∧
      (∀ b : Bool, (if b then f.target else f.source) ≠ node.id) := by
  obtain ⟨t, mapped⟩ := net.mapped
  have visits := h.visits
  rw [mapped.course] at visits
  cases pick : r.net.flows.deref.val.find? (·.id.val == (r.image.packetIdentity a.payload.val).flow) with
  | none =>
    unfold Wiring.courseOf at visits
    rw [pick] at visits
    cases kind : (r.image.packetIdentity a.payload.val).kind <;>
      simp [kind, PacketKind.deliveryLane] at lane visits
  | some f =>
    have mem : f ∈ r.net.flows.val := by rw [← Start.slice_val]; exact List.mem_of_find?_eq_some pick
    have ids := t.channels.notifies.ids
    rw [mapped.tabled.flows] at ids
    have matchId := List.find?_some pick
    have own := eq_of_beq matchId
    rw [net.listed.packet (known_of h.during h.stored), Facts.original_flow] at own
    have eq : f.id = e.descriptor.flow := UScalar.eq_of_val_eq own
    refine ⟨f, by rw [← eq]; exact Start.flow_found ids mem, ?_⟩
    obtain ⟨src, dst⟩ := net.prepared.joining.hosts f mem
    intro b same
    obtain ⟨n, there, id, kind⟩ : ∃ n ∈ r.net.nodes.val, n.id = node.id ∧ n.kind = .Host := by
      rw [← same]; split <;> assumption
    have at' := point.placing.at' point.member
    rw [← id, point.placing.at' there] at at'
    cases at'
    cases kind.symm.trans point.switch

end DispatchProof.OnSpec.Adaptive.Pause
