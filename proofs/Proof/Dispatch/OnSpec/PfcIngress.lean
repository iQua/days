import Proof.Dispatch.OnSpec.PfcFlow
import Proof.Dispatch.OnSpec.PfcPrevious
import Proof.Dispatch.OnSpec.PfcReception
import Proof.Dispatch.OnSpec.PfcTable

/-! # The input of the shared monitor at an actual admission -/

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

theorem ingress_at {pick : Arrival} {s : View} {j : Nat} {q : image.SwitchQueueState}
    {old value : U32} {u z : Trip.Path} {k : Nat} {id : event.LinkId} {out : Node}
    (net : Network r pick.plan) (point : Point r.net pick.plan pick.node)
    (h : Incoming r pick.x before pick.node a mark e)
    (member : (⟨a.target.val, .switch, pick.node.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes)
    (state : s = before.localState ⟨a.target.val, .switch, pick.node.state_slot.val⟩)
    (routed : e.descriptor.kind.is_control_frame = ok false)
    (delivery : Delivery r.net pick w e.descriptor old value u z k id out)
    (link : q.egress_link = some id) :
    ∃ f prev src, Ingress (HostArm.pathsOf r.values.chosen) (localAt s j) a q e.descriptor f prev ∧
      (siteOf r pick.plan a.target.val pick.node.state_slot.val).into src = prev.val := by
  have lane := (data_lane net point h routed).2
  obtain ⟨f, flow, last⟩ := flow_at net point h lane
  obtain ⟨v, path, now, choice, agree⟩ := h.during.arrived _ h.pending (congrArg EventProof.kind h.remote) lane
  change chosenPath r.SPRAY pick.x a.payload.val = some v at now
  rw [net.sprayed] at now
  cases chosen_decodes h.stored now delivery.old
  have commit : Trip.Matches (Trip.Shares r.net) (.incoming pick.node.id.val) (some u)
      (HostArm.pathsOf r.values.chosen e.descriptor.id) := by
    change r.values.chosen a.payload.val = some path at choice
    simp only [h.named, h.owner, HostArm.pathsOf, choice, Option.join_some]
    exact agree
  obtain ⟨prev, prior, edge⟩ := entered (flow := f) (kind := e.descriptor.kind)
    delivery.path point net.woven.joined commit (last _)
  obtain ⟨l, found, home⟩ := egress_of_passage delivery.path point net.woven.joined
  have netAt : (localAt s j).privateState.rest.net = r.net := by
    rw [local_net, state, (layout_of h.sync _ member).1]
  refine ⟨f, prev, _, ⟨h.named, netAt ▸ flow, by rw [link]; rfl, ?_, ?_⟩, siteInto edge⟩
  · rw [netAt, link, ← h.owner]; exact prior
  · simp only [incoming, netAt, link, Option.bind_some, found, flow, home, prior, Option.map_some]

end DispatchProof.OnSpec.Adaptive.Pause
