import Proof.Dispatch.AdaptivePass
import Proof.Dispatch.AdaptiveLoads
import Proof.Dispatch.AdaptiveFlows
import Proof.Dispatch.AdaptiveFrame

/-! # The routing and memory part of an arrival

The specification first routes the packet, then admits it at that
port. The rank and switch state below are those in the cut between
these two operations, even for a packet which admission will drop. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion SwitchArm
open RailSpec (Node)
open SprayProof (decodedLinks)

inductive Steering (a : Arrival) (w : State) (r r' : U32) (out : Node) : Prop
  | direct (forced : Forced a out)
      (route : ∀ ports, (a.sw ports).route (model a.plan.fabric) a.x.image.seed.val (target a) = some (out, a.sw ports))
      (rank : r' = r) (same : w = a.x)
  | compared {i j p next ports}
      (port : out = .switch p.val) (comparison : Comparison a i j p next ports)
      (write : Write a w i j p next r r')

/-- The actual ranks on both sides of the decision, the switch rule,
    and the corresponding hop in the two decoded paths. -/
structure Delivery (im : image.SimulationImage) (a : Arrival) (w : State) (d : image.PacketDescriptor)
    (r r' : U32) (u v : Trip.Path) (k : Nat) (l : event.LinkId) (out : Node) : Prop where
  atEntry : a.x.spray = some a.runtime
  row : a.runtime.switches.val[a.node.state_slot.val]? = some a.st
  rank : choiceAt a.runtime d.id = some r
  fresh : ∃ rt, w.spray = some rt ∧ choiceAt rt d.id = some r'
  old : HostArm.decodes true a.x d = ok (some u)
  new : HostArm.decodes true w d = ok (some v)
  path : Passage im a r r' u v k l out
  rule : Steering a w r r' out

def Delivered (im : image.SimulationImage) (x w : State) (n : image.NodeDescriptor)
    (plan : spray.SprayImage) (d : image.PacketDescriptor) (l : event.LinkId) : Prop :=
  ∃ f runtime st leaf r r' u v k out, Start.entryOf plan d.flow = some f ∧
    usesPaths f = true ∧ Delivery im (arrival x n plan runtime st d f leaf) w d r r' u v k l out

variable {im : image.SimulationImage} {x w : State} {n : image.NodeDescriptor} {plan : spray.SprayImage}
    {d : image.PacketDescriptor} {out : Option event.LinkId}

/-- A link read in the packet's new path. -/
structure ReadLink (im : image.SimulationImage) (w : State) (n : image.NodeDescriptor)
    (d : image.PacketDescriptor) (l : event.LinkId) : Prop where
  fromHere : Route.sourceOf im.links.deref l = n.id
  found : ∀ v, HostArm.decodes true w d = ok (some v) → ∃ k : Nat, (decodedLinks v)[k]? = some l

theorem read_link (point : Point im plan n) (joining : Start.Joining im) (ids : Numbered im)
    (net : w.image = im) (run : w.packet_egress_link d n.id = ok (.Ok out)) :
    ∃ l, out = some l ∧ ReadLink im w n d l := by
  obtain ⟨_, way, l, i, _, _, decoded, eq, at', source⟩ := point.link joining ids net run
  refine ⟨l, eq, source, ?_⟩
  intro v read
  cases Completion.same (read.symm.trans decoded)
  exact ⟨i, at'⟩

/-- Read the old rank directly from the runtime. -/
theorem initial_route {runtime : scalar.SprayRuntime} {f : spray.SprayFlowState} {u : Trip.Path}
    (point : Point im plan n) (woven : Woven im plan) (net : x.image = im) (before : Choosing x)
    (need : HostArm.needsChoice d.kind = true) (flow : Start.entryOf plan d.flow = some f)
    (uses : usesPaths f = true) (held : x.spray = some runtime) (old : HostArm.decodes true x d = ok (some u)) :
    ∃ r, choiceAt runtime d.id = some r ∧
      spray.decode_path_links plan.fabric (fromSlot f (HostArm.forward d.kind)) (toSlot f (HostArm.forward d.kind)) r = ok (some u) := by
  rw [Start.decodes_choice before (net ▸ point.checked.present) held need flow uses] at old
  split at old
  · cases Completion.same old
  · rename_i r rank
    exact ⟨r, rank, (leads_iff point.checked woven (List.mem_of_getElem? flow) uses).mp old⟩

end DispatchProof.AdaptiveArm
