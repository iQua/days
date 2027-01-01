import Proof.Dispatch.AdaptiveDirect
import Proof.Dispatch.AdaptiveRevise

/-! # The link taken at the switch is the link of the specified route

Read the link from the path decoded after this decision and locate the
same switch on the path decoded before it. No earlier link can change. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion
open SprayProof (decodedLinks)
open RailSpec (Node)

structure Passage (im : image.SimulationImage) (a : Arrival) (r r' : U32) (x y : Trip.Path)
    (k : Nat) (l : event.LinkId) (out : Node) : Prop where
  attached : Ends.attached a.ends a.plan.fabric
  before : spray.decode_path_links a.plan.fabric a.ends.src a.ends.dst r = ok (some x)
  after : spray.decode_path_links a.plan.fabric a.ends.src a.ends.dst r' = ok (some y)
  earlier : Trip.Prefix im x y k
  here : (Trip.sources im x)[k]? = some a.node.id.val
  link : (decodedLinks y)[k]? = some l
  physical : endsOf im l = (.switch a.node.state_slot.val, out)

variable {im : image.SimulationImage} {a : Arrival} {r r' i j p : U32} {x y : Trip.Path} {k : Nat}
    {l : event.LinkId} {out : Node} {w : State} {next : adaptive.AdaptiveState}

private theorem position (at' : (decodedLinks y)[k]? = some l)
    (source : Route.sourceOf im.links.deref l = a.node.id) :
    (Trip.sources im y)[k]? = some a.node.id.val := by
  rw [Trip.sources, List.getElem?_map, at', Option.map_some, source]

theorem direct_pass (point : Point im a.plan a.node) (joined : Joined im a.plan.fabric)
    (attached : Ends.attached a.ends a.plan.fabric)
    (path : spray.decode_path_links a.plan.fabric a.ends.src a.ends.dst r = ok (some x))
    (at' : (decodedLinks x)[k]? = some l) (source : Route.sourceOf im.links.deref l = a.node.id)
    (forced : Forced a out) : Passage im a r r x x k l out :=
  ⟨attached, path, path, ⟨rfl, rfl⟩, position at' source, at',
    direct_link point joined attached path (List.mem_of_getElem? at') source forced⟩

theorem Write.passage (point : Point im a.plan a.node) (joined : Joined im a.plan.fabric)
    (attached : Ends.attached a.ends a.plan.fabric)
    (path : spray.decode_path_links a.plan.fabric a.ends.src a.ends.dst r = ok (some x))
    (seen : a.node.id.val ∈ Trip.sources im x) (step : Write a w i j p next r r')
    (path' : spray.decode_path_links a.plan.fabric a.ends.src a.ends.dst r' = ok (some y))
    (at' : (decodedLinks y)[k]? = some l) (source : Route.sourceOf im.links.deref l = a.node.id) :
    Passage im a r r' x y k l (.switch p.val) := by
  obtain ⟨z, hop, cable, dec, _, physical, link, _, unique, prefix', _, here⟩ :=
    point.revise joined attached path seen step.many step.picked.1 step.refined
  cases Completion.same (dec.symm.trans path')
  have there := congrArg (·[hop]?) prefix'.targets
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_take_of_lt (Nat.lt_succ_self _), here] at there
  have same : hop = k := (Trip.index_at unique.distinct there.symm).symm.trans
    (Trip.index_at unique.distinct (position (a := a) at' source))
  subst hop
  cases Option.some.inj (link.symm.trans at')
  exact ⟨attached, path, path', prefix', here, at', physical⟩

end DispatchProof.AdaptiveArm
