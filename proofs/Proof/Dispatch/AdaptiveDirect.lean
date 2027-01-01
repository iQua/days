import Proof.Adaptive.Walk
import Proof.Dispatch.AdaptiveRoute

/-! # The physical link at a forced hop

When the probe does not compare loads, it leaves the path alone.
The outgoing link in that path goes to the attached host or to the
only next switch. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion Start
open SprayProof (decodedLinks)
open RailSpec (Node)

variable {f : SpraySpec.Fabric} {s d here : Nat} {xs : List Nat} {out : Node}

private theorem last (path : Walk f d s xs) : (s :: xs).getLast? = some d := by
  induction xs generalizing s with
  | nil => rw [show s = d from path]; rfl
  | cons n rest ih => exact ih (s := n) path.2

private theorem hop (path : Walk f d s xs)
    (mem : (.switch here, out) ∈ RailSpec.hops (s :: xs)) :
    ∃ p, p ∈ AdaptiveSpec.nextHops f here d ∧ out = .switch p := by
  induction xs generalizing s with
  | nil => cases mem
  | cons n rest ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact ⟨_, path.1, rfl⟩
    · exact ih (s := n) path.2 tail

private theorem follows {src dst r : Nat} {path : List Nat} (way : f.switchPath s d r = some path)
    (mem : (.switch here, out) ∈ RailSpec.links src dst path) :
    (here = d ∧ out = .host dst) ∨ ∃ p, p ∈ AdaptiveSpec.nextHops f here d ∧ out = .switch p := by
  obtain ⟨xs, rfl, walk⟩ := rank_walk way
  simp only [RailSpec.links, List.head?_cons, last walk, List.mem_append, List.mem_cons, Prod.mk.injEq,
    reduceCtorEq, false_and, false_or, List.not_mem_nil, or_false, Node.switch.injEq] at mem
  exact mem.symm.imp_right (hop walk)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {n : image.NodeDescriptor}
    {e : Ends} {r : U32} {y : spray.DecodedPath} {l : event.LinkId}

theorem Point.exits (p : Point im plan n) (joined : Joined im plan.fabric) (attached : Ends.attached e plan.fabric)
    (path : spray.decode_path_links plan.fabric e.src e.dst r = ok (some y))
    (mem : l ∈ decodedLinks y) (source : Route.sourceOf im.links.deref l = n.id) :
    (endsOf im l).1 = .switch n.state_slot.val ∧
    ((n.state_slot = e.last ∧ (endsOf im l).2 = .host e.dst.val) ∨
      ∃ j, j ∈ candidates plan.fabric n.state_slot e.last ∧ (endsOf im l).2 = .switch j) := by
  obtain ⟨hs, es⟩ := List.getElem?_eq_some_iff.mp attached.1
  obtain ⟨hd, ed⟩ := List.getElem?_eq_some_iff.mp attached.2
  have here : (endsOf im l).1 = .switch n.state_slot.val := by
    obtain ⟨k, row, _, from'⟩ := decoded_source joined hs hd path mem
    simp only [Route.sourceOf, slice_val, row, Option.map_some, Option.getD_some] at source
    have loc := p.here
    rw [← source, placeAt_id, from'] at loc
    exact loc
  obtain ⟨out, ran, spec⟩ := SprayProof.decode_path_links_refines plan.fabric _ joined.wired e.src e.dst r hs hd
  cases Completion.same (path.symm.trans ran)
  rw [es, ed, SpraySpec.Fabric.routeLinks, Option.map_some] at spec
  obtain ⟨xs, eq, same⟩ := Option.map_eq_some_iff.mp spec.symm
  have edge : (.switch n.state_slot.val, (endsOf im l).2) ∈ RailSpec.links e.src.val e.dst.val xs := by
    rw [same, ← here]
    exact List.mem_map_of_mem mem
  exact ⟨here, (follows eq edge).imp_left (fun ⟨h, t⟩ => ⟨UScalar.eq_of_val_eq h, t⟩)⟩

theorem direct_link {a : Arrival} (p : Point im a.plan a.node) (joined : Joined im a.plan.fabric)
    (attached : Ends.attached a.ends a.plan.fabric)
    (path : spray.decode_path_links a.plan.fabric a.ends.src a.ends.dst r = ok (some y))
    (mem : l ∈ decodedLinks y) (source : Route.sourceOf im.links.deref l = a.node.id)
    (forced : Forced a out) : endsOf im l = (.switch a.node.state_slot.val, out) := by
  obtain ⟨here, next⟩ := p.exits joined attached path mem source
  refine Prod.ext here ?_
  rcases forced with ⟨last, rfl⟩ | ⟨ne, j, hops, rfl⟩
  · rcases next with ⟨_, host⟩ | ⟨k, mem, _⟩
    · exact host
    · rw [last] at mem
      unfold candidates at mem
      cases h : model a.plan.fabric <;> simp [h, AdaptiveSpec.nextHops] at mem
  · obtain ⟨k, inside, target⟩ := next.resolve_left (fun h => ne h.1)
    change k ∈ a.hops at inside
    rw [hops, List.mem_singleton] at inside
    exact inside ▸ target

end DispatchProof.AdaptiveArm
