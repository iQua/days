import Proof.Dispatch.AdaptivePath

/-! # A successful rank write extends the committed LP prefix -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion Start Model
open SprayProof (decodedLinks)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {n : image.NodeDescriptor}
  {e : Ends} {r r' p : U32} {x y z : Trip.Path} {i : Nat}

theorem incoming {target : Nat} (agree : Trip.Matches (Trip.Shares im) (.incoming target) (some x) (some z))
    (seen : target ∈ Trip.sources im z) : target ∈ Trip.sources im x := by
  rcases agree with eq | ⟨_, _, _, eq, eq', common⟩
  · cases eq; exact seen
  cases eq; cases eq'
  have inY : target ∈ (Trip.sources im z).take (Trip.span im z (.incoming target) + 1) := by
    have inside := List.idxOf_lt_length_of_mem seen
    simp only [Trip.span]
    apply List.mem_of_getElem? (i := (Trip.sources im z).idxOf target)
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_eq_getElem inside, List.getElem_idxOf]
  rw [← common.length, ← common.same.targets] at inY
  exact List.mem_of_mem_take inY

private theorem together (h : Point im plan n) (joined : Joined im plan.fabric)
    (ha : Ends.attached e plan.fabric) (left : spray.decode_path_links plan.fabric e.src e.dst r = ok (some x))
    (right : spray.decode_path_links plan.fabric e.src e.dst r' = ok (some y))
    (paths : Prefix plan.fabric e n.state_slot r p r' i) :
    0 < i ∧ (Trip.sources im x)[i]? = some n.id.val ∧ (Trip.sources im y)[i]? = some n.id.val := by
  obtain ⟨_, old, _, loc⟩ := sources joined ha left
  obtain ⟨_, new, _, loc'⟩ := sources joined ha right
  cases paths with
  | leaf a b =>
    cases old.symm.trans a
    cases new.symm.trans b
    exact ⟨by decide, h.index joined ha left (by rw [loc]; rfl), h.index joined ha right (by rw [loc']; rfl)⟩
  | agg a b =>
    cases old.symm.trans a
    cases new.symm.trans b
    exact ⟨by decide, h.index joined ha left (by rw [loc]; rfl), h.index joined ha right (by rw [loc']; rfl)⟩

private theorem targets (links : (decodedLinks y).take i = (decodedLinks x).take i)
    (left : (Trip.sources im x)[i]? = some n.id.val) (right : (Trip.sources im y)[i]? = some n.id.val) :
    Trip.Prefix im x y i := by
  obtain ⟨lx, ex⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨ly, ey⟩ := List.getElem?_eq_some_iff.mp right
  refine ⟨links.symm, ?_⟩
  rw [List.take_succ_eq_append_getElem lx, List.take_succ_eq_append_getElem ly, ex, ey]
  simp only [Trip.sources, ← List.map_take, links]

theorem Point.revise (h : Point im plan n) (joined : Joined im plan.fabric) (ha : Ends.attached e plan.fabric)
    (run : spray.decode_path_links plan.fabric e.src e.dst r = ok (some x))
    (seen : n.id.val ∈ Trip.sources im x)
    (many : 1 < (candidates plan.fabric n.state_slot e.last).length)
    (mem : p.val ∈ candidates plan.fabric n.state_slot e.last)
    (wrote : adaptive.refine plan.fabric n.state_slot e.last r p = ok r') :
    ∃ y hop l, spray.decode_path_links plan.fabric e.src e.dst r' = ok (some y) ∧
      adaptive.uplink plan.fabric n.state_slot p = ok (some l) ∧
      endsOf im l = (.switch n.state_slot.val, .switch p.val) ∧ (decodedLinks y)[hop]? = some l ∧
      Trip.Simple im x ∧ Trip.Simple im y ∧ Trip.Prefix im x y hop ∧ 0 < hop ∧
      (Trip.sources im x)[hop]? = some n.id.val := by
  obtain ⟨xs, eq, _, loc⟩ := sources joined ha run
  have visited : n.state_slot.val ∈ xs := by
    have here := List.mem_map_of_mem (f := placeAt im) seen
    simpa only [loc, h.here, List.mem_cons, reduceCtorEq, false_or, List.mem_map,
      RailSpec.Node.switch.injEq, exists_eq_right] using here
  have w := wiring h.shape joined.wired
  obtain ⟨_, hop, refined, paths⟩ := visit w ha eq visited many mem
  cases Completion.same (wrote.symm.trans refined)
  obtain ⟨_, y, l, left, right, up, cable, leg, links⟩ := links_of_prefix w ha many mem paths
  cases Completion.same (run.symm.trans left)
  obtain ⟨positive, atX, atY⟩ := together h joined ha run right paths
  exact ⟨y, hop, l, right, up, physical cable, leg, simple h.placing joined ha run,
    simple h.placing joined ha right, targets links atX atY, positive, atX⟩

end DispatchProof.AdaptiveArm
