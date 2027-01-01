import Proof.Dispatch.AdaptiveCourse

/-! # The place of a comparison on the path of this packet

The LP index includes the host. A branching switch can only be the
first switch, or the selected aggregation switch for a cross-pod path.
The path may already contain a rank from an edited saved state. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion Start Model

def BranchAt (f : spray.SprayFabric) (e : Ends) (s r : U32) (hop : Nat) : Prop :=
  (hop = 1 ∧ s = e.first ∧ e.first ≠ e.last) ∨
  (hop = 2 ∧ f.kind = .FatTree ∧ e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val ∧
    r.val / f.param_b.val < f.param_b.val ∧
    s.val = f.param_a.val + e.first.val / f.param_b.val * f.param_b.val + r.val / f.param_b.val)

variable {f : spray.SprayFabric} {e : Ends} {s r p : U32} {i j : Nat}
  {im : image.SimulationImage} {n : image.NodeDescriptor} {plan : spray.SprayImage}
  {path : Trip.Path}

theorem BranchAt.fresh (at' : BranchAt f e s 0#u32 i) : Pending f e s 0#u32 i := by
  rcases at' with ⟨rfl, rfl, diff⟩ | ⟨rfl, tree, cross, small, here⟩
  · exact .leaf diff
  · exact .aggregation _ _ _ tree cross small here (by simp)

/-- The higher digit fixes the aggregation switch on a cross-pod path. -/
theorem BranchAt.after {old q : U32} {ep : EndsOf} (before : BranchAt f e q old i)
    (at' : BranchAt f e s r j) (later : i < j) (change : Refined f ep e q old p r i)
    (positive : 0 < f.param_b.val) : Pending f e s r j := by
  rcases at' with ⟨rfl, _⟩ | ⟨rfl, tree, cross, small, here⟩
  · rcases before with ⟨eq, _⟩ | ⟨eq, _⟩ <;> omega
  have one : i = 1 := by rcases before with ⟨eq, _⟩ | ⟨eq, _⟩ <;> omega
  have pending := change.next one tree cross
  cases pending with
  | aggregation _ _ g _ _ _ chosen rank =>
    have digit : r.val / f.param_b.val = g := by rw [rank, Nat.mul_div_cancel _ positive]
    exact .aggregation _ _ _ tree cross small here (by rw [digit, ← rank])

theorem Point.branchAt (h : Point im plan n) (joined : Joined im plan.fabric)
    (ha : Ends.attached e plan.fabric) (decode : spray.decode_path_links plan.fabric e.src e.dst r = ok (some path))
    (seen : n.id.val ∈ Trip.sources im path) (many : 1 < (candidates plan.fabric n.state_slot e.last).length) :
    BranchAt plan.fabric e n.state_slot r (Trip.sources im path |>.idxOf n.id.val) := by
  obtain ⟨xs, eq, _, loc⟩ := sources joined ha decode
  have visited : n.state_slot.val ∈ xs := by
    have here := List.mem_map_of_mem (f := placeAt im) seen
    simpa only [loc, h.here, List.mem_cons, reduceCtorEq, false_or, List.mem_map,
      RailSpec.Node.switch.injEq, exists_eq_right] using here
  have single := (simple h.placing joined ha decode).distinct
  rcases branch_position (wiring h.shape joined.wired) ha eq visited many with
    ⟨same, _, rfl⟩ | ⟨tree, cross, small, here, _, rfl⟩
  · have diff : e.first ≠ e.last := by
      intro equal
      unfold candidates at many
      rw [same, equal] at many
      cases k : model plan.fabric <;> simp [k, AdaptiveSpec.nextHops] at many
    exact .inl ⟨Trip.index_at single (h.index joined ha decode (by rw [loc, same]; rfl)), same, diff⟩
  · exact .inr ⟨Trip.index_at single (h.index joined ha decode (by rw [loc]; rfl)), tree, cross, small, here⟩

/-- An incoming commitment identifies the same hop in the whole course.
    This also works when a later comparison rewrote the suffix. -/
theorem course_index {z : Trip.Path} {id : Nat} {xs : List Nat} {t : Nat}
    (agree : Trip.Matches (Trip.Shares im) (.incoming id) (some path) (some z))
    (course : xs = Trip.sources im z ++ [t]) (onPath : id ∈ Trip.sources im path)
    (distinct : xs.Nodup) : xs.idxOf id = (Trip.sources im path).idxOf id := by
  have atZ : (Trip.sources im z)[(Trip.sources im path).idxOf id]? = some id := by
    have atX : (Trip.sources im path)[(Trip.sources im path).idxOf id]? = some id := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem onPath), List.getElem_idxOf]
    rcases agree with eq | ⟨_, _, _, e₁, e₂, common⟩
    · cases eq; exact atX
    cases e₁; cases e₂
    have same := congrArg (·[(Trip.sources im path).idxOf id]?) common.same.targets
    simp only [Trip.span, List.getElem?_take_of_lt (Nat.lt_succ_self _)] at same
    exact same.symm.trans atX
  apply Trip.index_at distinct
  rw [course, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atZ).1]
  exact atZ

end DispatchProof.AdaptiveArm
