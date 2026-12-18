import Proof.EcmpRoute.Hops

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute.scenario.ids RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private VerifiedFabric VerifiedFabric.hostLp ExpectedHop materializeHops materializeHops.pairs
  from LeanGuard.Days.EcmpEventLog

/-- Local correspondence on directed pairs actually queried. Neither
    unused links nor the reverse path need to agree for one direction. -/
def Aligned (ids : StableIds) (f : VerifiedFabric) (edges : List Edge) : Prop :=
  ∀ e ∈ edges, (lookup ids.links e).map UScalar.val = (declaredLink f e).map LinkDecl.linkId

theorem aligned_links (ids : StableIds) (f : VerifiedFabric) (edges : List Edge)
    (same : Aligned ids f edges) :
    (imageLinks ids edges).map (List.map UScalar.val) =
      (edges.mapM (declaredLink f)).map (List.map LinkDecl.linkId) := by
  unfold imageLinks
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    have first := same e List.mem_cons_self
    have rest := ih (fun a mem => same a (List.mem_cons_of_mem e mem))
    rw [List.mapM_cons, List.mapM_cons]
    cases left : lookup ids.links e <;> cases right : declaredLink f e <;>
      simp [left, right] at first
    · rfl
    · cases a : edges.mapM (lookup ids.links) <;> cases b : edges.mapM (declaredLink f) <;>
        simp [a, b] at rest <;> simp [first, rest]

/-- The entire Rust path conversion agrees with the actual route ID
    projection in LeanGuard. With a missing edge LeanGuard signals an
    error and the stable-ID table lookup in Rust panics. -/
theorem route_refines (src dst : U64) (s : Slice U32) (ids : StableIds) (f : VerifiedFabric)
    (nonempty : s.val ≠ []) (room : s.val.length < Usize.max)
    (present : ∃ lp, (VerifiedFabric.hostLp f).get? dst.val = some lp)
    (same : Aligned ids f (pathEdges src dst s.val)) :
    match materializeHops f src.val dst.val (switchIds s.val) with
    | .ok hops => ∃ route, image_route src dst s ids = ok route ∧
        route.val.map UScalar.val = routeIds hops
    | .error _ => image_route src dst s ids = fail .panic := by
  obtain ⟨lp, dest⟩ := present
  have comparison := (aligned_links _ _ _ same).trans
    (materialized_ids f src.val dst.val (switchIds s.val) lp dest).symm
  have run := image_refines src dst s ids nonempty room
  cases val : imageLinks ids (pathEdges src dst s.val) <;>
    cases checked : materializeHops f src.val dst.val (switchIds s.val) <;>
    simp [val, checked, Except.toOption] at comparison
  · simpa [val, Encodes] using run
  · simp only [val, Encodes] at run
    obtain ⟨out, rust, eq⟩ := run
    exact ⟨out, rust, eq ▸ comparison⟩

private theorem successful_bind {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (success : (x >>= f) = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | ok z => exact ⟨z, rfl, success⟩
  | error msg => contradiction

/-- A successful reference materialization supplies the destination
    lookup premise for the route comparison. -/
theorem route_materialized (src dst : U64) (s : Slice U32) (ids : StableIds) (f : VerifiedFabric)
    (nonempty : s.val ≠ []) (room : s.val.length < Usize.max)
    (same : Aligned ids f (pathEdges src dst s.val)) (hops : _root_.Array ExpectedHop)
    (accepted : materializeHops f src.val dst.val (switchIds s.val) = .ok hops) :
    ∃ route, image_route src dst s ids = ok route ∧
      route.val.map UScalar.val = routeIds hops := by
  have present : ∃ lp, (VerifiedFabric.hostLp f).get? dst.val = some lp := by
    unfold materializeHops at accepted
    obtain ⟨links, _, next⟩ := successful_bind accepted
    cases dest : (VerifiedFabric.hostLp f).get? dst.val with
    | some lp => exact ⟨lp, rfl⟩
    | none => simp only [dest] at next; contradiction
  have bridge := route_refines src dst s ids f nonempty room present same
  rw [accepted] at bridge
  exact bridge

end EcmpRouteProof
