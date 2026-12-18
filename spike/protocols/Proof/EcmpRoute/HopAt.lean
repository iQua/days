import Proof.EcmpRoute.Certificate

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute.scenario.ids RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private VerifiedFabric VerifiedFabric.hostLp ExpectedHop ExpectedHop.linkId
  ExpectedHop.senderLp ExpectedHop.remoteTargetLp materializeHops from LeanGuard.Days.EcmpEventLog

def HopAt (route : Route) (hops : _root_.Array ExpectedHop) (links : List LinkDecl)
    (dst i : Nat) (hi : i < links.length) : Prop :=
  ∃ id hop, route.val[i]? = some id ∧ hops[i]? = some hop ∧
    id.val = links[i].linkId ∧ ExpectedHop.linkId hop = id.val ∧
    ExpectedHop.senderLp hop = links[i].sendingLp ∧
    ExpectedHop.remoteTargetLp hop =
      if h : i + 1 < links.length then links[i + 1].sendingLp else dst

theorem rendered_at (route : Route) (links : List LinkDecl) (dst : Nat)
    (ids : route.val.map UScalar.val = links.map LinkDecl.linkId) (i : Nat) (hi : i < links.length) :
    HopAt route ((List.range links.length).map (renderedHop links.toArray dst)).toArray
      links dst i hi := by
  have bound : route.val.length = links.length := by
    simpa using congrArg List.length ids
  have hr : i < route.val.length := by rwa [bound]
  have same : route.val[i].val = links[i].linkId := by
    simpa [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hi] using
      congrArg (fun xs => xs[i]?) ids
  refine ⟨route.val[i], renderedHop links.toArray dst i, List.getElem?_eq_getElem hr, ?_,
    same, ?_, ?_, ?_⟩
  · rw [Array.getElem?_eq_getElem (by simp [hi])]
    simp
  all_goals simp [renderedHop, hi, same]

/-- Every Rust link ID names exactly the expected hop. Each hop's remote
    target is the next sender, except on the final hop to the host. -/
theorem checked_hops (src dst : U64) (s : Slice U32) (ids : StableIds) (f : VerifiedFabric)
    (nonempty : s.val ≠ []) (room : s.val.length < Usize.max)
    (unique : UniqueKeys ids) (target : HostEntry ids f dst)
    (entries : LinkEntries ids f (pathEdges src dst s.val)) :
    ∃ route hops links terminal, image_route src dst s ids = ok route ∧
      ids.node (.Host dst) = ok terminal ∧
      materializeHops f src.val dst.val (switchIds s.val) = .ok hops ∧
      (pathEdges src dst s.val).mapM (declaredLink f) = some links ∧
      links.length = s.val.length + 1 ∧ hops.size = links.length ∧ route.val.length = links.length ∧
      ∀ i (hi : i < links.length), HopAt route hops links terminal.val i hi := by
  obtain ⟨route, hops, run, accepted, fields⟩ := checked_path src dst s ids f nonempty room unique target entries
  obtain ⟨terminal, dest, host⟩ := host_entry ids f dst unique target
  obtain ⟨_, links, read⟩ := aligned_of_entries ids f _ unique entries
  have size := (map_length _ (declaredLink f) links read).trans (path_length src dst s.val)
  refine ⟨route, hops, links, terminal, run, dest, accepted, read, size, ?_⟩
  have rendered := materialize f src.val dst.val (switchIds s.val) terminal.val host
  unfold pathEdges at read
  simp only [accepted, read, Except.toOption, Option.map_some, Option.some.injEq] at rendered
  subst hops
  have matchIds : route.val.map UScalar.val = links.map LinkDecl.linkId :=
    fields.trans (by simpa [routeIds] using render_ids links.toArray terminal.val)
  exact ⟨by simp, by simpa using congrArg List.length matchIds, rendered_at route links terminal.val matchIds⟩

end EcmpRouteProof
