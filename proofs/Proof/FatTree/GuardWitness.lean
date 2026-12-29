import Proof.Endpoints.Guard
import Proof.FatTree.GuardRows
import Proof.Shortest.GuardTrace

/-!
# Kernel witness for the FatTree ECMP LeanGuard bridge (C3)

Witnesses `FatTreeGuard.verifyFabric_fatTree_sound`, `FatTreeGuard.verifyFabric_fatTree_complete`,
`FatTreeGuard.fatTreeFlowHash_iff`, `FatTreeGuard.computeFlowRoutes_fatTree_agrees`, and
`FatTreeGuard.offEdge_unrouted_remainder` on:
1. The committed CI manifest and executor trace
   `lean/fixtures/days/protocols/ecmp_fattree_short_compiled_executor_accept.{manifest.csv,csv}`
   (`seed = 19`, `k = 4`, 16 hosts, 96 links, 7 explicit flows covering same-edge, same-pod,
   and cross-pod paths across distinct aggregation/core switches),
2. Multi-transport flow-hash vectors including the exact RoCE-DCQCN queue pairs from
   `lean/fixtures/days/protocols/ecmp_fattree_dcqcn_compiled_executor_accept.manifest.csv`
   plus a selective line-rate RoCE collective and a TCP Reno set member,
3. A negative perturbed-core check and the recorded C3 LOW unrouted off-edge remainder.
-/

namespace FatTreeGuardWitness

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestGuard FatTreeSpec FatTreeGuard

open private verifyFabric computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

/-- Exact traffic descriptor from `ecmp_fattree_short_compiled_executor_accept.manifest.csv`:
`0;0;1000;bytes;3000;tcp_reno`. -/
def tcpReno3k : TrafficInputs :=
  { initialDelayNs := 0
    intervalNs := 0
    packetSizeBytes := 1000
    termination := .bytes 3000
    kind := .tcpReno }

/-- Exact 16 hosts from `ecmp_fattree_short_compiled_executor_accept.manifest.csv`. -/
def k4Hosts : List HostDecl :=
  (List.range 16).map fun i => ⟨i, i, i % 8, i + 3⟩

/-- Exact 96 directed links (`link_id = sending_lp = 0..95`) from
`ecmp_fattree_short_compiled_executor_accept.manifest.csv`. -/
def k4Links : List LinkDecl :=
  let hostOut : List LinkDecl :=
    (List.range 16).map fun i => ⟨i, .host i, .switch (i % 8), i, i + 19⟩
  let edgeOut : List LinkDecl :=
    (List.range 8).flatMap fun e =>
      let b := 16 + 4 * e
      let pod := e / 2
      [ ⟨b, .switch e, .host e, b, b + 19⟩,
        ⟨b + 1, .switch e, .host (e + 8), b + 1, b + 20⟩,
        ⟨b + 2, .switch e, .switch (8 + 2 * pod), b + 2, b + 21⟩,
        ⟨b + 3, .switch e, .switch (8 + 2 * pod + 1), b + 3, b + 22⟩ ]
  let aggOut : List LinkDecl :=
    (List.range 8).flatMap fun idx =>
      let a := 8 + idx
      let b := 48 + 4 * idx
      let pod := idx / 2
      let g := idx % 2
      [ ⟨b, .switch a, .switch (2 * pod), b, b + 19⟩,
        ⟨b + 1, .switch a, .switch (2 * pod + 1), b + 1, b + 20⟩,
        ⟨b + 2, .switch a, .switch (16 + 2 * g), b + 2, b + 21⟩,
        ⟨b + 3, .switch a, .switch (16 + 2 * g + 1), b + 3, b + 22⟩ ]
  let coreOut : List LinkDecl :=
    (List.range 4).flatMap fun idx =>
      let c := 16 + idx
      let b := 80 + 4 * idx
      let g := idx / 2
      [ ⟨b, .switch c, .switch (8 + g), b, b + 19⟩,
        ⟨b + 1, .switch c, .switch (10 + g), b + 1, b + 20⟩,
        ⟨b + 2, .switch c, .switch (12 + g), b + 2, b + 21⟩,
        ⟨b + 3, .switch c, .switch (14 + g), b + 3, b + 22⟩ ]
  hostOut ++ edgeOut ++ aggOut ++ coreOut

/-- Exact manifest from `lean/fixtures/days/protocols/ecmp_fattree_short_compiled_executor_accept.manifest.csv`. -/
def fatTreeShortManifest : Manifest :=
  { policy := .fatTreeEcmp
    seed := 19
    topology := .fatTree 4
    hosts := k4Hosts
    links := k4Links
    emptyRandomSets := 0
    flows :=
      [ ⟨0, true, 0, 1, .explicit 0 0, some tcpReno3k, 115⟩,
        ⟨1, true, 0, 4, .explicit 0 0, some tcpReno3k, 116⟩,
        ⟨2, true, 0, 8, .explicit 0 0, some tcpReno3k, 117⟩,
        ⟨3, true, 1, 5, .explicit 0 0, some tcpReno3k, 118⟩,
        ⟨4, true, 2, 6, .explicit 0 0, some tcpReno3k, 119⟩,
        ⟨5, true, 3, 7, .explicit 0 0, some tcpReno3k, 120⟩,
        ⟨6, true, 8, 9, .explicit 0 0, some tcpReno3k, 121⟩ ] }

def hopTriples (hs : Array ExpectedHop) : List (Nat × Nat × Nat) :=
  ShortestGuard.hopTriples hs.toList

/-- The committed trace's hops, per flow: forward, then feedback. -/
def shortHops : List (List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :=
  [ ([(0, 0, 18), (18, 18, 49), (49, 49, 20), (20, 20, 1)],
      [(1, 1, 22), (22, 22, 48), (48, 48, 16), (16, 16, 0)]),
    ([(0, 0, 18), (18, 18, 51), (51, 51, 86), (86, 86, 64), (64, 64, 32), (32, 32, 4)],
      [(4, 4, 34), (34, 34, 67), (67, 67, 84), (84, 84, 48), (48, 48, 16), (16, 16, 0)]),
    ([(0, 0, 17), (17, 17, 8)],
      [(8, 8, 16), (16, 16, 0)]),
    ([(1, 1, 22), (22, 22, 50), (50, 50, 82), (82, 82, 65), (65, 65, 36), (36, 36, 5)],
      [(5, 5, 38), (38, 38, 66), (66, 66, 80), (80, 80, 49), (49, 49, 20), (20, 20, 1)]),
    ([(2, 2, 27), (27, 27, 63), (63, 63, 95), (95, 95, 76), (76, 76, 40), (40, 40, 6)],
      [(6, 6, 43), (43, 43, 79), (79, 79, 93), (93, 93, 60), (60, 60, 24), (24, 24, 2)]),
    ([(3, 3, 31), (31, 31, 63), (63, 63, 95), (95, 95, 77), (77, 77, 44), (44, 44, 7)],
      [(7, 7, 47), (47, 47, 79), (79, 79, 93), (93, 93, 61), (61, 61, 28), (28, 28, 3)]),
    ([(8, 8, 18), (18, 18, 49), (49, 49, 21), (21, 21, 9)],
      [(9, 9, 22), (22, 22, 48), (48, 48, 17), (17, 17, 8)]) ]

theorem k4_links_sub : ∀ l ∈ k4Links, fatTreeEdge ⟨4⟩ k4Hosts l.src l.dst := by
  have h : ∀ l ∈ k4Links,
      (∃ h ∈ k4Hosts, (l.src = .host h.hostId ∧ l.dst = .switch h.switchId) ∨
        (l.src = .switch h.switchId ∧ l.dst = .host h.hostId)) ∨
      (∃ p ∈ List.range 4, ∃ i ∈ List.range 2, ∃ g ∈ List.range 2,
        (l.src = .switch ((⟨4⟩ : Tree).edge p i) ∧ l.dst = .switch ((⟨4⟩ : Tree).agg p g)) ∨
        (l.src = .switch ((⟨4⟩ : Tree).agg p g) ∧ l.dst = .switch ((⟨4⟩ : Tree).edge p i))) ∨
      (∃ p ∈ List.range 4, ∃ g ∈ List.range 2, ∃ c ∈ List.range 2,
        (l.src = .switch ((⟨4⟩ : Tree).agg p g) ∧ l.dst = .switch ((⟨4⟩ : Tree).core g c)) ∨
        (l.src = .switch ((⟨4⟩ : Tree).core g c) ∧ l.dst = .switch ((⟨4⟩ : Tree).agg p g))) := by
    decide +kernel
  intro l hl
  rcases h l hl with h | ⟨p, hp, i, hi, g, hg, h⟩ | ⟨p, hp, g, hg, c, hc, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨p, i, g, List.mem_range.mp hp, List.mem_range.mp hi, List.mem_range.mp hg, h⟩)
  · exact Or.inr (Or.inr ⟨p, g, c, List.mem_range.mp hp, List.mem_range.mp hg, List.mem_range.mp hc, h⟩)

theorem k4_links_cover : ∀ u v, fatTreeEdge ⟨4⟩ k4Hosts u v → ∃ l ∈ k4Links, l.src = u ∧ l.dst = v := by
  have hH : ∀ h ∈ k4Hosts,
      (∃ l ∈ k4Links, l.src = .host h.hostId ∧ l.dst = .switch h.switchId) ∧
      ∃ l ∈ k4Links, l.src = .switch h.switchId ∧ l.dst = .host h.hostId := by decide +kernel
  have hE : ∀ p < 4, ∀ i < 2, ∀ g < 2,
      (∃ l ∈ k4Links, l.src = .switch ((⟨4⟩ : Tree).edge p i) ∧ l.dst = .switch ((⟨4⟩ : Tree).agg p g)) ∧
      ∃ l ∈ k4Links, l.src = .switch ((⟨4⟩ : Tree).agg p g) ∧ l.dst = .switch ((⟨4⟩ : Tree).edge p i) := by
    decide +kernel
  have hC : ∀ p < 4, ∀ g < 2, ∀ c < 2,
      (∃ l ∈ k4Links, l.src = .switch ((⟨4⟩ : Tree).agg p g) ∧ l.dst = .switch ((⟨4⟩ : Tree).core g c)) ∧
      ∃ l ∈ k4Links, l.src = .switch ((⟨4⟩ : Tree).core g c) ∧ l.dst = .switch ((⟨4⟩ : Tree).agg p g) := by
    decide +kernel
  rintro u v (⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨p, i, g, hp, hi, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨p, g, c, hp, hg, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · exact (hH h hh).1
  · exact (hH h hh).2
  · exact (hE p hp i hi g hg).1
  · exact (hE p hp i hi g hg).2
  · exact (hC p hp g hg c hc).1
  · exact (hC p hp g hg c hc).2

theorem short_fabric : ∃ fabric, verifyFabric fatTreeShortManifest = .ok fabric ∧
    FabricModel fatTreeShortManifest (fatTreeEdge ⟨4⟩ k4Hosts) fabric := by
  apply verifyFabric_fatTree_complete fatTreeShortManifest 4 rfl rfl
    ⟨by decide, by decide⟩ <;> simp only [fatTreeShortManifest]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have h : ∀ l ∈ k4Links, ∀ h ∈ k4Hosts,
        (match l.src with | .switch _ => true | .host _ => false) = true →
          l.sendingLp ≠ h.hostLp := by decide +kernel
    exact fun l hl sw hs h' hh => h l hl h' hh (by rw [hs])
  · have hb : ∀ l ∈ k4Links, (match l.src with
        | .host hid => decide (hid < 16) | .switch _ => true) = true := by decide +kernel
    have h : ∀ l ∈ k4Links, ∀ hid ∈ List.range 16, l.src = .host hid →
        ∃ h ∈ k4Hosts, h.hostId = hid ∧ h.hostLp = l.sendingLp := by decide +kernel
    intro l hl hid hs
    have := hb l hl
    rw [hs] at this
    exact h l hl hid (List.mem_range.mpr (of_decide_eq_true this)) hs
  · exact k4_links_sub
  · exact k4_links_cover

/-- The manifest's attachment map; the kernel can evaluate it. -/
def attachIn (m : Manifest) (hid : Nat) : Nat := ((hostIn m hid).map (·.switchId)).getD 0

theorem attach_eq {m : Manifest} {Edge : Endpoint → Endpoint → Prop} {fabric : VerifiedFabric}
    (hM : FabricModel m Edge fabric) : attachOf fabric = attachIn m := by
  funext hid
  rw [attachOf, hm_getD_eq, attach_found hM]
  rfl

theorem short_routed : ∀ i (hi : i < fatTreeShortManifest.flows.length),
    fatTreeShortManifest.flows[i].routed = true := by decide

theorem short_admitted {fabric : VerifiedFabric}
    (hModel : FabricModel fatTreeShortManifest (fatTreeEdge ⟨4⟩ k4Hosts) fabric) :
    AdmittedFatTreeFlows fabric fatTreeShortManifest.flows := by
  have hHost : ∀ hid < 16, ∃ sw, fabric.hostAttach.get? hid = some sw := by
    intro hid hLt
    rw [attach_found hModel]
    have h : ∀ hid < 16, ((hostIn fatTreeShortManifest hid).map (·.switchId)).isSome = true := by
      decide +kernel
    exact Option.isSome_iff_exists.mp (h hid hLt)
  intro fl hMem _
  simp only [fatTreeShortManifest, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨hHost _ (by decide), hHost _ (by decide), tcpReno3k, _, rfl, trivial, rfl⟩

theorem short_agrees {fabric : VerifiedFabric} (hV : verifyFabric fatTreeShortManifest = .ok fabric)
    (hModel : FabricModel fatTreeShortManifest (fatTreeEdge ⟨4⟩ k4Hosts) fabric) :
    ∃ routes cache rs,
      computeFlowRoutes fatTreeShortManifest fabric = .ok (routes, cache) ∧
      (⟨4⟩ : Tree).routesFrom (attachOf fabric) 0
        (fatTreeFlowRequests fatTreeShortManifest.seed fatTreeShortManifest.flows) = .ok rs ∧
      rs.length = fatTreeShortManifest.flows.length ∧
      ∀ i (hi : i < fatTreeShortManifest.flows.length),
        let fl := fatTreeShortManifest.flows[i]
        if fl.routed then
          ∃ er, routes.get? i = some er ∧
            ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er
        else routes.get? i = none ∧ rs[i]! = ([], []) :=
  computeFlowRoutes_fatTree_agrees fatTreeShortManifest 4 fabric rfl rfl hV
    ((EndpointGuard.checkFlowSets_iff _ (by decide) (by decide)).mpr
      ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩)
    (short_admitted hModel)
    (by decide)

/-- Positive CI trace witness: `fatTreeShortManifest` passes `verifyFabric` and `computeFlowRoutes`,
and every flow's forward and feedback `(linkId, senderLp, remoteTargetLp)` sequence matches the
committed `ecmp_fattree_short_compiled_executor_accept.csv` trace (same-edge Flow 2, same-pod
Flows 0 & 6, cross-pod Flows 1, 3, 4, 5 across distinct aggregation & core switches). -/
theorem fatTree_short_trace_witness :
    ∃ fabric routes cache,
      verifyFabric fatTreeShortManifest = .ok fabric ∧
      computeFlowRoutes fatTreeShortManifest fabric = .ok (routes, cache) ∧
      ((routes.get? 0).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 18), (18, 18, 49), (49, 49, 20), (20, 20, 1)],
              [(1, 1, 22), (22, 22, 48), (48, 48, 16), (16, 16, 0)]) ∧
      ((routes.get? 1).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 18), (18, 18, 51), (51, 51, 86), (86, 86, 64), (64, 64, 32), (32, 32, 4)],
              [(4, 4, 34), (34, 34, 67), (67, 67, 84), (84, 84, 48), (48, 48, 16), (16, 16, 0)]) ∧
      ((routes.get? 2).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 17), (17, 17, 8)], [(8, 8, 16), (16, 16, 0)]) ∧
      ((routes.get? 3).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(1, 1, 22), (22, 22, 50), (50, 50, 82), (82, 82, 65), (65, 65, 36), (36, 36, 5)],
              [(5, 5, 38), (38, 38, 66), (66, 66, 80), (80, 80, 49), (49, 49, 20), (20, 20, 1)]) ∧
      ((routes.get? 4).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(2, 2, 27), (27, 27, 63), (63, 63, 95), (95, 95, 76), (76, 76, 40), (40, 40, 6)],
              [(6, 6, 43), (43, 43, 79), (79, 79, 93), (93, 93, 60), (60, 60, 24), (24, 24, 2)]) ∧
      ((routes.get? 5).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(3, 3, 31), (31, 31, 63), (63, 63, 95), (95, 95, 77), (77, 77, 44), (44, 44, 7)],
              [(7, 7, 47), (47, 47, 79), (79, 79, 93), (93, 93, 61), (61, 61, 28), (28, 28, 3)]) ∧
      ((routes.get? 6).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(8, 8, 18), (18, 18, 49), (49, 49, 21), (21, 21, 9)],
              [(9, 9, 22), (22, 22, 48), (48, 48, 17), (17, 17, 8)]) := by
  obtain ⟨fabric, hV, hModel⟩ := short_fabric
  obtain ⟨routes, cache, rs, hC, hSpec, _, hFlows⟩ := short_agrees hV hModel
  have hT : (match (⟨4⟩ : Tree).routesFrom (attachIn fatTreeShortManifest) 0
        (fatTreeFlowRequests fatTreeShortManifest.seed fatTreeShortManifest.flows) with
      | .ok rs => decide ((fatTreeShortManifest.flows.zip rs).map (fun x =>
          (trace fatTreeShortManifest x.2.1 x.1.dstHost,
            trace fatTreeShortManifest x.2.2 x.1.srcHost)) =
          shortHops.map fun x => (some x.1, some x.2))
      | .error _ => false) = true := by decide +kernel
  rw [← attach_eq hModel, hSpec] at hT
  have hAt : ∀ i a b, shortHops[i]? = some (a, b) →
      ((routes.get? i).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some (a, b) := fun i a b => traces_found (routes := routes.get?) hModel
    (by decide +kernel) k4_links_sub (fun i hi => by
      have hF := hFlows i hi
      simp only [short_routed i hi, ↓reduceIte] at hF
      obtain ⟨er, hG, _, _, hFwd, hRev⟩ := hF
      exact ⟨er, hG, hFwd, hRev⟩) (of_decide_eq_true hT)
  exact ⟨fabric, routes, cache, hV, hC, hAt 0 _ _ rfl, hAt 1 _ _ rfl, hAt 2 _ _ rfl,
    hAt 3 _ _ rfl, hAt 4 _ _ rfl, hAt 5 _ _ rfl, hAt 6 _ _ rfl⟩

/-- Bridge instantiation on `fatTreeShortManifest`: LeanGuard's verified routes agree with
`FatTreeSpec.Tree.routesFrom` on all 7 flows of the committed CI trace. -/
theorem fatTree_short_bridge_instantiated :
    ∃ fabric routes cache rs,
      verifyFabric fatTreeShortManifest = .ok fabric ∧
      computeFlowRoutes fatTreeShortManifest fabric = .ok (routes, cache) ∧
      (⟨4⟩ : Tree).routesFrom (attachOf fabric) 0
        (fatTreeFlowRequests fatTreeShortManifest.seed fatTreeShortManifest.flows) = .ok rs ∧
      rs.length = 7 ∧
      ∀ i (hi : i < fatTreeShortManifest.flows.length),
        let fl := fatTreeShortManifest.flows[i]
        ∃ er, routes.get? i = some er ∧
          ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er := by
  obtain ⟨fabric, hV, hModel⟩ := short_fabric
  obtain ⟨routes, cache, rs, hC, hSpec, hLen, hFlows⟩ := short_agrees hV hModel
  refine ⟨fabric, routes, cache, rs, hV, hC, hSpec, hLen, fun i hi => ?_⟩
  have hF := hFlows i hi
  simp only [short_routed i hi, ↓reduceIte] at hF
  exact hF

/-- Concrete RoCE queue pairs from
`lean/fixtures/days/protocols/ecmp_fattree_dcqcn_compiled_executor_accept.manifest.csv` (`seed = 51001`)
plus multi-transport / key-variant coverage of `fatTreeFlowHash_iff`. -/
def dcqcnFixtureCtrl : DcqcnInputs :=
  ⟨2000000000, 100000000, 100000000000, 50000000, 100000000, 36028797018963968,
    1000, 4000, 900000, 1, 0, 80, 6⟩

def roceDcqcnFixtureCtrl : DcqcnInputs :=
  ⟨2000000000, 100000000, 100000000000, 50000000, 100000000, 36028797018963968,
    1000, 4000, 900000, 2, 1, 80, 5⟩

theorem fatTree_dcqcn_roce_hash_witness :
    let dcqcnTr : TrafficInputs :=
      ⟨0, 80, 1000, .bytes 4000, .roceDcqcn dcqcnFixtureCtrl 1000000 1 500000 1 64 0 0 .goBackN⟩
    let roceTr : TrafficInputs :=
      ⟨0, 80, 1000, .bytes 4000, .roceDcqcn roceDcqcnFixtureCtrl 1000000 1 50000 1 64 0 0 .goBackN⟩
    let roceSelTr : TrafficInputs :=
      ⟨5, 10, 512, .durationNs 9000, .roceLineRate 4 500 2 100 0 64 4096 1 (.selective 8 3)⟩
    let fDcqcn : FlowDecl := ⟨0, true, 0, 4, .explicit 1 0, some dcqcnTr, 114⟩
    let fRoce : FlowDecl := ⟨4, true, 8, 12, .explicit 3 0, some roceTr, 118⟩
    let fColl : FlowDecl := ⟨5, true, 2, 6, .collectiveStage 8 1 2 3 4 5, some roceSelTr, 119⟩
    let fSet : FlowDecl := ⟨6, true, 0, 5, .setMember 4 2 .switchOffsetHalf 0 1, some tcpReno3k, 120⟩
    (∃ k, specKeyOf fDcqcn dcqcnTr = some k ∧ fatTreeFlowHash 51001 fDcqcn dcqcnTr = .ok (k.hash 51001)) ∧
    (∃ k, specKeyOf fRoce roceTr = some k ∧ fatTreeFlowHash 51001 fRoce roceTr = .ok (k.hash 51001)) ∧
    (∃ k, specKeyOf fColl roceSelTr = some k ∧ fatTreeFlowHash 51001 fColl roceSelTr = .ok (k.hash 51001)) ∧
    (∃ k, specKeyOf fSet tcpReno3k = some k ∧ fatTreeFlowHash 51001 fSet tcpReno3k = .ok (k.hash 51001)) := by
  intro dcqcnTr roceTr roceSelTr fDcqcn fRoce fColl fSet
  have h1 : ValidTrafficBits dcqcnTr := ⟨Or.inl rfl, Or.inr rfl, fun h => absurd rfl h⟩
  have h2 : ValidTrafficBits roceTr := ⟨Or.inr rfl, Or.inr rfl, fun h => absurd rfl h⟩
  have h3 : ValidTrafficBits roceSelTr := ⟨Or.inl rfl, fun _ => Or.inr rfl⟩
  exact ⟨⟨_, rfl, (fatTreeFlowHash_iff 51001 fDcqcn dcqcnTr h1 _).mpr ⟨_, rfl, rfl⟩⟩,
    ⟨_, rfl, (fatTreeFlowHash_iff 51001 fRoce roceTr h2 _).mpr ⟨_, rfl, rfl⟩⟩,
    ⟨_, rfl, (fatTreeFlowHash_iff 51001 fColl roceSelTr h3 _).mpr ⟨_, rfl, rfl⟩⟩,
    ⟨_, rfl, (fatTreeFlowHash_iff 51001 fSet tcpReno3k trivial _).mpr ⟨_, rfl, rfl⟩⟩⟩

/-- Negative perturbed-core check: Flow 1 (`H:0 -> H:4`, cross-pod) selects core `S:17` (`link 51 -> 86`);
routing it across core `S:16` (`link 50 -> 82`) disagrees with the verified `ExpectedFlowRoutes`. -/
theorem fatTree_short_perturbed_core_rejected :
    ∃ fabric routes cache,
      verifyFabric fatTreeShortManifest = .ok fabric ∧
      computeFlowRoutes fatTreeShortManifest fabric = .ok (routes, cache) ∧
      ((routes.get? 1).map fun r => hopTriples r.forwardHops) ≠
        some [(0, 0, 18), (18, 18, 50), (50, 50, 82), (82, 82, 64), (64, 64, 32), (32, 32, 4)] := by
  obtain ⟨fabric, routes, cache, hV, hC, _, hF1, _⟩ := fatTree_short_trace_witness
  refine ⟨fabric, routes, cache, hV, hC, ?_⟩
  intro hEq
  cases hG : routes.get? 1 with
  | none => rw [hG] at hF1; cases hF1
  | some r =>
    rw [hG] at hF1 hEq
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hF1 hEq
    rw [hF1.1] at hEq
    cases hEq

/-- Recorded C3 LOW remainder: unrouted off-edge host accepted by spec, rejected by `verifyFabric`. -/
theorem fatTree_offEdge_remainder_witness :
    (⟨2⟩ : Tree).routesFrom (fun _ => 2) 0 [] = .ok [] ∧
    (verifyFabric offEdgeUnroutedManifest).isOk = false :=
  offEdge_unrouted_remainder

/-! ## The rows of a committed log -/

/-- The `tx_start` rows of `ecmp_fattree_short_1ns_prefix_executor_accept.csv`, whose manifest is
`fatTreeShortManifest`. -/
def shortPrefixStarts : List TxStartRow :=
  [ startRow 2 0 4 0 0 18 0 0 "tcp_data" 1000 80 7 580 8,
    startRow 3 0 2 1 1 22 1 3 "tcp_data" 1000 80 3 580 4,
    startRow 4 0 2 2 2 27 2 4 "tcp_data" 1000 80 3 580 4,
    startRow 5 0 2 3 3 31 3 5 "tcp_data" 1000 80 3 580 4,
    startRow 6 0 2 8 8 18 8 6 "tcp_data" 1000 80 3 580 4 ]

private def check (xs : List TxStartRow) : Bool :=
  match (⟨4⟩ : Tree).routesFrom (attachIn fatTreeShortManifest) 0
      (fatTreeFlowRequests fatTreeShortManifest.seed fatTreeShortManifest.flows) with
  | .ok rs => decide (Follows fatTreeShortManifest rs xs)
  | .error _ => false

/-- The bridge at the committed manifest. Every other hypothesis is discharged here. -/
private theorem short_checker : ∃ rs : SpecRoutes,
    (⟨4⟩ : Tree).routesFrom (attachIn fatTreeShortManifest) 0
      (fatTreeFlowRequests fatTreeShortManifest.seed fatTreeShortManifest.flows) = .ok rs ∧ ∀ records,
    (checkRows fatTreeShortManifest records = .ok () ↔ Accepted fatTreeShortManifest rs records) ∧
      check (startsOf records) = decide (Follows fatTreeShortManifest rs (startsOf records)) := by
  obtain ⟨fabric, hV, hModel⟩ := short_fabric
  obtain ⟨rs, hSpec, h, _⟩ := checker_fatTree_iff fatTreeShortManifest 4 fabric rfl rfl hV
    ((EndpointGuard.checkFlowSets_iff _ (by decide) (by decide)).mpr
      ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩) (short_admitted hModel) (by decide) (by decide)
  rw [attach_eq hModel] at hSpec
  exact ⟨rs, hSpec, fun records => ⟨h records, by unfold check; rw [hSpec]⟩⟩

/-- The committed log's start rows satisfy the route condition, so LeanGuard accepts a log with
these start rows exactly when its remaining checks do. -/
theorem short_rows_follow (records : List EventRecord) (hS : startsOf records = shortPrefixStarts) :
    ∃ rs, (⟨4⟩ : Tree).routesFrom (attachIn fatTreeShortManifest) 0
        (fatTreeFlowRequests fatTreeShortManifest.seed fatTreeShortManifest.flows) = .ok rs ∧
      (checkRows fatTreeShortManifest records = .ok () ↔
        ∃ s, summariesOf records = [s] ∧ settle records s (lengthsOf rs) = .ok ()) := by
  obtain ⟨rs, hSpec, h⟩ := short_checker
  obtain ⟨hIff, hC⟩ := h records
  refine ⟨rs, hSpec, hIff.trans (and_iff_right (of_decide_eq_true (hC.symm.trans ?_)))⟩
  rw [hS]
  decide +kernel

/-- Send flow 3's packet to its edge switch's other uplink, LP 23 instead of LP 22. No log with
these start rows is accepted. -/
theorem short_other_uplink_rejected (records : List EventRecord)
    (hS : startsOf records = shortPrefixStarts.map fun r =>
      if r.flow = 3 then { r with remoteTargetLp := 23 } else r) :
    checkRows fatTreeShortManifest records ≠ .ok () := by
  obtain ⟨rs, _, h⟩ := short_checker
  obtain ⟨hIff, hC⟩ := h records
  intro hOk
  have : check (startsOf records) = false := by rw [hS]; decide +kernel
  exact of_decide_eq_false (hC.symm.trans this) (hIff.mp hOk).1

end FatTreeGuardWitness
