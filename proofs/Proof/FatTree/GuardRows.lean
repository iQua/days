import Proof.FatTree.Guard
import Proof.Shortest.GuardColumns

/-!
# The row comparison on fat trees

`checker_fatTree_iff` states when LeanGuard accepts a run under the fat-tree policy. `checkRows`
accepts a log when every start row follows the specification's route and the checks that do not
concern routes hold. `checkRoutes` accepts the flow table when every row lists that route.
-/

namespace FatTreeGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestGuard FatTreeSpec

open private verifyFabric computeReverseDistances computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

open private ft_routed_step FtCacheInv fatTreeEdge_symm ftEdge_to_host from Proof.FatTree.Guard

/-- The checker hands on exact distances and no route for an undeclared flow. -/
theorem computeFlowRoutes_fatTree_rest (m : Manifest) (k : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .fatTreeEcmp) (hTopo : m.topology = .fatTree k)
    (hVer : verifyFabric m = .ok fabric) (hFlowSets : checkFlowSets m = .ok ())
    (hAdm : AdmittedFatTreeFlows fabric m.flows)
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i)
    {routes : Std.HashMap Nat ExpectedFlowRoutes}
    {cache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)}
    (h : computeFlowRoutes m fabric = .ok (routes, cache)) :
    Exact fabric cache ∧ ∀ i ≥ m.flows.length, routes.get? i = none := by
  obtain ⟨hV, hEdgeAll, hModel, _⟩ := verifyFabric_fatTree_sound m k fabric hPol hTopo hVer
  obtain ⟨step, post, hEq, h1, h2, h3⟩ := ft_routed_step m k fabric hPol hTopo hV hEdgeAll hModel
    hFlowSets
  rw [hEq, bind_ok_iff] at h
  obtain ⟨out, hL, hP⟩ := h
  have hInv := flow_loop (step := step) (fun i s => s.2.2.2.1 = ∅ ∧ s.2.2.2.2 = i ∧
      FtCacheInv fabric s.2.1 ∧ ∀ k ≥ i, s.1.get? k = none) m.flows 0 _ out (by
    rintro fl hIn i ⟨r, c, o, b, e⟩ t hId ⟨hB, hI, hC, hN⟩ hS
    dsimp only at hB hI hC hN
    subst hB hI
    cases hR : fl.routed with
    | false =>
      rw [h1 fl r c o _ _ hId hR] at hS
      cases hS
      exact ⟨_, rfl, rfl, rfl, hC, fun k hk => hN k (Nat.le_of_succ_le hk)⟩
    | true =>
      obtain ⟨hs, hd, tr, key, hTr, hBits, hKey⟩ := hAdm fl hIn hR
      obtain ⟨_, er, c', _, hS', hC', _⟩ := h2 fl r c o _ tr key hId hR hTr hBits hKey hs hd hC
      rw [hS'] at hS
      cases hS
      refine ⟨_, rfl, rfl, rfl, hC', fun k hk => ?_⟩
      dsimp only
      rw [hm_get?_insert, beq_false_of_ne (Nat.ne_of_lt hk)]
      exact hN k (Nat.le_of_succ_le hk))
    (fun j hj => by rw [hContig j hj, Nat.zero_add])
    ⟨rfl, rfl, fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h,
      fun _ _ => by simp [Std.HashMap.get?_eq_getElem?]⟩ hL
  rw [h3 out hInv.1] at hP
  cases hP
  exact ⟨hInv.2.2.1, by simpa using hInv.2.2.2⟩

/-- A route's length is the distance between its hosts. -/
theorem route_dist {m : Manifest} {t : Tree} {fabric : VerifiedFabric} (hV : FatTreeValid t)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves) {hS hD : HostDecl} (hhS : hS ∈ m.hosts)
    (hhD : hD ∈ m.hosts) (hNe : hS.hostId ≠ hD.hostId) {h : Nat} {path : List Nat}
    (hP : t.route hS.switchId hD.switchId h = some path) :
    path ≠ [] ∧ MinDist (fatTreeEdge t m.hosts) (.host hS.hostId) (.host hD.hostId) (path.length + 1) ∧
      MinDist (fatTreeEdge t m.hosts) (.host hD.hostId) (.host hS.hostId) (path.length + 1) := by
  have hUp : ∀ a ∈ m.hosts, ∀ x, fatTreeEdge t m.hosts (.host a.hostId) x ↔ x = .switch a.switchId :=
    fun a ha x => ⟨fun h => (ftEdge_to_host hModel.hosts_nodup ha x).mp (fatTreeEdge_symm h),
      fun h => fatTreeEdge_symm ((ftEdge_to_host hModel.hosts_nodup ha x).mpr h)⟩
  -- The distance between two edge switches' hosts does not depend on the direction.
  have hDist : ∀ a ∈ m.hosts, ∀ b ∈ m.hosts, a.hostId ≠ b.hostId →
      MinDist (fatTreeEdge t m.hosts) (.host a.hostId) (.host b.hostId)
        ((if a.switchId = b.switchId then 1
          else if t.pod a.switchId = t.pod b.switchId then 3 else 5) + 1) := by
    intro a ha b hb hab
    refine minDist_host (hUp a ha) hab ?_
    by_cases h1 : a.switchId = b.switchId
    · rw [ite_eq_left h1, h1]
      exact ft_minDist_dstEdge hV hModel.hosts_nodup hEdgeAll hb
    · rw [ite_eq_right h1]
      by_cases h2 : t.pod a.switchId = t.pod b.switchId
      · rw [ite_eq_left h2]
        exact ft_minDist_samePodEdge hV hModel.hosts_nodup hEdgeAll hb (hEdgeAll a ha) h2 h1
      · rw [ite_eq_right h2]
        exact ft_minDist_otherPodEdge hV hModel.hosts_nodup hEdgeAll hb (hEdgeAll a ha) h2
  have hF := hDist hS hhS hD hhD hNe
  have hB := hDist hD hhD hS hhS (Ne.symm hNe)
  unfold Tree.route at hP
  rw [ite_eq_left ⟨hEdgeAll hS hhS, hEdgeAll hD hhD⟩, Option.some.injEq] at hP
  by_cases h1 : hS.switchId = hD.switchId
  · rw [ite_eq_left h1] at hP hF
    rw [ite_eq_left h1.symm] at hB
    subst hP
    exact ⟨List.cons_ne_nil _ _, hF, hB⟩
  · rw [ite_eq_right h1] at hP hF
    rw [ite_eq_right (Ne.symm h1)] at hB
    by_cases h2 : t.pod hS.switchId = t.pod hD.switchId
    · simp only [h2, ↓reduceIte] at hP hF hB
      subst hP
      exact ⟨List.cons_ne_nil _ _, hF, hB⟩
    · simp only [h2, Ne.symm h2, ↓reduceIte] at hP hF hB
      subst hP
      exact ⟨List.cons_ne_nil _ _, hF, hB⟩

/-- The links of flow `i` run along a route between its hosts' switches, and back. -/
theorem routesFrom_at (t : Tree) (attach : Nat → Nat) :
    ∀ (reqs : List (Option (Nat × Nat × Nat))) (n : Nat) (rs : SpecRoutes),
      t.routesFrom attach n reqs = .ok rs → ∀ (i a b h : Nat), reqs[i]? = some (some (a, b, h)) →
        ∃ path, t.route (attach a) (attach b) h = some path ∧
          rs[i]! = (RailSpec.links a b path, RailSpec.links b a path.reverse)
  | [], _, _, _, _, _, _, _, hi => by cases hi
  | none :: reqs, n, rs, h, i, a, b, w, hi => by
    rw [Tree.routesFrom] at h
    cases hr : t.routesFrom attach (n + 1) reqs with
    | error _ => rw [hr] at h; cases h
    | ok rs' =>
      rw [hr] at h
      cases h
      cases i with
      | zero => cases hi
      | succ i => exact routesFrom_at t attach reqs _ rs' hr i a b w hi
  | some (a', b', w') :: reqs, n, rs, h, i, a, b, w, hi => by
    rw [Tree.routesFrom] at h
    cases hp : t.route (attach a') (attach b') w' with
    | none => rw [hp] at h; cases h
    | some path =>
      cases hr : t.routesFrom attach (n + 1) reqs with
      | error _ => rw [hp, hr] at h; cases h
      | ok rs' =>
        rw [hp, hr] at h
        cases h
        cases i with
        | zero => cases hi; exact ⟨path, hp, rfl⟩
        | succ i => exact routesFrom_at t attach reqs _ rs' hr i a b w hi

/-- On a verified fat-tree manifest, LeanGuard accepts a log exactly when every start row follows the
specification's route, given the checks in `Accepted` that do not concern routes. It accepts a run's
flow and link tables exactly when every flow row lists that route and the link table joins. Routed
flows join different hosts, as in every scenario that Days compiles. -/
theorem checker_fatTree_iff (m : Manifest) (k : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .fatTreeEcmp) (hTopo : m.topology = .fatTree k)
    (hVer : verifyFabric m = .ok fabric) (hFlowSets : checkFlowSets m = .ok ())
    (hAdm : AdmittedFatTreeFlows fabric m.flows)
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i)
    (hApart : ∀ fl ∈ m.flows, fl.routed = true → fl.srcHost ≠ fl.dstHost) :
    ∃ rs, (⟨k⟩ : Tree).routesFrom (attachOf fabric) 0 (fatTreeFlowRequests m.seed m.flows) = .ok rs ∧
      (∀ records, checkRows m records = .ok () ↔ Accepted m rs records) ∧
      ∀ csv rawFlows rawLinks seed net, parseManifestCsv csv = .ok m →
        (checkRoutes csv rawFlows rawLinks seed = .ok net ↔
          m.seed = seed ∧ Joined m fabric rs rawFlows rawLinks net) := by
  obtain ⟨hV, hEdgeAll, hModel, _⟩ := verifyFabric_fatTree_sound m k fabric hPol hTopo hVer
  obtain ⟨routes, cache, rs, hC, hSpec, hSize, hEach⟩ := computeFlowRoutes_fatTree_agrees m k fabric
    hPol hTopo hVer hFlowSets hAdm hContig
  obtain ⟨hExact, hOut⟩ := computeFlowRoutes_fatTree_rest m k fabric hPol hTopo hVer hFlowSets hAdm
    hContig hC
  refine ⟨rs, hSpec, checkRows_iff_spec hVer hModel hC hExact ⟨hSize, hOut, hEach⟩ ?_,
    fun _ _ _ _ net hP => checkRoutes_iff_spec hP hVer hModel hC ⟨hSize, hOut, hEach⟩ hContig net⟩
  intro i hi hR
  have hIn := List.getElem_mem hi
  obtain ⟨⟨sSw, hs⟩, ⟨dSw, hd⟩, tr, key, hTr, _, hKey⟩ := hAdm _ hIn hR
  obtain ⟨path, hP, hEq⟩ := routesFrom_at _ _ _ _ rs hSpec i m.flows[i].srcHost m.flows[i].dstHost
    (key.hash m.seed) (by
      unfold fatTreeFlowRequests
      rw [List.getElem?_map, List.getElem?_eq_getElem hi]
      simp only [Option.map_some, hR, ↓reduceIte, hTr, hKey])
  obtain ⟨hS, hhS, hSId, hSSw⟩ := (hModel.hostAttach_iff _ sSw).mp hs
  obtain ⟨hD, hhD, hDId, hDSw⟩ := (hModel.hostAttach_iff _ dSw).mp hd
  have hAt : ∀ {x y}, fabric.hostAttach.get? x = some y → attachOf fabric x = y := by
    intro x y h; unfold attachOf; rw [hm_getD_eq, h]; rfl
  rw [hAt hs, hAt hd, ← hSSw, ← hDSw] at hP
  have hNe := hApart _ hIn hR
  rw [← hSId, ← hDId] at hNe
  obtain ⟨h0, h1, h2⟩ := route_dist hV hModel hEdgeAll hhS hhD hNe hP
  rw [hSId, hDId] at h1 h2
  refine ⟨path, path.reverse, h0, by simpa using h0, hEq, h1, by rw [List.length_reverse]; exact h2,
    ⟨hS.switchId, Or.inl ⟨hS, hhS, Or.inl ⟨by rw [hSId], rfl⟩⟩⟩,
    ⟨hD.switchId, Or.inl ⟨hD, hhD, Or.inl ⟨by rw [hDId], rfl⟩⟩⟩⟩

end FatTreeGuard
