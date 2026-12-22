import Proof.Shortest.GuardRoute
import Proof.Shortest.GuardColumns

/-!
# The row comparison under shortest-path routing

`checker_shortestPath_iff` states when LeanGuard accepts a run under the shortest-path policy. There
is one shortest switch path per flow such that `checkRows` accepts a log exactly when every start
row follows its flow's path and the checks that do not concern routes hold. `checkRoutes` accepts the
flow table exactly when every row lists that path's links.
-/

namespace ShortestGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestSpec

open private verifyFabric computeReverseDistances computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

variable {m : Manifest} {count : Nat}

/-- The links of every routed flow along its switch path, and back. -/
def routesAlong (flows : List FlowDecl) (paths : List (List Nat)) : SpecRoutes :=
  (flows.zip paths).map fun x =>
    if x.1.routed then
      (RailSpec.links x.1.srcHost x.1.dstHost x.2, RailSpec.links x.1.dstHost x.1.srcHost x.2.reverse)
    else ([], [])

private theorem edge_lt (hU : UntaggedSwitchLinks m count) {a b : Nat} (h : (graphOf m count).Edge a b) :
    a < count ∧ b < count := by
  have hIn : ∀ x y, (x, y) ∈ (graphOf m count).links → x < count ∧ y < count := by
    intro x y hxy
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp hxy
    have := hU l hl
    cases hs : l.src <;> cases hd : l.dst <;> rw [hs, hd] at he this <;> cases he
    exact this
  rcases h with h | h
  · exact hIn a b h
  · exact (hIn b a h).symm

private theorem walk_reach {a b : Nat} {path : List Nat} (h : Walk (graphOf m count) a b path) :
    ∀ {d : Nat}, shortestEdge m count (.switch b) (.host d) →
      Reach (shortestEdge m count) (.switch a) (.host d) path.length := by
  induction h with
  | single _ => exact fun hE => .step hE .refl
  | step _ hE _ ih => exact fun hD => .step (Or.inr ⟨_, _, rfl, rfl, hE⟩) (ih hD)

/-- Every way from a switch to a host is at least as long as some walk between switches. -/
private theorem reach_walk (hNd : (m.hosts.map (·.hostId)).Nodup) (hU : UntaggedSwitchLinks m count)
    {hD : HostDecl} (hhD : hD ∈ m.hosts) : ∀ (k a : Nat), a < count →
      Reach (shortestEdge m count) (.switch a) (.host hD.hostId) k →
      ∃ path, Walk (graphOf m count) a hD.switchId path ∧ path.length ≤ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha h
    cases h with
    | step hE hR =>
      rename_i v n
      rcases hE with ⟨x, hx, ⟨h1, _⟩ | ⟨h1, rfl⟩⟩ | ⟨b, c, h1, rfl, hE⟩
      · cases h1
      · cases h1
        generalize hu : Endpoint.host x.hostId = u at hR
        cases hR with
        | refl =>
          injection hu with hu
          cases nodup_map_inj hNd hx hhD hu
          exact ⟨_, .single ha, Nat.le_refl _⟩
        | step hE' hR' =>
          cases hu
          rcases hE' with ⟨y, hy, ⟨h2, rfl⟩ | ⟨h2, _⟩⟩ | ⟨_, _, h2, _⟩
          · injection h2 with h2
            cases nodup_map_inj hNd hx hy h2
            obtain ⟨p, hp, hl⟩ := ih _ (by omega) _ ha hR'
            exact ⟨p, hp, by omega⟩
          · cases h2
          · cases h2
      · cases h1
        obtain ⟨p, hp, hl⟩ := ih n (Nat.lt_succ_self n) c (edge_lt hU hE).2 hR
        exact ⟨_, .step ha hE hp, Nat.succ_le_succ hl⟩

private theorem path_dist (hNd : (m.hosts.map (·.hostId)).Nodup) (hU : UntaggedSwitchLinks m count)
    (hSw : ∀ h ∈ m.hosts, h.switchId < count) {hS hD : HostDecl} (hhS : hS ∈ m.hosts)
    (hhD : hD ∈ m.hosts) (hNe : hS.hostId ≠ hD.hostId) {path : List Nat}
    (h : Shortest (graphOf m count) hS.switchId hD.switchId path) :
    MinDist (shortestEdge m count) (.host hS.hostId) (.host hD.hostId) (path.length + 1) := by
  refine minDist_host (a := hS.switchId) (fun x => ⟨?_, ?_⟩) hNe
    ⟨walk_reach h.1 (Or.inl ⟨hD, hhD, Or.inr ⟨rfl, rfl⟩⟩), fun k hk => ?_⟩
  · rintro (⟨y, hy, ⟨h1, rfl⟩ | ⟨h1, _⟩⟩ | ⟨_, _, h1, _⟩)
    · injection h1 with h1; rw [nodup_map_inj hNd hhS hy h1]
    · cases h1
    · cases h1
  · rintro rfl; exact Or.inl ⟨hS, hhS, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨p, hp, hl⟩ := reach_walk hNd hU hhD k _ (hSw hS hhS) hk
    have h1 := h.2 p hp
    have h2 := walk_length_pos hp
    omega

/-- LeanGuard on a verified `shortest_path` manifest. When every routed flow joins attached hosts on
connected switches, there is one path per flow, shortest in both directions, such that a log is
accepted exactly when every start row follows its flow's path, given the checks in `Accepted` that
do not concern routes, and a flow table exactly when every row lists that path and the link table
joins. Otherwise nothing is accepted. Routed flows join different hosts, as in every
scenario that Days compiles. -/
theorem checker_shortestPath_iff (m : Manifest) (count : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .shortestPath) (hTopo : m.topology = .graph count)
    (hUntagged : UntaggedSwitchLinks m count) (hVer : verifyFabric m = .ok fabric)
    (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i)
    (hApart : ∀ fl ∈ m.flows, fl.routed = true → fl.srcHost ≠ fl.dstHost) :
    let g := graphOf m count
    let joined := ∀ fl ∈ m.flows, fl.routed = true → ∃ s d, fabric.hostAttach.get? fl.srcHost = some s ∧
      fabric.hostAttach.get? fl.dstHost = some d ∧ ¬ Disconnected g s d
    (joined → ∃ paths : List (List Nat), paths.length = m.flows.length ∧
      (∀ i (hi : i < m.flows.length), m.flows[i].routed = true → ∃ s d,
        fabric.hostAttach.get? m.flows[i].srcHost = some s ∧
        fabric.hostAttach.get? m.flows[i].dstHost = some d ∧
        Shortest g s d paths[i]! ∧ Shortest g d s (paths[i]!).reverse) ∧
      (∀ records, checkRows m records = .ok () ↔ Accepted m (routesAlong m.flows paths) records) ∧
      ∀ csv rawFlows rawLinks seed net, parseManifestCsv csv = .ok m →
        (checkRoutes csv rawFlows rawLinks seed = .ok net ↔
          m.seed = seed ∧ Joined m fabric (routesAlong m.flows paths) rawFlows rawLinks net)) ∧
    (¬ joined → (∀ records, checkRows m records ≠ .ok ()) ∧
      ∀ csv rawFlows rawLinks seed net, parseManifestCsv csv = .ok m →
        checkRoutes csv rawFlows rawLinks seed ≠ .ok net) := by
  intro g joined
  obtain ⟨hSw, hModel⟩ := verifyFabric_shortestPath_sound m count fabric hPol hTopo hVer
  obtain ⟨hIff, hAgree⟩ := computeFlowRoutes_shortestPath_iff m count fabric hPol hTopo hUntagged hVer
    hFlowSets hContig
  refine ⟨fun hJ => ?_, fun hJ => ⟨fun _ h => hJ (hIff.mp (checkRows_computes hVer h)),
    fun _ _ _ _ _ hP h => hJ (hIff.mp (checkRoutes_computes hP hVer h))⟩⟩
  · obtain ⟨⟨routes, cache⟩, hC⟩ := hIff.mpr hJ
    have hEach := hAgree routes cache hC
    obtain ⟨rfl, hOut⟩ := computeFlowRoutes_shortestPath_rest m fabric hPol hFlowSets hContig hC
    have hPath : ∀ i, ∃ path : List Nat, ∀ (hi : i < m.flows.length), m.flows[i].routed = true →
        ∃ er s d, routes.get? i = some er ∧
          fabric.hostAttach.get? m.flows[i].srcHost = some s ∧
          fabric.hostAttach.get? m.flows[i].dstHost = some d ∧
          Shortest g s d path ∧ Shortest g d s path.reverse ∧
          er.srcHost = m.flows[i].srcHost ∧ er.dstHost = m.flows[i].dstHost ∧
          FollowsPath fabric m.flows[i].srcHost m.flows[i].dstHost path er.forwardHops ∧
          FollowsPath fabric m.flows[i].dstHost m.flows[i].srcHost path.reverse er.reverseHops := by
      intro i
      by_cases hi : i < m.flows.length
      · have := hEach i hi
        cases hR : m.flows[i].routed with
        | false => exact ⟨[], fun _ h => (by rw [hR] at h; cases h)⟩
        | true =>
          simp only [hR, ↓reduceIte] at this
          obtain ⟨er, s, d, path, h⟩ := this
          exact ⟨path, fun _ _ => ⟨er, s, d, h⟩⟩
      · exact ⟨[], fun h => absurd h hi⟩
    choose f hf using hPath
    have hAt : ∀ i, i < m.flows.length → ((List.range m.flows.length).map f)[i]! = f i := by
      intro i hi
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
    have hRow : ∀ i (hi : i < m.flows.length),
        (routesAlong m.flows ((List.range m.flows.length).map f))[i]! =
          if m.flows[i].routed then (RailSpec.links m.flows[i].srcHost m.flows[i].dstHost (f i),
            RailSpec.links m.flows[i].dstHost m.flows[i].srcHost (f i).reverse) else ([], []) := by
      intro i hi
      rw [routesAlong, getElem!_pos _ i (by simpa using hi)]
      simp
    have hNe : ∀ {a b p}, Walk g a b p → p ≠ [] := by
      intro a b p h; cases h <;> exact List.cons_ne_nil _ _
    have hStored : Stored fabric m.flows (routesAlong m.flows ((List.range m.flows.length).map f))
        routes := ⟨by simp [routesAlong], hOut, fun i hi => by
      rw [hRow i hi]
      cases hR : m.flows[i].routed with
      | true =>
        obtain ⟨er, _, _, hG, _, _, _, _, h1, h2, h3, h4⟩ := hf i hi hR
        exact ⟨er, hG, h1, h2, h3, h4⟩
      | false =>
        have := hEach i hi
        simp only [hR, Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact ⟨this, trivial⟩⟩
    refine ⟨(List.range m.flows.length).map f, by simp, fun i hi hR => ?_,
      checkRows_iff_spec hVer hModel hC (fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h)
        hStored fun i hi hR => ?_,
      fun _ _ _ _ net hP => checkRoutes_iff_spec hP hVer hModel hC hStored hContig net⟩
    · obtain ⟨_, s, d, _, hs, hd, h1, h2, _⟩ := hf i hi hR
      rw [hAt i hi]
      exact ⟨s, d, hs, hd, h1, h2⟩
    · obtain ⟨_, s, d, _, hs, hd, h1, h2, _⟩ := hf i hi hR
      obtain ⟨hS, hhS, hSId, hSSw⟩ := (hModel.hostAttach_iff _ s).mp hs
      obtain ⟨hD, hhD, hDId, hDSw⟩ := (hModel.hostAttach_iff _ d).mp hd
      have hN := hApart _ (List.getElem_mem hi) hR
      dsimp only
      rw [hRow i hi, hR, ← hSId, ← hDId]
      rw [← hSId, ← hDId] at hN
      rw [← hSSw, ← hDSw] at h1 h2
      have hNd := hModel.hosts_nodup
      exact ⟨f i, (f i).reverse, hNe h1.1, hNe h2.1, rfl,
        path_dist hNd hUntagged hSw hhS hhD hN h1, path_dist hNd hUntagged hSw hhD hhS (Ne.symm hN) h2,
        ⟨_, Or.inl ⟨hS, hhS, Or.inl ⟨rfl, rfl⟩⟩⟩, ⟨_, Or.inl ⟨hD, hhD, Or.inl ⟨rfl, rfl⟩⟩⟩⟩

end ShortestGuard
