import Proof.Endpoints.Guard
import Proof.Shortest.GuardFollow
import Proof.Shortest.GuardTrace
import Proof.Shortest.Witness

/-!
# Kernel witness for the ShortestPath LeanGuard bridge

Witnesses `ShortestGuard.shortestPath_bridge`, `ShortestGuard.verifyFabric_shortestPath_sound`,
`ShortestGuard.verifyFabric_shortestPath_complete`, and `ShortestGuard.checkRows_hop_optimal`
against the 7-switch chain from `ShortestWitness.captured` (both directions), a disconnected
two-component graph, and a negative non-shortest hop check.
-/

namespace ShortestGuardWitness

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestSpec ShortestGuard

open private verifyFabric computeReverseDistances shortestPaths computeFlowRoutes materializeHops
  checkFlowSets
  from LeanGuard.Days.EcmpEventLog

/-- Seven-switch chain manifest matching `ShortestWitness.captured` (`size = 7`, edges `(0,1)..(5,6)`),
with one host per switch (`H:i` attached to `S:i`) and both directions `(6 -> 0)` and `(0 -> 6)`. -/
def chainManifest : Manifest :=
  { policy := .shortestPath
    seed := 0
    topology := .graph 7
    hosts :=
      [ ⟨0, 100, 0, 1⟩, ⟨1, 101, 1, 2⟩, ⟨2, 102, 2, 3⟩, ⟨3, 103, 3, 4⟩,
        ⟨4, 104, 4, 5⟩, ⟨5, 105, 5, 6⟩, ⟨6, 106, 6, 7⟩ ]
    links :=
      [ ⟨0, .host 0, .switch 0, 100, 10⟩, ⟨1, .switch 0, .host 0, 200, 11⟩,
        ⟨2, .host 1, .switch 1, 101, 12⟩, ⟨3, .switch 1, .host 1, 201, 13⟩,
        ⟨4, .host 2, .switch 2, 102, 14⟩, ⟨5, .switch 2, .host 2, 202, 15⟩,
        ⟨6, .host 3, .switch 3, 103, 16⟩, ⟨7, .switch 3, .host 3, 203, 17⟩,
        ⟨8, .host 4, .switch 4, 104, 18⟩, ⟨9, .switch 4, .host 4, 204, 19⟩,
        ⟨10, .host 5, .switch 5, 105, 20⟩, ⟨11, .switch 5, .host 5, 205, 21⟩,
        ⟨12, .host 6, .switch 6, 106, 22⟩, ⟨13, .switch 6, .host 6, 206, 23⟩,
        ⟨14, .switch 0, .switch 1, 300, 24⟩, ⟨15, .switch 1, .switch 0, 301, 25⟩,
        ⟨16, .switch 1, .switch 2, 302, 26⟩, ⟨17, .switch 2, .switch 1, 303, 27⟩,
        ⟨18, .switch 2, .switch 3, 304, 28⟩, ⟨19, .switch 3, .switch 2, 305, 29⟩,
        ⟨20, .switch 3, .switch 4, 306, 30⟩, ⟨21, .switch 4, .switch 3, 307, 31⟩,
        ⟨22, .switch 4, .switch 5, 308, 32⟩, ⟨23, .switch 5, .switch 4, 309, 33⟩,
        ⟨24, .switch 5, .switch 6, 310, 34⟩, ⟨25, .switch 6, .switch 5, 311, 35⟩ ]
    emptyRandomSets := 0
    flows :=
      [ ⟨0, true, 6, 0, .explicit 0 0, none, 40⟩,
        ⟨1, true, 0, 6, .explicit 0 0, none, 41⟩ ] }

private theorem chain_graph_edge_iff (u v : Nat) :
    (graphOf chainManifest 7).Edge u v ↔
      u < 7 ∧ v < 7 ∧ (u + 1 = v ∨ v + 1 = u) := by
  constructor
  · rintro (hMem | hMem) <;>
    · simp only [graphOf, chainManifest, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨hu, hv, hAdj⟩
    left
    rcases hAdj with rfl | rfl
    · match u, hu with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide
      | 3, _ => decide | 4, _ => decide | 5, _ => decide
      | n + 6, _ => omega
    · match v, hv with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide
      | 3, _ => decide | 4, _ => decide | 5, _ => decide
      | n + 6, _ => omega

private theorem captured_edge_iff (u v : Nat) :
    ShortestSpec.Graph.Edge ⟨ShortestWitness.captured.size, ShortestWitness.captured.links⟩ u v ↔
      u < 7 ∧ v < 7 ∧ (u + 1 = v ∨ v + 1 = u) := by
  have hLinks : ShortestWitness.captured.links =
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)] := by decide +kernel
  constructor
  · rintro (hMem | hMem) <;>
    · simp only [hLinks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨hu, hv, hAdj⟩
    rcases hAdj with rfl | rfl
    · left
      match u, hu with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide
      | 3, _ => decide | 4, _ => decide | 5, _ => decide
      | n + 6, _ => omega
    · right
      match v, hv with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide
      | 3, _ => decide | 4, _ => decide | 5, _ => decide
      | n + 6, _ => omega

/-- The switch graph induced by `chainManifest` has the same size and undirected edges as
`ShortestWitness.captured`. -/
theorem chain_graph_matches_captured :
    (graphOf chainManifest 7).size = ShortestWitness.captured.size ∧
    ∀ u v, (graphOf chainManifest 7).Edge u v ↔
      ShortestSpec.Graph.Edge ⟨ShortestWitness.captured.size, ShortestWitness.captured.links⟩ u v :=
  ⟨rfl, fun u v => (chain_graph_edge_iff u v).trans (captured_edge_iff u v).symm⟩

private theorem chain_untagged : UntaggedSwitchLinks chainManifest 7 := by
  intro l hl
  simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem chain_verify_complete :
    ∃ fabric, verifyFabric chainManifest = .ok fabric ∧
      FabricModel chainManifest (shortestEdge chainManifest 7) fabric := by
  apply verifyFabric_shortestPath_complete chainManifest 7 rfl rfl (by omega)
    (by decide) (by decide)
    (by intro h hh; simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    chain_untagged (by decide) (by decide) (by decide)
  · intro l hl sw hSrc h hh
    simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hl hh
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hSrc <;>
      (rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · intro l hl hid hSrc
    simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hSrc
    · exact ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], rfl, rfl⟩
    · exact ⟨⟨1, 101, 1, 2⟩, by simp [chainManifest], rfl, rfl⟩
    · exact ⟨⟨2, 102, 2, 3⟩, by simp [chainManifest], rfl, rfl⟩
    · exact ⟨⟨3, 103, 3, 4⟩, by simp [chainManifest], rfl, rfl⟩
    · exact ⟨⟨4, 104, 4, 5⟩, by simp [chainManifest], rfl, rfl⟩
    · exact ⟨⟨5, 105, 5, 6⟩, by simp [chainManifest], rfl, rfl⟩
    · exact ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], rfl, rfl⟩
  · intro l hl
    simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨1, 101, 1, 2⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨1, 101, 1, 2⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨2, 102, 2, 3⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨2, 102, 2, 3⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨3, 103, 3, 4⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨3, 103, 3, 4⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨4, 104, 4, 5⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨4, 104, 4, 5⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨5, 105, 5, 6⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨5, 105, 5, 6⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
    all_goals exact Or.inr ⟨_, _, rfl, rfl, by rw [chain_graph_edge_iff]; omega⟩
  · intro u v hE
    rcases hE with ⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, b, rfl, rfl, hG⟩
    · simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, .host 0, .switch 0, 100, 10⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨2, .host 1, .switch 1, 101, 12⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨4, .host 2, .switch 2, 102, 14⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨6, .host 3, .switch 3, 103, 16⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨8, .host 4, .switch 4, 104, 18⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨10, .host 5, .switch 5, 105, 20⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨12, .host 6, .switch 6, 106, 22⟩, by simp [chainManifest], rfl, rfl⟩
    · simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨1, .switch 0, .host 0, 200, 11⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨3, .switch 1, .host 1, 201, 13⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨5, .switch 2, .host 2, 202, 15⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨7, .switch 3, .host 3, 203, 17⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨9, .switch 4, .host 4, 204, 19⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨11, .switch 5, .host 5, 205, 21⟩, by simp [chainManifest], rfl, rfl⟩
      · exact ⟨⟨13, .switch 6, .host 6, 206, 23⟩, by simp [chainManifest], rfl, rfl⟩
    · obtain ⟨ha, hb, hAdj⟩ := (chain_graph_edge_iff a b).mp hG
      rcases hAdj with rfl | rfl
      · match a, ha with
        | 0, _ => exact ⟨⟨14, .switch 0, .switch 1, 300, 24⟩, by simp [chainManifest], rfl, rfl⟩
        | 1, _ => exact ⟨⟨16, .switch 1, .switch 2, 302, 26⟩, by simp [chainManifest], rfl, rfl⟩
        | 2, _ => exact ⟨⟨18, .switch 2, .switch 3, 304, 28⟩, by simp [chainManifest], rfl, rfl⟩
        | 3, _ => exact ⟨⟨20, .switch 3, .switch 4, 306, 30⟩, by simp [chainManifest], rfl, rfl⟩
        | 4, _ => exact ⟨⟨22, .switch 4, .switch 5, 308, 32⟩, by simp [chainManifest], rfl, rfl⟩
        | 5, _ => exact ⟨⟨24, .switch 5, .switch 6, 310, 34⟩, by simp [chainManifest], rfl, rfl⟩
        | n + 6, _ => omega
      · match b, hb with
        | 0, _ => exact ⟨⟨15, .switch 1, .switch 0, 301, 25⟩, by simp [chainManifest], rfl, rfl⟩
        | 1, _ => exact ⟨⟨17, .switch 2, .switch 1, 303, 27⟩, by simp [chainManifest], rfl, rfl⟩
        | 2, _ => exact ⟨⟨19, .switch 3, .switch 2, 305, 29⟩, by simp [chainManifest], rfl, rfl⟩
        | 3, _ => exact ⟨⟨21, .switch 4, .switch 3, 307, 31⟩, by simp [chainManifest], rfl, rfl⟩
        | 4, _ => exact ⟨⟨23, .switch 5, .switch 4, 309, 33⟩, by simp [chainManifest], rfl, rfl⟩
        | 5, _ => exact ⟨⟨25, .switch 6, .switch 5, 311, 35⟩, by simp [chainManifest], rfl, rfl⟩
        | n + 6, _ => omega

private theorem chain_walk_diff_le : ∀ {s t : Nat} {p : List Nat},
    Walk (graphOf chainManifest 7) s t p →
    (t ≤ s + (p.length - 1)) ∧ (s ≤ t + (p.length - 1)) := by
  intro s t p hW
  induction hW with
  | single _ => simp
  | step _ hE hRest ih =>
    rename_i u v w rest _
    obtain ⟨_, _, hAdj⟩ := (chain_graph_edge_iff u v).mp hE
    have hLen : 1 ≤ rest.length := walk_length_pos hRest
    simp only [List.length_cons]
    omega

private theorem chain_walk_06_unique : ∀ p, Walk (graphOf chainManifest 7) 0 6 p →
    p.length = 7 → p = [0, 1, 2, 3, 4, 5, 6] := by
  have step : ∀ (k : Nat) (p : List Nat), k ≤ 6 →
      Walk (graphOf chainManifest 7) k 6 p → p.length = 7 - k →
      p = (List.range (7 - k)).map (· + k) := by
    intro k
    induction hD : 6 - k generalizing k with
    | zero =>
      intro p hk hW hLen
      have hk6 : k = 6 := by omega
      subst hk6
      cases hW with
      | single _ => rfl
      | step _ _ hR =>
        have := walk_length_pos hR; simp only [List.length_cons] at hLen; omega
    | succ d ih =>
      intro p hk hW hLen
      cases hW with
      | single _ => simp only [List.length_singleton] at hLen; omega
      | step _ hE hR =>
        rename_i v rest _
        obtain ⟨_, _, hAdj⟩ := (chain_graph_edge_iff k v).mp hE
        have hBd := (chain_walk_diff_le hR).1
        have hRLen : rest.length = 7 - (k + 1) := by simp only [List.length_cons] at hLen; omega
        have hv : v = k + 1 := by omega
        subst hv
        have hTail := ih (k + 1) (by omega) rest (by omega) hR hRLen
        rw [hTail]
        have hSub : 7 - k = (7 - (k + 1)) + 1 := by omega
        rw [hSub, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.zero_add, Function.comp_def, List.cons.injEq, true_and]
        congr 1; funext x; omega
  intro p hW hLen
  rw [step 0 p (by omega) hW hLen]
  rfl

private theorem chain_shortest_06 :
    Shortest (graphOf chainManifest 7) 0 6 [0, 1, 2, 3, 4, 5, 6] := by
  have hW : Walk (graphOf chainManifest 7) 0 6 [0, 1, 2, 3, 4, 5, 6] := by
    refine .step (by decide) ((chain_graph_edge_iff 0 1).mpr (by omega))
      (.step (by decide) ((chain_graph_edge_iff 1 2).mpr (by omega))
      (.step (by decide) ((chain_graph_edge_iff 2 3).mpr (by omega))
      (.step (by decide) ((chain_graph_edge_iff 3 4).mpr (by omega))
      (.step (by decide) ((chain_graph_edge_iff 4 5).mpr (by omega))
      (.step (by decide) ((chain_graph_edge_iff 5 6).mpr (by omega))
      (.single (by decide)))))))
  refine ⟨hW, fun q hQ => ?_⟩
  have hBd := (chain_walk_diff_le hQ).1
  have hPos := walk_length_pos hQ
  simp; omega

/-- `chainManifest` passes `verifyFabric` and its `shortestPaths` output matches both directions
of `ShortestWitness.captured` (`[6,5,4,3,2,1,0]` and `[0,1,2,3,4,5,6]`), with `materializeHops`
producing the exact expected hop link IDs. -/
theorem chain_witness :
    ∃ fabric, verifyFabric chainManifest = .ok fabric ∧
      (shortestPaths (switchAdjOf fabric.fwdAdj) 6).get? 0 = some [0, 1, 2, 3, 4, 5, 6] ∧
      (shortestPaths (switchAdjOf fabric.fwdAdj) 0).get? 6 = some [6, 5, 4, 3, 2, 1, 0] ∧
      (∃ hops0 hops1,
        materializeHops fabric 6 0 [6, 5, 4, 3, 2, 1, 0] = .ok hops0 ∧
        hops0.toList.map (·.linkId) = [12, 25, 23, 21, 19, 17, 15, 1] ∧
        materializeHops fabric 0 6 [0, 1, 2, 3, 4, 5, 6] = .ok hops1 ∧
        hops1.toList.map (·.linkId) = [0, 14, 16, 18, 20, 22, 24, 13]) := by
  obtain ⟨fabric, hV, hModel⟩ := chain_verify_complete
  have hAtt0 : fabric.hostAttach.get? 0 = some 0 :=
    (hModel.hostAttach_iff 0 0).mpr ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], rfl, rfl⟩
  have hAtt6 : fabric.hostAttach.get? 6 = some 6 :=
    (hModel.hostAttach_iff 6 6).mpr ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], rfl, rfl⟩
  have hBr06 := shortestPath_bridge chainManifest 7 fabric rfl rfl chain_untagged hV 0 6 0 6 hAtt0 hAtt6
  have hBr60 := shortestPath_bridge chainManifest 7 fabric rfl rfl chain_untagged hV 6 0 6 0 hAtt6 hAtt0
  have h06 : (shortestPaths (switchAdjOf fabric.fwdAdj) 0).get? 6 = some [6, 5, 4, 3, 2, 1, 0] := by
    cases hQ : (shortestPaths (switchAdjOf fabric.fwdAdj) 0).get? 6 with
    | none =>
      exact absurd chain_shortest_06.1 ((hBr06.2.2.2.2.mp hQ) [0, 1, 2, 3, 4, 5, 6])
    | some rev =>
      obtain ⟨hSh, _, _, _⟩ := hBr06.2.2.2.1 rev hQ
      have hLen : rev.reverse.length = 7 := by
        have h1 := hSh.2 _ chain_shortest_06.1
        have h2 := chain_shortest_06.2 _ hSh.1
        have hP := walk_length_pos hSh.1
        simp only [List.length_reverse, List.length_cons, List.length_nil] at h1 h2 hP ⊢; omega
      have hRev : rev.reverse = [0, 1, 2, 3, 4, 5, 6] := chain_walk_06_unique _ hSh.1 hLen
      have : rev = [6, 5, 4, 3, 2, 1, 0] := by
        have := congrArg List.reverse hRev; simpa using this
      simp [this]
  have h60 : (shortestPaths (switchAdjOf fabric.fwdAdj) 6).get? 0 = some [0, 1, 2, 3, 4, 5, 6] := by
    cases hQ : (shortestPaths (switchAdjOf fabric.fwdAdj) 6).get? 0 with
    | none =>
      exact absurd chain_shortest_06.reverse.1 ((hBr60.2.2.2.2.mp hQ) [0, 1, 2, 3, 4, 5, 6].reverse)
    | some rev =>
      obtain ⟨_, hSh06, _, _⟩ := hBr60.2.2.2.1 rev hQ
      have hLen : rev.length = 7 := by
        have h1 := hSh06.2 _ chain_shortest_06.1
        have h2 := chain_shortest_06.2 _ hSh06.1
        have hP := walk_length_pos hSh06.1
        simp only [List.length_reverse, List.length_cons, List.length_nil] at h1 h2 hP ⊢; omega
      have hEq : rev = [0, 1, 2, 3, 4, 5, 6] := chain_walk_06_unique _ hSh06.1 hLen
      simp [hEq]
  have hLink : ∀ l ∈ chainManifest.links, fabric.linkByEndpoints.get? (l.src, l.dst) = some l := by
    intro l hl
    have hIn : (l.src, l.dst) ∈ fabric.linkByEndpoints := by
      rw [hModel.linkByEndpoints_mem]
      simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨1, 101, 1, 2⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨1, 101, 1, 2⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨2, 102, 2, 3⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨2, 102, 2, 3⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨3, 103, 3, 4⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨3, 103, 3, 4⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨4, 104, 4, 5⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨4, 104, 4, 5⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨5, 105, 5, 6⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨5, 105, 5, 6⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
      all_goals exact Or.inr ⟨_, _, rfl, rfl, by rw [chain_graph_edge_iff]; omega⟩
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? _ _).mp hIn)
    obtain ⟨hMem', hS', hD', _, _, _⟩ := hModel.linkByEndpoints_spec _ _ hl'
    have hEq : l' = l := by
      have hNd : (chainManifest.links.map fun x => (x.src, x.dst)).Nodup := by decide
      exact nodup_map_inj hNd hMem' hl (Prod.ext hS' hD')
    rw [hEq] at hl'; exact hl'
  have hLp0 : fabric.hostLp.get? 0 = some 100 :=
    (hModel.hostLp_iff 0 100).mpr ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], rfl, rfl⟩
  have hLp6 : fabric.hostLp.get? 6 = some 106 :=
    (hModel.hostLp_iff 6 106).mpr ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], rfl, rfl⟩
  let ls0 : List LinkDecl :=
    [ ⟨12, .host 6, .switch 6, 106, 22⟩, ⟨25, .switch 6, .switch 5, 311, 35⟩,
      ⟨23, .switch 5, .switch 4, 309, 33⟩, ⟨21, .switch 4, .switch 3, 307, 31⟩,
      ⟨19, .switch 3, .switch 2, 305, 29⟩, ⟨17, .switch 2, .switch 1, 303, 27⟩,
      ⟨15, .switch 1, .switch 0, 301, 25⟩, ⟨1, .switch 0, .host 0, 200, 11⟩ ]
  let ls1 : List LinkDecl :=
    [ ⟨0, .host 0, .switch 0, 100, 10⟩, ⟨14, .switch 0, .switch 1, 300, 24⟩,
      ⟨16, .switch 1, .switch 2, 302, 26⟩, ⟨18, .switch 2, .switch 3, 304, 28⟩,
      ⟨20, .switch 3, .switch 4, 306, 30⟩, ⟨22, .switch 4, .switch 5, 308, 32⟩,
      ⟨24, .switch 5, .switch 6, 310, 34⟩, ⟨13, .switch 6, .host 6, 206, 23⟩ ]
  have hMat0 : materializeHops fabric 6 0 [6, 5, 4, 3, 2, 1, 0] = .ok (expectedHopsOf ls0 100).toArray := by
    apply (materializeHops_iff fabric 6 0 [6, 5, 4, 3, 2, 1, 0] _).mpr
    exact ⟨ls0, 100, links_found fun l hl =>
      hLink l ((by simp [ls0, chainManifest] : ∀ l ∈ ls0, l ∈ chainManifest.links) l hl), hLp0, by simp⟩
  have hMat1 : materializeHops fabric 0 6 [0, 1, 2, 3, 4, 5, 6] = .ok (expectedHopsOf ls1 106).toArray := by
    apply (materializeHops_iff fabric 0 6 [0, 1, 2, 3, 4, 5, 6] _).mpr
    exact ⟨ls1, 106, links_found fun l hl =>
      hLink l ((by simp [ls1, chainManifest] : ∀ l ∈ ls1, l ∈ chainManifest.links) l hl), hLp6, by simp⟩
  exact ⟨fabric, hV, h60, h06, _, _, hMat0, by decide, hMat1, by decide⟩

/-- Bridge instantiation on `chainManifest`: the verified chain gives `Shortest` in both directions. -/
theorem chain_bridge_instantiated :
    Shortest (graphOf chainManifest 7) 0 6 [0, 1, 2, 3, 4, 5, 6] ∧
    Shortest (graphOf chainManifest 7) 6 0 [6, 5, 4, 3, 2, 1, 0] := by
  obtain ⟨fabric, hV, hModel⟩ := chain_verify_complete
  have hAtt0 : fabric.hostAttach.get? 0 = some 0 :=
    (hModel.hostAttach_iff 0 0).mpr ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], rfl, rfl⟩
  have hAtt6 : fabric.hostAttach.get? 6 = some 6 :=
    (hModel.hostAttach_iff 6 6).mpr ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], rfl, rfl⟩
  obtain ⟨fabric', hV', _, h06, _⟩ := chain_witness
  rw [hV, Except.ok.injEq] at hV'; subst hV'
  have hBr := shortestPath_bridge chainManifest 7 fabric rfl rfl chain_untagged hV 0 6 0 6 hAtt0 hAtt6
  obtain ⟨hFwd, hBwd, _, _⟩ := hBr.2.2.2.1 [6, 5, 4, 3, 2, 1, 0] h06
  exact ⟨hFwd, hBwd⟩

private theorem follows_eq {fabric : VerifiedFabric} {a b : Nat} {path : List Nat}
    {hops known : Array ExpectedHop} (hNe : path ≠ []) (h : FollowsPath fabric a b path hops)
    (hk : materializeHops fabric a b path = .ok known) : hops = known := by
  have := (materializeHops_iff fabric a b path hops).mpr (by
    rw [hopPairsOf_eq_links a b path hNe]; exact h)
  rw [hk] at this
  exact (Except.ok.inj this).symm

private theorem chain_only {p : List Nat} (hp : Shortest (graphOf chainManifest 7) 0 6 p) :
    p = [0, 1, 2, 3, 4, 5, 6] := by
  obtain ⟨hF, _⟩ := chain_bridge_instantiated
  have h1 := hp.2 _ hF.1
  have h2 := hF.2 _ hp.1
  have h3 := walk_length_pos hp.1
  simp only [List.length_cons, List.length_nil] at h1 h2
  exact chain_walk_06_unique p hp.1 (by omega)

/-- `computeFlowRoutes` accepts the chain and stores the captured paths for both flows. -/
theorem chain_routes :
    ∃ fabric routes cache, verifyFabric chainManifest = .ok fabric ∧
      computeFlowRoutes chainManifest fabric = .ok (routes, cache) ∧
      ((routes.get? 0).map fun r =>
          (r.forwardHops.toList.map (·.linkId), r.reverseHops.toList.map (·.linkId))) =
        some ([12, 25, 23, 21, 19, 17, 15, 1], [0, 14, 16, 18, 20, 22, 24, 13]) ∧
      ((routes.get? 1).map fun r =>
          (r.forwardHops.toList.map (·.linkId), r.reverseHops.toList.map (·.linkId))) =
        some ([0, 14, 16, 18, 20, 22, 24, 13], [12, 25, 23, 21, 19, 17, 15, 1]) := by
  obtain ⟨fabric, hV, hModel⟩ := chain_verify_complete
  obtain ⟨fabric', hV', _, _, hops0, hops1, hM0, hL0, hM1, hL1⟩ := chain_witness
  cases hV.symm.trans hV'
  have h0 : fabric.hostAttach.get? 0 = some 0 :=
    (hModel.hostAttach_iff 0 0).mpr ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], rfl, rfl⟩
  have h6 : fabric.hostAttach.get? 6 = some 6 :=
    (hModel.hostAttach_iff 6 6).mpr ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], rfl, rfl⟩
  obtain ⟨hIff, hRoutes⟩ := computeFlowRoutes_shortestPath_iff chainManifest 7 fabric rfl rfl
    chain_untagged hV ((EndpointGuard.checkFlowSets_iff _ (by decide) (by decide)).mpr
      ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩) (by decide)
  obtain ⟨hF, hB⟩ := chain_bridge_instantiated
  obtain ⟨⟨routes, cache⟩, hC⟩ := hIff.mpr (by
    intro fl hfl _
    simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl
    · exact ⟨6, 0, h6, h0, fun h => h _ hB.1⟩
    · exact ⟨0, 6, h0, h6, fun h => h _ hF.1⟩)
  refine ⟨fabric, routes, cache, hV, hC, ?_, ?_⟩
  · obtain ⟨er, s, d, path, hG, hs, hd, _, hR, _, _, hFwd, hBack⟩ := hRoutes routes cache hC 0 (by decide)
    cases h6.symm.trans hs; cases h0.symm.trans hd
    have hRev := chain_only hR
    have hPath : path = [6, 5, 4, 3, 2, 1, 0] := by
      rw [← List.reverse_reverse path, hRev]; rfl
    rw [hRev] at hBack; subst hPath
    rw [hG, Option.map_some, follows_eq (by decide) hFwd hM0, follows_eq (by decide) hBack hM1,
      hL0, hL1]
  · obtain ⟨er, s, d, path, hG, hs, hd, hS, _, _, _, hFwd, hBack⟩ := hRoutes routes cache hC 1 (by decide)
    cases h0.symm.trans hs; cases h6.symm.trans hd
    cases chain_only hS
    rw [hG, Option.map_some, follows_eq (by decide) hFwd hM1, follows_eq (by decide) hBack hM0,
      hL0, hL1]

/-- The bridge at the chain: a log is judged by the captured paths of its two flows. -/
theorem chain_checker (records : List EventRecord) : checkRows chainManifest records = .ok () ↔
    Accepted chainManifest (routesAlong chainManifest.flows
      [[6, 5, 4, 3, 2, 1, 0], [0, 1, 2, 3, 4, 5, 6]]) records := by
  obtain ⟨fabric, hV, hModel⟩ := chain_verify_complete
  have h0 : fabric.hostAttach.get? 0 = some 0 :=
    (hModel.hostAttach_iff 0 0).mpr ⟨⟨0, 100, 0, 1⟩, by simp [chainManifest], rfl, rfl⟩
  have h6 : fabric.hostAttach.get? 6 = some 6 :=
    (hModel.hostAttach_iff 6 6).mpr ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], rfl, rfl⟩
  obtain ⟨hF, hB⟩ := chain_bridge_instantiated
  obtain ⟨paths, hLen, hPaths, hRows, _⟩ := (checker_shortestPath_iff chainManifest 7 fabric rfl rfl
    chain_untagged hV ((EndpointGuard.checkFlowSets_iff _ (by decide) (by decide)).mpr
      ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩) (by decide) (by decide)).1 (by
    intro fl hfl _
    simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hfl
    rcases hfl with rfl | rfl
    · exact ⟨6, 0, h6, h0, fun h => h _ hB.1⟩
    · exact ⟨0, 6, h0, h6, fun h => h _ hF.1⟩)
  obtain ⟨_, _, hs, hd, _, h1⟩ := hPaths 0 (by decide) rfl
  cases h6.symm.trans hs; cases h0.symm.trans hd
  obtain ⟨_, _, hs, hd, h2, _⟩ := hPaths 1 (by decide) rfl
  cases h0.symm.trans hs; cases h6.symm.trans hd
  have e : paths = [[6, 5, 4, 3, 2, 1, 0], [0, 1, 2, 3, 4, 5, 6]] := by
    match paths, hLen with
    | [a, b], _ =>
      have ha : a.reverse = _ := chain_only h1
      have hb : b = _ := chain_only h2
      rw [hb, ← List.reverse_reverse a, ha]; rfl
  rw [← e]
  exact hRows records

/-- One packet of flow 1 along the chain, hand-written: no committed log uses this policy. -/
def chainStarts : List TxStartRow :=
  [ startRow 2 0 0 100 0 300 0 1 "data" 1000 80 1 90 2,
    startRow 3 100 0 300 14 302 0 1 "data" 1000 180 1 190 2,
    startRow 4 200 0 302 16 304 0 1 "data" 1000 280 1 290 2,
    startRow 5 300 0 304 18 306 0 1 "data" 1000 380 1 390 2,
    startRow 6 400 0 306 20 308 0 1 "data" 1000 480 1 490 2,
    startRow 7 500 0 308 22 310 0 1 "data" 1000 580 1 590 2,
    startRow 8 600 0 310 24 206 0 1 "data" 1000 680 1 690 2,
    startRow 9 700 0 206 13 106 0 1 "data" 1000 780 1 790 2 ]

/-- LeanGuard accepts a log with these start rows exactly when its remaining checks do. -/
theorem chain_rows_follow (records : List EventRecord) (hS : startsOf records = chainStarts) :
    checkRows chainManifest records = .ok () ↔ ∃ s, summariesOf records = [s] ∧
      settle records s (lengthsOf (routesAlong chainManifest.flows
        [[6, 5, 4, 3, 2, 1, 0], [0, 1, 2, 3, 4, 5, 6]])) = .ok () :=
  (chain_checker records).trans (and_iff_right (by rw [hS]; decide +kernel))

/-- Turn the packet back from switch 1 to switch 0. No log with these start rows is accepted. -/
theorem chain_backwards_row_rejected (records : List EventRecord)
    (hS : startsOf records = chainStarts.map fun r =>
      if r.egressLink = 16 then
        { r with key := { r.key with originNode := 301 }, senderLp := 301, egressLink := 15,
                 remoteTargetLp := 200 }
      else r) : checkRows chainManifest records ≠ .ok () := by
  intro hOk
  have h := ((chain_checker records).mp hOk).1
  rw [hS] at h
  exact absurd h (by decide +kernel)

/-- Disconnected two-switch manifest with no switch-switch link (`H:0 -> S:0`, `H:1 -> S:1`). -/
def disconnectedManifest : Manifest :=
  { policy := .shortestPath
    seed := 0
    topology := .graph 2
    hosts := [⟨0, 10, 0, 1⟩, ⟨1, 11, 1, 2⟩]
    links :=
      [ ⟨0, .host 0, .switch 0, 10, 3⟩, ⟨1, .switch 0, .host 0, 20, 4⟩,
        ⟨2, .host 1, .switch 1, 11, 5⟩, ⟨3, .switch 1, .host 1, 21, 6⟩ ]
    emptyRandomSets := 0
    flows := [⟨0, true, 0, 1, .explicit 0 0, none, 7⟩] }

/-- Disconnection witness: `verifyFabric` accepts the two-component graph, `shortestPaths`
returns `none`, `shortestPath_bridge` certifies `Disconnected`, and `computeFlowRoutes` refuses the
flow across the cut. -/
theorem disconnected_witness :
    ∃ fabric, verifyFabric disconnectedManifest = .ok fabric ∧
      (shortestPaths (switchAdjOf fabric.fwdAdj) 0).get? 1 = none ∧
      Disconnected (graphOf disconnectedManifest 2) 0 1 ∧
      ¬ ∃ out, computeFlowRoutes disconnectedManifest fabric = .ok out := by
  have hUntag : UntaggedSwitchLinks disconnectedManifest 2 := by
    intro l hl
    simp only [disconnectedManifest, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  have hNoEdge : ∀ u v, ¬ (graphOf disconnectedManifest 2).Edge u v := by
    rintro u v (hMem | hMem) <;>
      simp [graphOf, disconnectedManifest] at hMem
  have hDisc : Disconnected (graphOf disconnectedManifest 2) 0 1 := by
    intro p hW
    cases hW with
    | step _ hE _ => exact hNoEdge _ _ hE
  obtain ⟨fabric, hV, hModel⟩ :=
    verifyFabric_shortestPath_complete disconnectedManifest 2 rfl rfl (by omega)
      (by decide) (by decide)
      (by intro h hh; simp only [disconnectedManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl <;> decide)
      hUntag (by decide) (by decide) (by decide)
      (by
        intro l hl sw hSrc h hh
        simp only [disconnectedManifest, List.mem_cons, List.not_mem_nil, or_false] at hl hh
        rcases hl with rfl | rfl | rfl | rfl <;> cases hSrc <;>
          (rcases hh with rfl | rfl <;> decide))
      (by
        intro l hl hid hSrc
        simp only [disconnectedManifest, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> cases hSrc
        · exact ⟨⟨0, 10, 0, 1⟩, by simp [disconnectedManifest], rfl, rfl⟩
        · exact ⟨⟨1, 11, 1, 2⟩, by simp [disconnectedManifest], rfl, rfl⟩)
      (by
        intro l hl
        simp only [disconnectedManifest, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨⟨0, 10, 0, 1⟩, by simp [disconnectedManifest], Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨⟨0, 10, 0, 1⟩, by simp [disconnectedManifest], Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨⟨1, 11, 1, 2⟩, by simp [disconnectedManifest], Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨⟨1, 11, 1, 2⟩, by simp [disconnectedManifest], Or.inr ⟨rfl, rfl⟩⟩)
      (by
        rintro u v (⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, b, rfl, rfl, hG⟩)
        · simp only [disconnectedManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl
          · exact ⟨⟨0, .host 0, .switch 0, 10, 3⟩, by simp [disconnectedManifest], rfl, rfl⟩
          · exact ⟨⟨2, .host 1, .switch 1, 11, 5⟩, by simp [disconnectedManifest], rfl, rfl⟩
        · simp only [disconnectedManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl
          · exact ⟨⟨1, .switch 0, .host 0, 20, 4⟩, by simp [disconnectedManifest], rfl, rfl⟩
          · exact ⟨⟨3, .switch 1, .host 1, 21, 6⟩, by simp [disconnectedManifest], rfl, rfl⟩
        · exact absurd hG (hNoEdge a b))
  have hAtt0 : fabric.hostAttach.get? 0 = some 0 :=
    (hModel.hostAttach_iff 0 0).mpr ⟨⟨0, 10, 0, 1⟩, by simp [disconnectedManifest], rfl, rfl⟩
  have hAtt1 : fabric.hostAttach.get? 1 = some 1 :=
    (hModel.hostAttach_iff 1 1).mpr ⟨⟨1, 11, 1, 2⟩, by simp [disconnectedManifest], rfl, rfl⟩
  have hBr := shortestPath_bridge disconnectedManifest 2 fabric rfl rfl hUntag hV 0 1 0 1 hAtt0 hAtt1
  refine ⟨fabric, hV, hBr.2.2.2.2.mpr hDisc, hDisc, fun hOut => ?_⟩
  obtain ⟨s, d, hs, hd, hCon⟩ := (computeFlowRoutes_shortestPath_iff disconnectedManifest 2 fabric
    rfl rfl hUntag hV ((EndpointGuard.checkFlowSets_iff _ (by decide) (by decide)).mpr
      ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩) (by decide)).1.mp hOut _ List.mem_cons_self rfl
  cases hAtt0.symm.trans hs
  cases hAtt1.symm.trans hd
  exact hCon hDisc

private def chainPotential (ep : Endpoint) : Nat :=
  match ep with
  | .host i => if i = 6 then 0 else 8 - i
  | .switch s => 7 - s

private theorem chain_edge_potential_step (u v : Endpoint)
    (hE : shortestEdge chainManifest 7 u v) :
    chainPotential u ≤ chainPotential v + 1 := by
  rcases hE with ⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, b, rfl, rfl, hG⟩
  · simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [chainManifest, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨ha, hb, hAdj⟩ := (chain_graph_edge_iff a b).mp hG
    simp only [chainPotential]; omega

private theorem chain_reach_potential_le {u v : Endpoint} {k : Nat}
    (hR : Reach (shortestEdge chainManifest 7) u v k) (hv : v = .host 6) :
    chainPotential u ≤ k := by
  induction hR with
  | refl => subst hv; decide
  | step hE _ ih =>
    have := chain_edge_potential_step _ _ hE
    have := ih hv
    omega

/-- Negative non-shortest hop check on `chainManifest`: a backwards hop `S:1 -> S:0` toward `H:6`
increases reverse distance from `6` to `7` (`6 ≠ 7 + 1`), so `checkRows` rejects it. -/
theorem chain_backwards_hop_rejected :
    ∃ fabric, verifyFabric chainManifest = .ok fabric ∧
      (computeReverseDistances fabric.revAdj (.host 6)).get? (.switch 1) = some 6 ∧
      (computeReverseDistances fabric.revAdj (.host 6)).get? (.switch 0) = some 7 ∧
      6 ≠ 7 + 1 := by
  obtain ⟨fabric, hV, hModel⟩ := chain_verify_complete
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host 6)
  have hSw : ∀ a b, a < 7 → b < 7 → (a + 1 = b ∨ b + 1 = a) →
      shortestEdge chainManifest 7 (.switch a) (.switch b) :=
    fun a b ha hb hAdj => Or.inr ⟨a, b, rfl, rfl, (chain_graph_edge_iff a b).mpr ⟨ha, hb, hAdj⟩⟩
  have hToH6 : shortestEdge chainManifest 7 (.switch 6) (.host 6) :=
    Or.inl ⟨⟨6, 106, 6, 7⟩, by simp [chainManifest], Or.inr ⟨rfl, rfl⟩⟩
  have hR1 : Reach (shortestEdge chainManifest 7) (.switch 1) (.host 6) 6 :=
    .step (hSw 1 2 (by omega) (by omega) (by omega))
    (.step (hSw 2 3 (by omega) (by omega) (by omega))
    (.step (hSw 3 4 (by omega) (by omega) (by omega))
    (.step (hSw 4 5 (by omega) (by omega) (by omega))
    (.step (hSw 5 6 (by omega) (by omega) (by omega))
    (.step hToH6 .refl)))))
  have hR0 : Reach (shortestEdge chainManifest 7) (.switch 0) (.host 6) 7 :=
    .step (hSw 0 1 (by omega) (by omega) (by omega)) hR1
  have hMin1 : MinDist (shortestEdge chainManifest 7) (.switch 1) (.host 6) 6 :=
    ⟨hR1, fun _ hR => chain_reach_potential_le hR rfl⟩
  have hMin0 : MinDist (shortestEdge chainManifest 7) (.switch 0) (.host 6) 7 :=
    ⟨hR0, fun _ hR => chain_reach_potential_le hR rfl⟩
  exact ⟨fabric, hV, (hDist _ _).mpr hMin1, (hDist _ _).mpr hMin0, by omega⟩

end ShortestGuardWitness
