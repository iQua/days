import Proof.Endpoints.Guard
import Proof.Rail.Guard
import Proof.Shortest.GuardTrace

/-!
# Kernel witness for the SimAI ECMP LeanGuard bridge (C2)

Witnesses `RailGuard.verifyFabric_spectrumX_sound`, `RailGuard.verifyFabric_spectrumX_complete`,
`RailGuard.computeFlowRoutes_spectrumX_iff`, and `RailGuard.simaiDataHash_val` /
`RailGuard.simaiFeedbackHash_val` on the real committed CI manifest and executor trace
`lean/fixtures/days/protocols/ecmp_rail_multi_compiled_executor_accept.{manifest.csv,csv}`
(`seed = 11`, `SpectrumX(gpus=8, gpus_per_server=2, nics_per_asw=2, asws=4, psws=2)`, 5 flows
covering same-ASW, cross-ASW, ordinal increments `0..3`, and asymmetric forward/feedback PSWs),
plus negative perturbed-PSW and out-of-bounds endpoint checks.
-/

namespace RailGuardWitness

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestGuard RailSpec RailGuard

open private verifyFabric computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

/-- Exact traffic descriptor from `ecmp_rail_multi_compiled_executor_accept.manifest.csv`:
`0;0;1000;bytes;2000;tcp_reno`. -/
def tcpReno2k : TrafficInputs :=
  { initialDelayNs := 0
    intervalNs := 0
    packetSizeBytes := 1000
    termination := .bytes 2000
    kind := .tcpReno }

/-- Exact manifest from `lean/fixtures/days/protocols/ecmp_rail_multi_compiled_executor_accept.manifest.csv`. -/
def railMultiManifest : Manifest :=
  { policy := .simAiEcmp
    seed := 11
    topology := .spectrumX 8 2 2 4 2
    hosts :=
      [ ⟨0, 0, 0, 3⟩, ⟨1, 1, 1, 4⟩, ⟨2, 2, 0, 5⟩, ⟨3, 3, 1, 6⟩,
        ⟨4, 4, 2, 7⟩, ⟨5, 5, 3, 8⟩, ⟨6, 6, 2, 9⟩, ⟨7, 7, 3, 10⟩ ]
    links :=
      [ ⟨0, .host 0, .switch 0, 0, 11⟩, ⟨1, .host 1, .switch 1, 1, 12⟩,
        ⟨2, .host 2, .switch 0, 2, 13⟩, ⟨3, .host 3, .switch 1, 3, 14⟩,
        ⟨4, .host 4, .switch 2, 4, 15⟩, ⟨5, .host 5, .switch 3, 5, 16⟩,
        ⟨6, .host 6, .switch 2, 6, 17⟩, ⟨7, .host 7, .switch 3, 7, 18⟩,
        ⟨8, .switch 0, .host 0, 8, 19⟩, ⟨9, .switch 0, .host 2, 9, 20⟩,
        ⟨10, .switch 0, .switch 4, 10, 21⟩, ⟨11, .switch 0, .switch 5, 11, 22⟩,
        ⟨12, .switch 1, .host 1, 12, 23⟩, ⟨13, .switch 1, .host 3, 13, 24⟩,
        ⟨14, .switch 1, .switch 4, 14, 25⟩, ⟨15, .switch 1, .switch 5, 15, 26⟩,
        ⟨16, .switch 2, .host 4, 16, 27⟩, ⟨17, .switch 2, .host 6, 17, 28⟩,
        ⟨18, .switch 2, .switch 4, 18, 29⟩, ⟨19, .switch 2, .switch 5, 19, 30⟩,
        ⟨20, .switch 3, .host 5, 20, 31⟩, ⟨21, .switch 3, .host 7, 21, 32⟩,
        ⟨22, .switch 3, .switch 4, 22, 33⟩, ⟨23, .switch 3, .switch 5, 23, 34⟩,
        ⟨24, .switch 4, .switch 0, 24, 35⟩, ⟨25, .switch 4, .switch 1, 25, 36⟩,
        ⟨26, .switch 4, .switch 2, 26, 37⟩, ⟨27, .switch 4, .switch 3, 27, 38⟩,
        ⟨28, .switch 5, .switch 0, 28, 39⟩, ⟨29, .switch 5, .switch 1, 29, 40⟩,
        ⟨30, .switch 5, .switch 2, 30, 41⟩, ⟨31, .switch 5, .switch 3, 31, 42⟩ ]
    emptyRandomSets := 0
    flows :=
      [ ⟨0, true, 0, 2, .explicit 0 0, some tcpReno2k, 43⟩,
        ⟨1, true, 0, 4, .explicit 0 0, some tcpReno2k, 44⟩,
        ⟨2, true, 0, 4, .explicit 0 1, some tcpReno2k, 45⟩,
        ⟨3, true, 0, 4, .explicit 0 2, some tcpReno2k, 46⟩,
        ⟨4, true, 0, 4, .explicit 0 3, some tcpReno2k, 47⟩ ] }

def railMultiFabric : Fabric := ⟨8, 2, 2, 2⟩

/-- Exact `(linkId, senderLp, remoteTargetLp)` hop tuples observed in
`lean/fixtures/days/protocols/ecmp_rail_multi_compiled_executor_accept.csv` for all 5 flows
(both forward `tcp_data` and feedback `tcp_ack`). -/
def hopTriples (hs : Array ExpectedHop) : List (Nat × Nat × Nat) :=
  ShortestGuard.hopTriples hs.toList

/-- The committed trace's hops, per flow: forward, then feedback. -/
def railMultiHops : List (List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :=
  [ ([(0, 0, 9), (9, 9, 2)], [(2, 2, 8), (8, 8, 0)]),
    ([(0, 0, 11), (11, 11, 30), (30, 30, 16), (16, 16, 4)],
      [(4, 4, 19), (19, 19, 28), (28, 28, 8), (8, 8, 0)]),
    ([(0, 0, 10), (10, 10, 26), (26, 26, 16), (16, 16, 4)],
      [(4, 4, 19), (19, 19, 28), (28, 28, 8), (8, 8, 0)]),
    ([(0, 0, 10), (10, 10, 26), (26, 26, 16), (16, 16, 4)],
      [(4, 4, 18), (18, 18, 24), (24, 24, 8), (8, 8, 0)]),
    ([(0, 0, 10), (10, 10, 26), (26, 26, 16), (16, 16, 4)],
      [(4, 4, 19), (19, 19, 28), (28, 28, 8), (8, 8, 0)]) ]

theorem rail_links_sub : ∀ l ∈ railMultiManifest.links, railEdge railMultiFabric l.src l.dst := by
  have h : ∀ l ∈ railMultiManifest.links,
      (∃ g ∈ List.range 8, (l.src = .host g ∧ l.dst = .switch (railMultiFabric.aswOf g)) ∨
        (l.src = .switch (railMultiFabric.aswOf g) ∧ l.dst = .host g)) ∨
      (∃ a ∈ List.range 4, ∃ p ∈ List.range 2, (l.src = .switch a ∧ l.dst = .switch (4 + p)) ∨
        (l.src = .switch (4 + p) ∧ l.dst = .switch a)) := by decide +kernel
  intro l hl
  rcases h l hl with ⟨g, hg, h⟩ | ⟨a, ha, p, hp, h⟩
  · exact Or.inl ⟨g, List.mem_range.mp hg, h⟩
  · exact Or.inr ⟨a, p, List.mem_range.mp ha, List.mem_range.mp hp, h⟩

theorem rail_links_cover : ∀ u v, railEdge railMultiFabric u v →
    ∃ l ∈ railMultiManifest.links, l.src = u ∧ l.dst = v := by
  have hG : ∀ g < 8, (∃ l ∈ railMultiManifest.links, l.src = .host g ∧
        l.dst = .switch (railMultiFabric.aswOf g)) ∧
      ∃ l ∈ railMultiManifest.links, l.src = .switch (railMultiFabric.aswOf g) ∧ l.dst = .host g := by
    decide +kernel
  have hS : ∀ a < 4, ∀ p < 2, (∃ l ∈ railMultiManifest.links, l.src = .switch a ∧
        l.dst = .switch (4 + p)) ∧
      ∃ l ∈ railMultiManifest.links, l.src = .switch (4 + p) ∧ l.dst = .switch a := by
    decide +kernel
  rintro u v (⟨g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, p, ha, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · exact (hG g hg).1
  · exact (hG g hg).2
  · exact (hS a ha p hp).1
  · exact (hS a ha p hp).2

/-- `verifyFabric` accepts the committed fabric with any flows. -/
theorem rail_fabric (m : Manifest) (hPol : m.policy = railMultiManifest.policy)
    (hTopo : m.topology = railMultiManifest.topology) (hHosts : m.hosts = railMultiManifest.hosts)
    (hLinks : m.links = railMultiManifest.links) :
    ∃ fabric, verifyFabric m = .ok fabric ∧ FabricModel m (railEdge railMultiFabric) fabric := by
  apply verifyFabric_spectrumX_complete m 8 2 2 4 2 hPol hTopo
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by decide) <;>
    simp only [hHosts, hLinks]
  · decide +kernel
  · decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have h : ∀ l ∈ railMultiManifest.links, ∀ h ∈ railMultiManifest.hosts,
        (match l.src with | .switch _ => true | .host _ => false) = true →
          l.sendingLp ≠ h.hostLp := by decide +kernel
    exact fun l hl sw hs h' hh => h l hl h' hh (by rw [hs])
  · have h : ∀ l ∈ railMultiManifest.links, match l.src with
        | .host hid => ∃ h ∈ railMultiManifest.hosts, h.hostId = hid ∧ h.hostLp = l.sendingLp
        | .switch _ => True := by
      have : ∀ l ∈ railMultiManifest.links, ∀ hid ∈ List.range 8, l.src = .host hid →
          ∃ h ∈ railMultiManifest.hosts, h.hostId = hid ∧ h.hostLp = l.sendingLp := by decide +kernel
      intro l hl
      cases hs : l.src with
      | switch _ => trivial
      | host hid =>
        refine this l hl hid (List.mem_range.mpr ?_) hs
        have hb : ∀ l ∈ railMultiManifest.links, (match l.src with
          | .host hid => decide (hid < 8) | .switch _ => true) = true := by decide +kernel
        have := hb l hl
        rw [hs] at this
        exact of_decide_eq_true this
    intro l hl hid hs
    have := h l hl
    rw [hs] at this
    exact this
  · exact rail_links_sub
  · exact rail_links_cover

theorem rail_multi_sets : checkFlowSets railMultiManifest = .ok () :=
  (EndpointGuard.checkFlowSets_iff _ (by decide) (by decide)).mpr
    ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩

theorem rail_multi_ids : ∀ i (hi : i < railMultiManifest.flows.length),
    railMultiManifest.flows[i].flowId = i := by decide

theorem rail_multi_routed : ∀ i (hi : i < railMultiManifest.flows.length),
    railMultiManifest.flows[i].routed = true := by decide

/-- Positive CI trace witness: `railMultiManifest` passes `verifyFabric` and `computeFlowRoutes`,
and every flow's forward and feedback `(linkId, senderLp, remoteTargetLp)` hop sequence matches the
committed `ecmp_rail_multi_compiled_executor_accept.csv` trace — including:
- Flow 0 (`H:0 -> H:2`, same ASW `S:0`): forward `[(0,0,9),(9,9,2)]`, feedback `[(2,2,8),(8,8,0)]`
- Flow 1 (`H:0 -> H:4`, ord 0): forward crosses PSW 5 (`11 -> 30`), feedback crosses PSW 5 (`19 -> 28`)
- Flow 2 (`H:0 -> H:4`, ord 1, asymmetric): forward crosses PSW 4 (`10 -> 26`), feedback crosses PSW 5 (`19 -> 28`)
- Flow 3 (`H:0 -> H:4`, ord 2): forward crosses PSW 4 (`10 -> 26`), feedback crosses PSW 4 (`18 -> 24`)
- Flow 4 (`H:0 -> H:4`, ord 3, asymmetric): forward crosses PSW 4 (`10 -> 26`), feedback crosses PSW 5 (`19 -> 28`) -/
theorem rail_multi_trace_witness :
    ∃ fabric routes cache,
      verifyFabric railMultiManifest = .ok fabric ∧
      computeFlowRoutes railMultiManifest fabric = .ok (routes, cache) ∧
      ((routes.get? 0).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 9), (9, 9, 2)], [(2, 2, 8), (8, 8, 0)]) ∧
      ((routes.get? 1).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 11), (11, 11, 30), (30, 30, 16), (16, 16, 4)],
              [(4, 4, 19), (19, 19, 28), (28, 28, 8), (8, 8, 0)]) ∧
      ((routes.get? 2).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 10), (10, 10, 26), (26, 26, 16), (16, 16, 4)],
              [(4, 4, 19), (19, 19, 28), (28, 28, 8), (8, 8, 0)]) ∧
      ((routes.get? 3).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 10), (10, 10, 26), (26, 26, 16), (16, 16, 4)],
              [(4, 4, 18), (18, 18, 24), (24, 24, 8), (8, 8, 0)]) ∧
      ((routes.get? 4).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
        some ([(0, 0, 10), (10, 10, 26), (26, 26, 16), (16, 16, 4)],
              [(4, 4, 19), (19, 19, 28), (28, 28, 8), (8, 8, 0)]) := by
  obtain ⟨fabric, hV, hModel⟩ := rail_fabric _ rfl rfl rfl rfl
  obtain ⟨hIff, hAgree⟩ := computeFlowRoutes_spectrumX_iff railMultiManifest 8 2 2 4 2 fabric rfl rfl
    hV (by decide) rail_multi_sets rail_multi_ids
  cases hSpec : railMultiFabric.routes (fun _ => 0) (railFlowRequests railMultiManifest.flows) with
  | none => exact absurd (congrArg Option.isSome hSpec) (by decide +kernel)
  | some out =>
    obtain ⟨rs, t'⟩ := out
    have hOk : (computeFlowRoutes railMultiManifest fabric).isOk = true := hIff.mpr (by
      rw [show (⟨8, 2, 2, 2⟩ : Fabric) = railMultiFabric from rfl, hSpec]; rfl)
    cases hC : computeFlowRoutes railMultiManifest fabric with
    | error e => rw [hC] at hOk; cases hOk
    | ok res =>
      obtain ⟨routes, cache⟩ := res
      obtain ⟨_, hFlows⟩ := hAgree routes cache rs t' hC hSpec
      have hTraces : (match railMultiFabric.routes (fun _ => 0)
            (railFlowRequests railMultiManifest.flows) with
          | some out => decide ((railMultiManifest.flows.zip out.1).map (fun x =>
              (trace railMultiManifest x.2.1 x.1.dstHost,
                trace railMultiManifest x.2.2 x.1.srcHost)) =
              railMultiHops.map fun x => (some x.1, some x.2))
          | none => false) = true := by decide +kernel
      rw [hSpec] at hTraces
      have hAt : ∀ i a b, railMultiHops[i]? = some (a, b) →
          ((routes.get? i).map fun r => (hopTriples r.forwardHops, hopTriples r.reverseHops)) =
            some (a, b) := fun i a b => traces_found (routes := routes.get?) hModel
        (by decide +kernel) rail_links_sub (fun i hi => by
          have hF := hFlows i hi
          simp only [rail_multi_routed i hi, ↓reduceIte] at hF
          obtain ⟨er, hG, _, _, hFwd, hRev⟩ := hF
          exact ⟨er, hG, hFwd, hRev⟩) (of_decide_eq_true hTraces)
      exact ⟨fabric, routes, cache, hV, hC, hAt 0 _ _ rfl, hAt 1 _ _ rfl, hAt 2 _ _ rfl,
        hAt 3 _ _ rfl, hAt 4 _ _ rfl⟩

/-- Bridge instantiation on `railMultiManifest`: LeanGuard's verified routes agree with
`RailSpec.Fabric.routes` on every flow of the committed CI trace. -/
theorem rail_multi_bridge_instantiated :
    ∃ fabric routes cache rs t',
      verifyFabric railMultiManifest = .ok fabric ∧
      computeFlowRoutes railMultiManifest fabric = .ok (routes, cache) ∧
      railMultiFabric.routes (fun _ => 0) (railFlowRequests railMultiManifest.flows) = some (rs, t') ∧
      rs.length = 5 ∧
      ∀ i (hi : i < railMultiManifest.flows.length),
        let fl := railMultiManifest.flows[i]
        ∃ er, routes.get? i = some er ∧
          ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er := by
  obtain ⟨fabric, routes, cache, hV, hC, _⟩ := rail_multi_trace_witness
  have hNodes : railMultiFabric.gpus + railMultiFabric.servers + railMultiFabric.asws < RailSpec.word := by
    decide
  have hFs := rail_multi_sets
  obtain ⟨hIff, hAgree⟩ :=
    computeFlowRoutes_spectrumX_iff railMultiManifest 8 2 2 4 2 fabric rfl rfl hV hNodes hFs rail_multi_ids
  have hOk : (computeFlowRoutes railMultiManifest fabric).isOk = true := by rw [hC]; rfl
  obtain ⟨⟨rs, t'⟩, hSpec⟩ := Option.isSome_iff_exists.mp (hIff.mp hOk)
  obtain ⟨hLen, hFlows⟩ := hAgree routes cache rs t' hC hSpec
  refine ⟨fabric, routes, cache, rs, t', hV, hC, hSpec, hLen, fun i hi => ?_⟩
  have hF := hFlows i hi
  simp only [rail_multi_routed i hi, ↓reduceIte] at hF
  exact hF

/-- Negative perturbed-PSW check: Flow 1 (`H:0 -> H:4`, ord 0) selects PSW 5 (`link 11 -> 30`);
sending it across PSW 4 (`link 10 -> 26`) disagrees with the verified `ExpectedFlowRoutes`. -/
theorem rail_multi_perturbed_psw_rejected :
    ∃ fabric routes cache,
      verifyFabric railMultiManifest = .ok fabric ∧
      computeFlowRoutes railMultiManifest fabric = .ok (routes, cache) ∧
      ((routes.get? 1).map fun r => hopTriples r.forwardHops) ≠
        some [(0, 0, 10), (10, 10, 26), (26, 26, 16), (16, 16, 4)] := by
  obtain ⟨fabric, routes, cache, hV, hC, _, hF1, _, _, _⟩ := rail_multi_trace_witness
  refine ⟨fabric, routes, cache, hV, hC, ?_⟩
  intro hEq
  cases hG : routes.get? 1 with
  | none => rw [hG] at hF1; cases hF1
  | some r =>
    rw [hG] at hF1 hEq
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hF1 hEq
    rw [hF1.1] at hEq
    cases hEq

/-- Negative out-of-bounds endpoint check: a routed flow targeting non-GPU host `8` is rejected
by BOTH `computeFlowRoutes` and `RailSpec.Fabric.routes`. -/
def railBadEndpointManifest : Manifest :=
  { railMultiManifest with
    flows := [⟨0, true, 0, 8, .explicit 0 0, some tcpReno2k, 42⟩] }

theorem rail_bad_endpoint_both_reject :
    railMultiFabric.routes (fun _ => 0) (railFlowRequests railBadEndpointManifest.flows) = none ∧
    (match verifyFabric railBadEndpointManifest with
     | .ok fabric => (computeFlowRoutes railBadEndpointManifest fabric).isOk = false
     | .error _ => False) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨fabric, hV, _⟩ := rail_fabric railBadEndpointManifest rfl rfl rfl rfl
  rw [hV]
  have hIff := (computeFlowRoutes_spectrumX_iff railBadEndpointManifest 8 2 2 4 2 fabric rfl rfl hV
    (by decide) ((EndpointGuard.checkFlowSets_iff _ (by decide) (by decide)).mpr
      ⟨by decide, Or.inl ⟨by decide, rfl⟩⟩) (by decide)).1
  exact Bool.eq_false_iff.mpr fun h => absurd (hIff.mp h) (by decide)

end RailGuardWitness
