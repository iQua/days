import Proof.Endpoints.Guard
import Proof.Rail.GuardRows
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

/-! ## The rows of a committed log -/

/-- The `tx_start` rows of `ecmp_rail_multi_compiled_executor_accept.csv`, in order. -/
def railMultiStarts : List TxStartRow :=
  [ startRow 2 0 6 0 0 9 0 0 "tcp_data" 1000 80 11 580 12,
    startRow 3 80 13 0 0 9 160 0 "tcp_data" 1000 160 14 660 15,
    startRow 4 160 16 0 0 11 32 1 "tcp_data" 1000 240 17 740 18,
    startRow 5 240 19 0 0 11 192 1 "tcp_data" 1000 320 20 820 21,
    startRow 6 320 22 0 0 10 64 2 "tcp_data" 1000 400 23 900 24,
    startRow 7 400 25 0 0 10 224 2 "tcp_data" 1000 480 26 980 27,
    startRow 8 480 28 0 0 10 96 3 "tcp_data" 1000 560 29 1060 30,
    startRow 9 560 31 0 0 10 256 3 "tcp_data" 1000 640 32 1140 33,
    startRow 10 580 0 9 9 2 0 0 "tcp_data" 1000 660 1 1160 2,
    startRow 11 640 34 0 0 10 128 4 "tcp_data" 1000 720 35 1220 36,
    startRow 12 660 3 9 9 2 160 0 "tcp_data" 1000 740 4 1240 5,
    startRow 13 720 37 0 0 10 288 4 "tcp_data" 1000 800 38 1300 39,
    startRow 14 740 0 11 11 30 32 1 "tcp_data" 1000 760 1 1260 2,
    startRow 15 820 3 11 11 30 192 1 "tcp_data" 1000 840 4 1340 5,
    startRow 16 900 0 10 10 26 64 2 "tcp_data" 1000 920 1 1420 2,
    startRow 17 980 3 10 10 26 224 2 "tcp_data" 1000 1000 4 1500 5,
    startRow 18 1060 6 10 10 26 96 3 "tcp_data" 1000 1080 7 1580 8,
    startRow 19 1140 9 10 10 26 256 3 "tcp_data" 1000 1160 10 1660 11,
    startRow 20 1160 0 2 2 8 2 0 "tcp_ack" 40 1164 1 1664 2,
    startRow 21 1220 12 10 10 26 128 4 "tcp_data" 1000 1240 13 1740 14,
    startRow 22 1240 3 2 2 8 34 0 "tcp_ack" 40 1244 4 1744 5,
    startRow 23 1260 0 30 30 16 32 1 "tcp_data" 1000 1280 1 1780 2,
    startRow 24 1300 15 10 10 26 288 4 "tcp_data" 1000 1320 16 1820 17,
    startRow 25 1340 3 30 30 16 192 1 "tcp_data" 1000 1360 4 1860 5,
    startRow 26 1420 0 26 26 16 64 2 "tcp_data" 1000 1440 1 1940 2,
    startRow 27 1500 3 26 26 16 224 2 "tcp_data" 1000 1520 4 2020 5,
    startRow 28 1580 6 26 26 16 96 3 "tcp_data" 1000 1600 7 2100 8,
    startRow 29 1660 9 26 26 16 256 3 "tcp_data" 1000 1680 10 2180 11,
    startRow 30 1664 0 8 8 0 2 0 "tcp_ack" 40 1668 1 2168 2,
    startRow 31 1740 12 26 26 16 128 4 "tcp_data" 1000 1760 13 2260 14,
    startRow 32 1744 3 8 8 0 34 0 "tcp_ack" 40 1748 4 2248 5,
    startRow 33 1780 0 16 16 4 32 1 "tcp_data" 1000 1860 1 2360 2,
    startRow 34 1820 15 26 26 16 288 4 "tcp_data" 1000 1840 16 2340 17,
    startRow 35 1860 3 16 16 4 192 1 "tcp_data" 1000 1940 4 2440 5,
    startRow 36 1940 6 16 16 4 64 2 "tcp_data" 1000 2020 7 2520 8,
    startRow 37 2020 9 16 16 4 224 2 "tcp_data" 1000 2100 10 2600 11,
    startRow 38 2100 12 16 16 4 96 3 "tcp_data" 1000 2180 13 2680 14,
    startRow 39 2180 15 16 16 4 256 3 "tcp_data" 1000 2260 16 2760 17,
    startRow 40 2260 18 16 16 4 128 4 "tcp_data" 1000 2340 19 2840 20,
    startRow 41 2340 21 16 16 4 288 4 "tcp_data" 1000 2420 22 2920 23,
    startRow 42 2360 0 4 4 19 4 1 "tcp_ack" 40 2364 1 2864 2,
    startRow 43 2440 3 4 4 19 36 1 "tcp_ack" 40 2444 4 2944 5,
    startRow 44 2520 6 4 4 19 68 2 "tcp_ack" 40 2524 7 3024 8,
    startRow 45 2600 9 4 4 19 100 2 "tcp_ack" 40 2604 10 3104 11,
    startRow 46 2680 12 4 4 18 132 3 "tcp_ack" 40 2684 13 3184 14,
    startRow 47 2760 15 4 4 18 164 3 "tcp_ack" 40 2764 16 3264 17,
    startRow 48 2840 18 4 4 19 196 4 "tcp_ack" 40 2844 19 3344 20,
    startRow 49 2864 0 19 19 28 4 1 "tcp_ack" 40 2865 1 3365 2,
    startRow 50 2920 21 4 4 19 228 4 "tcp_ack" 40 2924 22 3424 23,
    startRow 51 2944 3 19 19 28 36 1 "tcp_ack" 40 2945 4 3445 5,
    startRow 52 3024 6 19 19 28 68 2 "tcp_ack" 40 3025 7 3525 8,
    startRow 53 3104 9 19 19 28 100 2 "tcp_ack" 40 3105 10 3605 11,
    startRow 54 3184 0 18 18 24 132 3 "tcp_ack" 40 3185 1 3685 2,
    startRow 55 3264 3 18 18 24 164 3 "tcp_ack" 40 3265 4 3765 5,
    startRow 56 3344 12 19 19 28 196 4 "tcp_ack" 40 3345 13 3845 14,
    startRow 57 3365 0 28 28 8 4 1 "tcp_ack" 40 3366 1 3866 2,
    startRow 58 3424 15 19 19 28 228 4 "tcp_ack" 40 3425 16 3925 17,
    startRow 59 3445 3 28 28 8 36 1 "tcp_ack" 40 3446 4 3946 5,
    startRow 60 3525 6 28 28 8 68 2 "tcp_ack" 40 3526 7 4026 8,
    startRow 61 3605 9 28 28 8 100 2 "tcp_ack" 40 3606 10 4106 11,
    startRow 62 3685 0 24 24 8 132 3 "tcp_ack" 40 3686 1 4186 2,
    startRow 63 3765 3 24 24 8 164 3 "tcp_ack" 40 3766 4 4266 5,
    startRow 64 3845 12 28 28 8 196 4 "tcp_ack" 40 3846 13 4346 14,
    startRow 65 3866 6 8 8 0 4 1 "tcp_ack" 40 3870 7 4370 8,
    startRow 66 3925 15 28 28 8 228 4 "tcp_ack" 40 3926 16 4426 17,
    startRow 67 3946 9 8 8 0 36 1 "tcp_ack" 40 3950 10 4450 11,
    startRow 68 4026 12 8 8 0 68 2 "tcp_ack" 40 4030 13 4530 14,
    startRow 69 4106 15 8 8 0 100 2 "tcp_ack" 40 4110 16 4610 17,
    startRow 70 4186 18 8 8 0 132 3 "tcp_ack" 40 4190 19 4690 20,
    startRow 71 4266 21 8 8 0 164 3 "tcp_ack" 40 4270 22 4770 23,
    startRow 72 4346 24 8 8 0 196 4 "tcp_ack" 40 4350 25 4850 26,
    startRow 73 4426 27 8 8 0 228 4 "tcp_ack" 40 4430 28 4930 29 ]

/-- The bridge at the committed manifest. Every other hypothesis is discharged here. -/
theorem rail_multi_checker (records : List EventRecord) :
    ∃ rs t', railMultiFabric.routes (fun _ => 0) (railFlowRequests railMultiManifest.flows) =
        some (rs, t') ∧
      (checkRows railMultiManifest records = .ok () ↔ Accepted railMultiManifest rs records) := by
  obtain ⟨fabric, hV, _⟩ := rail_fabric _ rfl rfl rfl rfl
  have h := checkRows_spectrumX_iff railMultiManifest 8 2 2 4 2 fabric rfl rfl hV (by decide)
    rail_multi_sets rail_multi_ids (by decide) records
  cases hSpec : railMultiFabric.routes (fun _ => 0) (railFlowRequests railMultiManifest.flows) with
  | none => exact absurd (congrArg Option.isSome hSpec) (by decide +kernel)
  | some out =>
    refine ⟨out.1, out.2, rfl, h.trans ⟨?_, fun h => ⟨_, _, hSpec, h⟩⟩⟩
    rintro ⟨_, _, hR, h⟩
    cases hSpec.symm.trans hR
    exact h

private def check (xs : List TxStartRow) : Bool :=
  match railMultiFabric.routes (fun _ => 0) (railFlowRequests railMultiManifest.flows) with
  | some out => decide (Follows railMultiManifest out.1 xs)
  | none => false

/-- The committed log's start rows satisfy the route condition, so LeanGuard accepts a log with
these start rows exactly when its remaining checks do. -/
theorem rail_multi_rows_follow (records : List EventRecord) (hS : startsOf records = railMultiStarts) :
    ∃ rs t', railMultiFabric.routes (fun _ => 0) (railFlowRequests railMultiManifest.flows) =
        some (rs, t') ∧
      (checkRows railMultiManifest records = .ok () ↔
        ∃ s, summariesOf records = [s] ∧ settle records s (lengthsOf rs) = .ok ()) := by
  obtain ⟨rs, t', hSpec, h⟩ := rail_multi_checker records
  have hC : check railMultiStarts = true := by decide +kernel
  unfold check at hC
  rw [hSpec] at hC
  refine ⟨rs, t', hSpec, h.trans (and_iff_right ?_)⟩
  rw [hS]
  exact of_decide_eq_true hC

/-- Send the second hop of flow 1's first packet to the other spine switch: from leaf switch 0
over link 10 toward LP 26 instead of link 11 toward LP 30. No log with these start rows is
accepted. -/
theorem rail_multi_other_spine_rejected (records : List EventRecord)
    (hS : startsOf records = railMultiStarts.map fun r =>
      if r.payload = 32 ∧ r.egressLink = 11 then
        { r with key := { r.key with originNode := 10 }, senderLp := 10, egressLink := 10,
                 remoteTargetLp := 26 }
      else r) : checkRows railMultiManifest records ≠ .ok () := by
  obtain ⟨rs, _, hSpec, h⟩ := rail_multi_checker records
  intro hOk
  have hF := (h.mp hOk).1
  rw [hS] at hF
  have hC : check (railMultiStarts.map fun r =>
      if r.payload = 32 ∧ r.egressLink = 11 then
        { r with key := { r.key with originNode := 10 }, senderLp := 10, egressLink := 10,
                 remoteTargetLp := 26 }
      else r) = false := by decide +kernel
  unfold check at hC
  rw [hSpec] at hC
  exact of_decide_eq_false hC hF

/-- The flow table's columns for flow 2: links `0, 10, 26, 16` out and `4, 19, 28, 8` back. The other
spine switch's links are not its route. -/
theorem rail_multi_columns :
    (match railMultiFabric.routes (fun _ => 0) (railFlowRequests railMultiManifest.flows) with
      | some out =>
        decide (Listed railMultiManifest out.1 railMultiManifest.flows[2]
          (2, ⟨0, 4, 0, 0, [0, 10, 26, 16], [4, 19, 28, 8]⟩)) &&
        !decide (Listed railMultiManifest out.1 railMultiManifest.flows[2]
          (2, ⟨0, 4, 0, 0, [0, 11, 30, 16], [4, 19, 28, 8]⟩))
      | none => false) = true := by decide +kernel

end RailGuardWitness
