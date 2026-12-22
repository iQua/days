import Proof.Rail.Guard
import Proof.Shortest.GuardColumns

/-!
# The row comparison on Spectrum-X fabrics

`checkRows_spectrumX_iff` states when LeanGuard accepts a log under the SimAI policy: the
specification routes the flows, every start row follows its route, and the checks that do not
concern routes hold. `checkRoutes_spectrumX_iff` states the same for a run's flow table.
-/

namespace RailGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestGuard RailSpec

open private verifyFabric computeReverseDistances computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

open private routed_step CacheInv from Proof.Rail.Guard

/-- The checker hands on exact distances and no route for an undeclared flow. -/
theorem computeFlowRoutes_spectrumX_rest (m : Manifest) (gpus gps npa asws psws : Nat)
    (fabric : VerifiedFabric) (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX gpus gps npa asws psws) (hVer : verifyFabric m = .ok fabric)
    (hNodes : (⟨gpus, gps, npa, psws⟩ : Fabric).gpus + (⟨gpus, gps, npa, psws⟩ : Fabric).servers +
      (⟨gpus, gps, npa, psws⟩ : Fabric).asws < RailSpec.word)
    (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i)
    {routes : Std.HashMap Nat ExpectedFlowRoutes}
    {cache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)}
    (h : computeFlowRoutes m fabric = .ok (routes, cache)) :
    Exact fabric cache ∧ ∀ k ≥ m.flows.length, routes.get? k = none := by
  obtain ⟨hV, _, hModel, hAttach, hAttachInv⟩ :=
    verifyFabric_spectrumX_sound m gpus gps npa asws psws fabric hPol hTopo hVer
  obtain ⟨step, post, hEq, h1, h2, h3, h4⟩ := routed_step m _ asws fabric hPol hTopo hV hModel
    hAttach hAttachInv hNodes hFlowSets
  rw [hEq, bind_ok_iff] at h
  obtain ⟨out, hL, hP⟩ := h
  have hInv := flow_loop (step := step) (fun i s => s.2.2.2.1 = ∅ ∧ s.2.2.2.2 = i ∧
      CacheInv fabric s.2.1 ∧ ∀ k ≥ i, s.1.get? k = none) m.flows 0 _ out (by
    rintro fl _ i ⟨r, c, o, b, e⟩ t hId ⟨hB, hI, hC, hN⟩ hS
    dsimp only at hB hI hC hN
    subst hB hI
    cases hR : fl.routed with
    | false =>
      rw [h1 fl r c o _ _ hId hR] at hS
      cases hS
      exact ⟨_, rfl, rfl, rfl, hC, fun k hk => hN k (Nat.le_of_succ_le hk)⟩
    | true =>
      by_cases hIn : fl.srcHost < gpus ∧ fl.dstHost < gpus
      · obtain ⟨er, c', hS', hC', _⟩ := h2 fl r c o _ hId hR hIn.1 hIn.2 hC
        rw [hS'] at hS
        cases hS
        refine ⟨_, rfl, rfl, rfl, hC', fun k hk => ?_⟩
        dsimp only
        rw [hm_get?_insert, beq_false_of_ne (Nat.ne_of_lt hk)]
        exact hN k (Nat.le_of_succ_le hk)
      · obtain ⟨_, he⟩ := h3 fl r c o _ hId hR hIn
        rw [he] at hS; cases hS)
    (fun j hj => by rw [hContig j hj, Nat.zero_add])
    ⟨rfl, rfl, fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h,
      fun _ _ => by simp [Std.HashMap.get?_eq_getElem?]⟩ hL
  rw [h4 out hInv.1] at hP
  cases hP
  exact ⟨hInv.2.2.1, by simpa using hInv.2.2.2⟩

private theorem dist_switch (f : Fabric) (hV : SpectrumXValid f) {s d : Nat} (hs : s < f.gpus)
    (hd : d < f.gpus) (hNe : s ≠ d) :
    MinDist (railEdge f) (.host s) (.host d) ((if f.aswOf s = f.aswOf d then 1 else 3) + 1) := by
  refine minDist_host (a := f.aswOf s) (fun x => ⟨?_, ?_⟩) hNe ?_
  · rintro (⟨g, _, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
    · cases h1; exact h2
    · cases h1
    · cases h1
    · cases h1
  · rintro rfl
    exact Or.inl ⟨s, hs, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases h : f.aswOf s = f.aswOf d
    · rw [ite_eq_left h, h]; exact rail_minDist_asw_dst f d hd
    · rw [ite_eq_right h]
      exact rail_minDist_other_asw f hV d _ hd (aswOf_lt f hV.per_pos hV.nics_pos s hs) h

private theorem data_length (f : Fabric) (s d k : Nat) :
    (f.dataPath s d k).length = if f.aswOf s = f.aswOf d then 1 else 3 := by
  unfold Fabric.dataPath
  dsimp only
  split <;> rfl

private theorem feedback_length (f : Fabric) (s d k : Nat) :
    (f.feedbackPath s d k).length = if f.aswOf d = f.aswOf s then 1 else 3 := by
  unfold Fabric.feedbackPath
  dsimp only
  by_cases h : f.aswOf s = f.aswOf d
  · rw [ite_eq_left h, ite_eq_left h.symm]; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; rfl

/-- A routed flow joins two GPUs, and its links run along the data and feedback paths. -/
theorem routes_at (f : Fabric) : ∀ (flows : List FlowDecl) (t t' : Counts) (rs : SpecRoutes),
    f.routes t (railFlowRequests flows) = some (rs, t') →
    ∀ i (hi : i < flows.length), flows[i].routed = true →
      flows[i].srcHost < f.gpus ∧ flows[i].dstHost < f.gpus ∧
      ∃ k, rs[i]! = (links flows[i].srcHost flows[i].dstHost (f.dataPath flows[i].srcHost flows[i].dstHost k),
        links flows[i].dstHost flows[i].srcHost (f.feedbackPath flows[i].srcHost flows[i].dstHost k))
  | [], _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | fl :: flows, t, t', rs, h, i, hi, hR => by
    cases hF : fl.routed with
    | false =>
      simp only [railFlowRequests, List.map_cons, hF, Bool.false_eq_true, ↓reduceIte, Fabric.routes,
        Option.map_eq_some_iff] at h
      obtain ⟨⟨rs', _⟩, hr, he⟩ := h
      cases he
      cases i with
      | zero => rw [List.getElem_cons_zero, hF] at hR; cases hR
      | succ i => exact routes_at f flows t _ rs' hr i (Nat.lt_of_succ_lt_succ hi) hR
    | true =>
      by_cases hIn : fl.srcHost < f.gpus ∧ fl.dstHost < f.gpus
      · simp only [railFlowRequests, List.map_cons, hF, ↓reduceIte, Fabric.routes, hIn, and_self,
          Option.map_eq_some_iff] at h
        obtain ⟨⟨rs', _⟩, hr, he⟩ := h
        cases he
        cases i with
        | zero => exact ⟨hIn.1, hIn.2, _, rfl⟩
        | succ i => exact routes_at f flows _ _ rs' hr i (Nat.lt_of_succ_lt_succ hi) hR
      · simp only [railFlowRequests, List.map_cons, hF, ↓reduceIte, Fabric.routes, hIn,
          reduceCtorEq] at h

/-- The checker derives routes exactly when the specification does, and stores the same ones. -/
theorem spectrumX_stored (m : Manifest) (gpus gps npa asws psws : Nat)
    (fabric : VerifiedFabric) (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX gpus gps npa asws psws) (hVer : verifyFabric m = .ok fabric)
    (hNodes : (⟨gpus, gps, npa, psws⟩ : Fabric).gpus + (⟨gpus, gps, npa, psws⟩ : Fabric).servers +
      (⟨gpus, gps, npa, psws⟩ : Fabric).asws < RailSpec.word)
    (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i) :
    ((⟨gpus, gps, npa, psws⟩ : Fabric).routes (fun _ => 0) (railFlowRequests m.flows) = none →
      ¬ ∃ out, computeFlowRoutes m fabric = .ok out) ∧
    ∀ rs t', (⟨gpus, gps, npa, psws⟩ : Fabric).routes (fun _ => 0) (railFlowRequests m.flows) =
        some (rs, t') →
      ∃ routes cache, computeFlowRoutes m fabric = .ok (routes, cache) ∧ Exact fabric cache ∧
        Stored fabric m.flows rs routes := by
  obtain ⟨hIff, hAgree⟩ := computeFlowRoutes_spectrumX_iff m gpus gps npa asws psws fabric hPol hTopo hVer hNodes hFlowSets hContig
  refine ⟨fun hN ⟨out, hC⟩ => ?_, fun rs t' hSpec => ?_⟩
  · have := hIff.mp (by rw [hC]; rfl)
    rw [hN] at this; cases this
  · cases hC : computeFlowRoutes m fabric with
    | error e =>
      have := hIff.mpr (by rw [hSpec]; rfl)
      rw [hC] at this; cases this
    | ok out =>
      obtain ⟨hSize, hEach⟩ := hAgree out.1 out.2 rs t' hC hSpec
      obtain ⟨hExact, hOut⟩ := computeFlowRoutes_spectrumX_rest m gpus gps npa asws psws fabric hPol
        hTopo hVer hNodes hFlowSets hContig hC
      exact ⟨out.1, out.2, rfl, hExact, ⟨hSize, hOut, hEach⟩⟩

/-- LeanGuard accepts a log of a verified Spectrum-X manifest exactly when the specification routes
the flows and every start row follows the specification's route, given the checks in `Accepted` that
do not concern routes. Routed flows join different hosts, as in every scenario that Days compiles. -/
theorem checkRows_spectrumX_iff (m : Manifest) (gpus gps npa asws psws : Nat)
    (fabric : VerifiedFabric) (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX gpus gps npa asws psws) (hVer : verifyFabric m = .ok fabric)
    (hNodes : (⟨gpus, gps, npa, psws⟩ : Fabric).gpus + (⟨gpus, gps, npa, psws⟩ : Fabric).servers +
      (⟨gpus, gps, npa, psws⟩ : Fabric).asws < RailSpec.word)
    (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i)
    (hApart : ∀ fl ∈ m.flows, fl.routed = true → fl.srcHost ≠ fl.dstHost)
    (records : List EventRecord) :
    checkRows m records = .ok () ↔ ∃ rs t', (⟨gpus, gps, npa, psws⟩ : Fabric).routes (fun _ => 0)
      (railFlowRequests m.flows) = some (rs, t') ∧ Accepted m rs records := by
  set f : Fabric := ⟨gpus, gps, npa, psws⟩
  obtain ⟨hV, _, hModel, _, _⟩ :=
    verifyFabric_spectrumX_sound m gpus gps npa asws psws fabric hPol hTopo hVer
  obtain ⟨hNone, hSome⟩ := spectrumX_stored m gpus gps npa asws psws fabric hPol hTopo hVer hNodes hFlowSets hContig
  cases hSpec : f.routes (fun _ => 0) (railFlowRequests m.flows) with
  | none =>
    exact ⟨fun h => absurd (checkRows_computes hVer h) (hNone hSpec), fun ⟨_, _, h, _⟩ => (by cases h)⟩
  | some p =>
    obtain ⟨rs, t'⟩ := p
    obtain ⟨routes, cache, hC, hExact, hStored⟩ := hSome rs t' hSpec
    have hShort : ShortRoutes (railEdge f) m.flows rs := by
      intro i hi hR
      obtain ⟨hs, hd, k, hk⟩ := routes_at f m.flows _ _ rs hSpec i hi hR
      have hNe := hApart _ (List.getElem_mem hi) hR
      refine ⟨_, _, ?_, ?_, hk, ?_, ?_, ⟨_, Or.inl ⟨_, hs, Or.inl ⟨rfl, rfl⟩⟩⟩,
        ⟨_, Or.inl ⟨_, hd, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
      · intro h; have := congrArg List.length h; rw [data_length] at this; split at this <;> cases this
      · intro h; have := congrArg List.length h; rw [feedback_length] at this; split at this <;> cases this
      · rw [data_length]; exact dist_switch f hV hs hd hNe
      · rw [feedback_length]; exact dist_switch f hV hd hs (Ne.symm hNe)
    rw [checkRows_iff_spec hVer hModel hC hExact hStored hShort records]
    constructor
    · exact fun h => ⟨rs, t', rfl, h⟩
    · rintro ⟨_, _, h, h'⟩; cases h; exact h'

/-- LeanGuard accepts the flow and link tables of a run on a verified Spectrum-X manifest exactly
when the specification routes the flows, every flow row lists the specification's routes, and the
link table joins. -/
theorem checkRoutes_spectrumX_iff (m : Manifest) (gpus gps npa asws psws : Nat)
    (fabric : VerifiedFabric) (hPol : m.policy = .simAiEcmp)
    (hTopo : m.topology = .spectrumX gpus gps npa asws psws) (hVer : verifyFabric m = .ok fabric)
    (hNodes : (⟨gpus, gps, npa, psws⟩ : Fabric).gpus + (⟨gpus, gps, npa, psws⟩ : Fabric).servers +
      (⟨gpus, gps, npa, psws⟩ : Fabric).asws < RailSpec.word)
    (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i)
    (csv rawFlows rawLinks : String) (seed : Nat) (hParse : parseManifestCsv csv = .ok m)
    (net : Network) :
    checkRoutes csv rawFlows rawLinks seed = .ok net ↔ m.seed = seed ∧ ∃ rs t',
      (⟨gpus, gps, npa, psws⟩ : Fabric).routes (fun _ => 0) (railFlowRequests m.flows) = some (rs, t') ∧
        Joined m fabric rs rawFlows rawLinks net := by
  obtain ⟨_, _, hModel, _, _⟩ :=
    verifyFabric_spectrumX_sound m gpus gps npa asws psws fabric hPol hTopo hVer
  obtain ⟨hNone, hSome⟩ := spectrumX_stored m gpus gps npa asws psws fabric hPol hTopo hVer hNodes hFlowSets hContig
  cases hSpec : (⟨gpus, gps, npa, psws⟩ : Fabric).routes (fun _ => 0) (railFlowRequests m.flows) with
  | none =>
    exact ⟨fun h => absurd (checkRoutes_computes hParse hVer h) (hNone hSpec),
      fun ⟨_, _, _, h, _⟩ => (by cases h)⟩
  | some p =>
    obtain ⟨rs, t'⟩ := p
    obtain ⟨routes, cache, hC, _, hStored⟩ := hSome rs t' hSpec
    rw [checkRoutes_iff_spec hParse hVer hModel hC hStored hContig net]
    refine and_congr_right fun _ => ⟨fun h => ⟨rs, t', rfl, h⟩, ?_⟩
    rintro ⟨_, _, h, h'⟩; cases h; exact h'

end RailGuard
