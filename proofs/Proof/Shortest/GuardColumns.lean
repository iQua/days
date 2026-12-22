import Proof.Shortest.GuardRows

/-!
# The route columns of the ECMP checker

`checkRoutes` joins a run's flow table with the manifest. Each flow row names its endpoints and
priorities and lists the link IDs of its route and reverse route. `checkRoutes_iff_spec` states that
the checker accepts exactly when every row names the declared flow (`Named`), its link columns are
those of the specification's route (`Listed`), and the link table joins (`joinLinks`). The CSV readers
and the link table do not depend on the routes, only on which flows have one.
-/

namespace ShortestGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog

open private verifyFabric computeFlowRoutes checkPriorities from LeanGuard.Days.EcmpEventLog

/-- The row has the declared flow's ID, endpoints and priorities. -/
def Named (fabric : VerifiedFabric) (decl : FlowDecl) (x : Nat × RunFlow) : Prop :=
  x.1 = decl.flowId ∧ fabric.hostLp.get? decl.srcHost = some x.2.source ∧
    fabric.hostLp.get? decl.dstHost = some x.2.target ∧ checkPriorities decl x.2 = .ok ()

private def ColumnsOf (routes : Std.HashMap Nat ExpectedFlowRoutes) (x : Nat × RunFlow) : Prop :=
  match routes.get? x.1 with
  | some er => x.2.route = er.forwardHops.toList.map (·.linkId) ∧
      x.2.reverse = er.reverseHops.toList.map (·.linkId)
  | none => x.2.route = [] ∧ x.2.reverse = []

/-- The checker's flow map and its virtual lanes: the endpoints of flows without a route. -/
def flowTable (runs : List (Nat × RunFlow)) : Std.HashMap Nat RunFlow :=
  runs.foldl (fun s x => s.insert x.1 x.2) ∅

def virtualLanes (routed : Nat → Bool) (runs : List (Nat × RunFlow)) : Std.HashSet (Nat × Nat) :=
  runs.foldl (fun s x => if !routed x.1 && x.2.source != x.2.target then
    s.insert (x.2.source, x.2.target) else s) ∅

private abbrev Joining := Std.HashMap Nat RunFlow × Std.HashSet (Nat × Nat) × List FlowDecl

private def after (routed : Nat → Bool) (x : Nat × RunFlow) (s : Joining) (rest : List FlowDecl) :
    Joining :=
  (s.1.insert x.1 x.2, if !routed x.1 && x.2.source != x.2.target then
    s.2.1.insert (x.2.source, x.2.target) else s.2.1, rest)

/-- `e` returns `t` exactly when `R`. -/
private def Yields {α : Type} (t : α) (R : Prop) (e : Except String α) : Prop := e = .ok t ↔ R

private theorem yields_asks {α : Type} {t : α} {R : Prop} {n : Nat} {b : Bool} {msg : String}
    {k : Unit → Except String α} (hR : R → b = true) (h : b = true → Yields t R (k ())) :
    Yields t R (LeanGuard.Shared.require n b msg >>= k) := by
  cases b
  · exact ⟨fun e => (by cases e), fun r => (by cases hR r)⟩
  · exact h rfl

private theorem flow_rows {fabric : VerifiedFabric} {routes : Std.HashMap Nat ExpectedFlowRoutes}
    {step : Nat × RunFlow → Joining → Except String (ForInStep Joining)}
    (hStep : ∀ x s d ds t, s.2.2 = d :: ds → Yields t (Named fabric d x ∧ ColumnsOf routes x ∧
      t = .yield (after (fun i => (routes.get? i).isSome) x s ds)) (step x s)) :
    ∀ (runs : List (Nat × RunFlow)) (decls : List FlowDecl), runs.length = decls.length →
      ∀ (f : Std.HashMap Nat RunFlow) (l : Std.HashSet (Nat × Nat)) (out : Joining),
      forIn runs (f, l, decls) step = .ok out ↔
        List.Forall₂ (fun d x => Named fabric d x ∧ ColumnsOf routes x) decls runs ∧
        out = (runs.foldl (fun s x => s.insert x.1 x.2) f,
          runs.foldl (fun s x => if !(routes.get? x.1).isSome && x.2.source != x.2.target then
            s.insert (x.2.source, x.2.target) else s) l, [])
  | [], [], _, f, l, out =>
    ⟨fun h => by cases h; exact ⟨.nil, rfl⟩, fun ⟨_, h⟩ => by cases h; rfl⟩
  | x :: runs, d :: decls, hLen, f, l, out => by
    rw [List.forIn_cons, bind_ok_iff]
    have hRest := fun f l => flow_rows hStep runs decls (Nat.succ.inj hLen) f l out
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨h1, h2, rfl⟩ := (hStep x _ d decls t rfl).mp ht
      obtain ⟨h3, h4⟩ := (hRest _ _).mp h
      exact ⟨.cons ⟨h1, h2⟩ h3, h4⟩
    · rintro ⟨h, h4⟩
      cases h with
      | cons h1 h3 =>
        exact ⟨_, (hStep x _ d decls _ rfl).mpr ⟨h1.1, h1.2, rfl⟩, (hRest _ _).mpr ⟨h3, h4⟩⟩
  | [], _ :: _, h, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _ => by cases h

private theorem loop_then {ρ : Type} {loop : Except String Joining} {post : Joining → Except String ρ}
    {P : Prop} {a : Std.HashMap Nat RunFlow} {b : Std.HashSet (Nat × Nat)} {net : ρ}
    (h : ∀ out, loop = .ok out ↔ P ∧ out = (a, b, []))
    {join : Std.HashMap Nat RunFlow → Std.HashSet (Nat × Nat) → Except String ρ}
    (hJ : ∀ a b, post (a, b, []) = join a b) : Yields net (P ∧ join a b = .ok net) (loop >>= post) := by
  unfold Yields
  rw [bind_ok_iff]
  constructor
  · rintro ⟨out, hL, hN⟩
    obtain ⟨hP, rfl⟩ := (h out).mp hL
    exact ⟨hP, by rw [← hJ]; exact hN⟩
  · rintro ⟨hP, hN⟩
    exact ⟨_, (h _).mpr ⟨hP, rfl⟩, by rw [hJ]; exact hN⟩

private theorem split_routes : ∃ (readFlows : String → Except String (List (Nat × RunFlow)))
    (joinLinks : Manifest → VerifiedFabric → String → Std.HashMap Nat RunFlow →
      Std.HashSet (Nat × Nat) → Except String Network),
    ∀ (csv rawFlows rawLinks : String) (seed : Nat) (m : Manifest) (fabric : VerifiedFabric)
      (routes : Std.HashMap Nat ExpectedFlowRoutes)
      (cache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)) (net : Network),
      parseManifestCsv csv = .ok m → verifyFabric m = .ok fabric →
      computeFlowRoutes m fabric = .ok (routes, cache) →
      (checkRoutes csv rawFlows rawLinks seed = .ok net ↔ m.seed = seed ∧
        ∃ runs, readFlows rawFlows = .ok runs ∧
          List.Forall₂ (fun d x => Named fabric d x ∧ ColumnsOf routes x) m.flows runs ∧
          joinLinks m fabric rawLinks (flowTable runs)
            (virtualLanes (fun i => (routes.get? i).isSome) runs) = .ok net) := by
  apply Exists.intro
  apply Exists.intro
  intro csv rawFlows rawLinks seed m fabric routes cache net hP hV hC
  show Yields net _ (checkRoutes csv rawFlows rawLinks seed)
  unfold checkRoutes
  refine GuardStep.bound hP ?_
  dsimp -zeta only
  step_let go hGo
  by_cases hSeed : m.seed = seed
  · refine GuardStep.yes (by simpa using hSeed) ?_
    rw [hGo]
    dsimp -zeta only
    refine GuardStep.bound hV ?_
    refine GuardStep.bound hC ?_
    dsimp -zeta only
    unfold Yields
    rw [bind_ok_iff]
    refine Iff.trans (exists_congr fun runs => and_congr_right fun _ => ?_)
      (and_iff_right hSeed).symm
    show Yields net _ _
    step_let join hJoin
    by_cases hLen : runs.length = m.flows.length
    · refine GuardStep.yes (by simpa using hLen) ?_
      rw [hJoin]
      dsimp -zeta only
      iterate 3 step_value
      refine loop_then (flow_rows (fabric := fabric) (routes := routes) ?_ runs m.flows hLen ∅ ∅)
        (fun _ _ => rfl)
      rintro ⟨id, f⟩ ⟨fl, la, decls⟩ d ds t hs
      dsimp only at hs
      subst hs
      dsimp -zeta only
      iterate 4 step_value
      change Yields t _ (LeanGuard.Shared.require _ _ _ >>= _)
      refine yields_asks (fun h => ?_) fun h1 => ?_
      · obtain ⟨⟨h1, h2, h3, _⟩, _⟩ := h
        dsimp only at h1 h2 h3
        rw [h1, h2, h3]; simp
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      cases hPr : checkPriorities d f with
      | error e =>
        exact ⟨fun e => (by cases e), fun h => (by have := h.1.2.2.2; rw [hPr] at this; cases this)⟩
      | ok u =>
        have hNamed : Named fabric d (id, f) := ⟨h1.1.1, h1.1.2, h1.2, hPr⟩
        refine GuardStep.bound rfl ?_
        dsimp -zeta only
        step_let keep hKeep
        have atKeep : ∀ la', ColumnsOf routes (id, f) →
            la' = (after (fun i => (routes.get? i).isSome) (id, f) (fl, la, d :: ds) ds).2.1 →
            Yields t (Named fabric d (id, f) ∧ ColumnsOf routes (id, f) ∧
              t = .yield (after (fun i => (routes.get? i).isSome) (id, f) (fl, la, d :: ds) ds))
              (keep () la') := by
          rintro la' hCol rfl
          rw [hKeep]
          exact ⟨fun h => (by cases h; exact ⟨hNamed, hCol, rfl⟩), fun h => (by rw [h.2.2]; rfl)⟩
        clear hKeep
        cases hG : routes.get? id with
        | some er =>
          have hCol : ColumnsOf routes (id, f) ↔ f.route = er.forwardHops.toList.map (·.linkId) ∧
              f.reverse = er.reverseHops.toList.map (·.linkId) := by
            unfold ColumnsOf; dsimp only; rw [hG]
          refine yields_asks (fun h => by simpa using hCol.mp h.2.1) fun h => atKeep _ ?_ ?_
          · exact hCol.mpr (by simpa using h)
          · simp only [after, hG]; rfl
        | none =>
          have hCol : ColumnsOf routes (id, f) ↔ f.route = [] ∧ f.reverse = [] := by
            unfold ColumnsOf; dsimp only; rw [hG]
          refine yields_asks (fun h => by simpa using hCol.mp h.2.1) fun h => ?_
          have hOk := hCol.mpr (by simpa using h)
          by_cases hNe : (f.source != f.target) = true
          · refine GuardStep.yes hNe ?_
            step_value
            exact atKeep _ hOk (by simp only [after, hG, hNe]; rfl)
          · refine GuardStep.no hNe ?_
            exact atKeep _ hOk (by simp only [after, hG, hNe]; rfl)
    · refine GuardStep.no (by simpa using hLen) ?_
      exact ⟨fun e => (by cases e), fun h => absurd h.1.length_eq.symm hLen⟩
  · refine GuardStep.no (by simpa using hSeed) ?_
    exact ⟨fun e => (by cases e), fun h => absurd h.1 hSeed⟩

/-- The CSV reader for the run's flow table. -/
noncomputable def readFlows : String → Except String (List (Nat × RunFlow)) := split_routes.choose

/-- The join of the run's link table with the fabric and the virtual lanes. -/
noncomputable def joinLinks : Manifest → VerifiedFabric → String → Std.HashMap Nat RunFlow →
    Std.HashSet (Nat × Nat) → Except String Network := split_routes.choose_spec.choose

/-- The row lists the link IDs of the specification's route and reverse route of flow `d`. -/
def Listed (m : Manifest) (rs : SpecRoutes) (d : FlowDecl) (x : Nat × RunFlow) : Prop :=
  if d.routed then
    (trace m (rs[d.flowId]!).1 d.dstHost).map (·.map (·.1)) = some x.2.route ∧
      (trace m (rs[d.flowId]!).2 d.srcHost).map (·.map (·.1)) = some x.2.reverse
  else x.2.route = [] ∧ x.2.reverse = []

instance (m : Manifest) (rs : SpecRoutes) (d : FlowDecl) (x : Nat × RunFlow) :
    Decidable (Listed m rs d x) := by unfold Listed; infer_instance

/-- Every row of the flow table names the declared flow and lists the specification's route. The
link table joins. -/
def Joined (m : Manifest) (fabric : VerifiedFabric) (rs : SpecRoutes) (rawFlows rawLinks : String)
    (net : Network) : Prop :=
  ∃ runs, readFlows rawFlows = .ok runs ∧
    List.Forall₂ (fun d x => Named fabric d x ∧ Listed m rs d x) m.flows runs ∧
    joinLinks m fabric rawLinks (flowTable runs)
      (virtualLanes (fun i => m.flows[i]?.any (·.routed)) runs) = .ok net

variable {m : Manifest} {fabric : VerifiedFabric} {Edge : Endpoint → Endpoint → Prop}

private theorem Stored.isSome {rs : SpecRoutes} {routes : Std.HashMap Nat ExpectedFlowRoutes}
    (h : Stored fabric m.flows rs routes) (i : Nat) :
    (routes.get? i).isSome = m.flows[i]?.any (·.routed) := by
  by_cases hi : i < m.flows.length
  · have hE := h.each i hi
    rw [List.getElem?_eq_getElem hi, Option.any_some]
    cases hR : m.flows[i].routed with
    | true => rw [hR] at hE; obtain ⟨_, hG, _⟩ := hE; rw [hG]; rfl
    | false => rw [hR] at hE; rw [hE.1]; rfl
  · rw [h.outside i (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl

private theorem Stored.columns_iff (hM : FabricModel m Edge fabric) {rs : SpecRoutes}
    {routes : Std.HashMap Nat ExpectedFlowRoutes} (h : Stored fabric m.flows rs routes)
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i) {i : Nat}
    (hi : i < m.flows.length) {x : Nat × RunFlow} (hx : x.1 = m.flows[i].flowId) :
    ColumnsOf routes x ↔ Listed m rs m.flows[i] x := by
  have hIds : ∀ hops : Array ExpectedHop,
      (some (hopTriples hops.toList)).map (·.map (·.1)) = some (hops.toList.map (·.linkId)) := by
    intro hops; simp [hopTriples, Function.comp_def]
  have hE := h.each i hi
  unfold ColumnsOf Listed
  rw [hx, hContig i hi]
  cases hR : m.flows[i].routed with
  | true =>
    rw [hR] at hE
    obtain ⟨er, hG, _, _, hF, hB⟩ := hE
    rw [hG, hF.trace hM, hB.trace hM, hIds, hIds]
    simp only [↓reduceIte, Option.some.injEq]
    exact and_congr eq_comm eq_comm
  | false => rw [hR] at hE; rw [hE.1]; simp

/-- When the checker stores the specification's routes, it accepts a run's flow and link tables
exactly when every flow row lists the specification's route and the link table joins. -/
theorem checkRoutes_iff_spec {csv rawFlows rawLinks : String} {seed : Nat} {rs : SpecRoutes}
    {routes : Std.HashMap Nat ExpectedFlowRoutes}
    {cache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)} (hP : parseManifestCsv csv = .ok m)
    (hV : verifyFabric m = .ok fabric) (hM : FabricModel m Edge fabric)
    (hC : computeFlowRoutes m fabric = .ok (routes, cache)) (hS : Stored fabric m.flows rs routes)
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i) (net : Network) :
    checkRoutes csv rawFlows rawLinks seed = .ok net ↔
      m.seed = seed ∧ Joined m fabric rs rawFlows rawLinks net := by
  rw [split_routes.choose_spec.choose_spec csv rawFlows rawLinks seed m fabric routes cache net hP hV hC,
    funext hS.isSome]
  refine and_congr_right fun _ => exists_congr fun runs => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [List.forall₂_iff_get, List.forall₂_iff_get]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => forall_congr' fun _ =>
    and_congr_right fun hN => hS.columns_iff hM hContig hi hN.1

/-- The checker accepts no tables when it cannot derive the routes. -/
theorem checkRoutes_computes {csv rawFlows rawLinks : String} {seed : Nat} {net : Network}
    (hP : parseManifestCsv csv = .ok m) (hV : verifyFabric m = .ok fabric)
    (h : checkRoutes csv rawFlows rawLinks seed = .ok net) :
    ∃ out, computeFlowRoutes m fabric = .ok out := by
  unfold checkRoutes at h
  obtain ⟨m', hP', h⟩ := (bind_ok_iff ..).mp h
  cases hP.symm.trans hP'
  dsimp only at h
  split at h
  · obtain ⟨fabric', hV', h⟩ := (bind_ok_iff ..).mp h
    cases hV.symm.trans hV'
    obtain ⟨out, hC, _⟩ := (bind_ok_iff ..).mp h
    exact ⟨out, hC⟩
  · cases h

end ShortestGuard
