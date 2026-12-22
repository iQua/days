import Proof.Shortest.Guard
import Proof.Shortest.GuardStep

/-!
# `computeFlowRoutes` on shortest-path manifests

The checker first groups the routed flows by source switch, then searches once per source. It
succeeds exactly when every routed flow has attached endpoints on connected switches, and it
stores a shortest path in both directions for each of them.
-/

namespace ShortestGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestSpec

open private verifyFabric materializeHops shortestPaths computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

/-- A loop that stores one value per item succeeds exactly when every item has a value, and then
holds only those values. -/
theorem store_loop {α V : Type} (key : α → Nat) (val : α → Except String V)
    (step : α → Std.HashMap Nat V → Except String (ForInStep (Std.HashMap Nat V)))
    (hOk : ∀ x v r, val x = .ok v → step x r = .ok (.yield (r.insert (key x) v)))
    (hErr : ∀ x e r, val x = .error e → ∃ e', step x r = .error e') :
    ∀ (xs : List α) (r0 : Std.HashMap Nat V),
      ((∃ out, forIn xs r0 step = .ok out) ↔ ∀ x ∈ xs, ∃ v, val x = .ok v) ∧
      ∀ out, forIn xs r0 step = .ok out →
        (∀ k v, out.get? k = some v → r0.get? k = some v ∨ ∃ x ∈ xs, key x = k ∧ val x = .ok v) ∧
        (∀ k, (r0.get? k).isSome → (out.get? k).isSome) ∧
        (∀ x ∈ xs, (out.get? (key x)).isSome)
  | [], r0 => by
    refine ⟨⟨fun _ x hx => (List.not_mem_nil hx).elim, fun _ => ⟨r0, rfl⟩⟩, fun out h => ?_⟩
    cases h
    exact ⟨fun _ _ h => Or.inl h, fun _ h => h, fun _ hx => (List.not_mem_nil hx).elim⟩
  | x :: xs, r0 => by
    rw [List.forIn_cons]
    cases hv : val x with
    | error e =>
      obtain ⟨e', he⟩ := hErr x e r0 hv
      rw [he]
      refine ⟨⟨fun ⟨_, h⟩ => (by cases h), fun h => ?_⟩, fun _ h => (by cases h)⟩
      obtain ⟨v, h'⟩ := h x List.mem_cons_self
      rw [hv] at h'; cases h'
    | ok v =>
      rw [hOk x v r0 hv]
      obtain ⟨hIff, hOut⟩ := store_loop key val step hOk hErr xs (r0.insert (key x) v)
      refine ⟨hIff.trans ⟨fun h y hy => ?_, fun h y hy => h y (List.mem_cons_of_mem _ hy)⟩,
        fun out h => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨v, hv⟩
        · exact h y hy
      · obtain ⟨h1, h2, h3⟩ := hOut out h
        refine ⟨fun k w hk => ?_, fun k hk => h2 k ?_, fun y hy => ?_⟩
        · rcases h1 k w hk with h | ⟨y, hy, hk', hv'⟩
          · rw [hm_get?_insert] at h
            by_cases e : key x == k
            · simp only [e, ↓reduceIte, Option.some.injEq] at h
              exact Or.inr ⟨x, List.mem_cons_self, beq_iff_eq.mp e, h ▸ hv⟩
            · simp only [e, Bool.false_eq_true, ↓reduceIte] at h
              exact Or.inl h
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hk', hv'⟩
        · rw [hm_get?_insert]; split
          · rfl
          · exact hk
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact h2 _ (by rw [hm_get?_insert]; simp)
          · exact h3 y hy

/-- A nested loop over groups is one loop over the group members. -/
theorem nested_loop {α β σ : Type} (step : α → β → σ → Except String (ForInStep σ))
    (hY : ∀ a b s t, step a b s = .ok t → ∃ s', t = .yield s') :
    ∀ (xs : List (α × List β)) (s : σ),
      (forIn xs s fun x s => do
        let s ← forIn x.2 s (step x.1)
        pure (ForInStep.yield s)) =
      forIn (xs.flatMap fun x => x.2.map fun b => (x.1, b)) s fun y s => step y.1 y.2 s
  | [], s => rfl
  | (a, bs) :: xs, s => by
    have inner : ∀ (bs : List β) (s : σ),
        (forIn (bs.map (fun b => (a, b)) ++ xs.flatMap fun x => x.2.map fun b => (x.1, b)) s
          fun y s => step y.1 y.2 s) =
        (forIn bs s (step a) >>= fun s =>
          forIn (xs.flatMap fun x => x.2.map fun b => (x.1, b)) s fun y s => step y.1 y.2 s) := by
      intro bs
      induction bs with
      | nil => intro s; rfl
      | cons b bs ih =>
        intro s
        rw [List.map_cons, List.cons_append, List.forIn_cons, List.forIn_cons]
        cases h : step a b s with
        | error e => rfl
        | ok t =>
          obtain ⟨s', rfl⟩ := hY a b s t h
          exact ih s'
    rw [List.flatMap_cons, inner, List.forIn_cons]
    cases h : (forIn bs s (step a) : Except String σ) with
    | error e => rfl
    | ok s' => exact nested_loop step hY xs s'

/-- The routes of one request, as the search from `src` finds them. -/
def requestRoutes (fabric : VerifiedFabric) (adj : Std.HashMap Nat (List Nat)) (src : Nat)
    (fl : FlowDecl) (dst : Nat) : Except String ExpectedFlowRoutes :=
  match (shortestPaths adj src).get? dst with
  | none => .error ""
  | some rev => do
    let fwd ← materializeHops fabric fl.srcHost fl.dstHost rev.reverse
    let back ← materializeHops fabric fl.dstHost fl.srcHost rev
    pure ⟨fl.srcHost, fl.dstHost, fwd, back⟩

abbrev Requests := Std.HashMap Nat (List (FlowDecl × Nat))

private abbrev GroupState :=
  Std.HashMap Nat ExpectedFlowRoutes ×
  Std.HashMap Endpoint (Std.HashMap Endpoint Nat) ×
  Std.HashMap (Nat × Nat) Nat × Requests × Nat

/-- The requests grouped by source switch are exactly the routed flows. -/
def Groups (fabric : VerifiedFabric) (flows : List FlowDecl) (g : Requests) : Prop :=
  ∀ s fl d, (fl, d) ∈ g.getD s [] ↔ fl ∈ flows ∧ fl.routed = true ∧
    fabric.hostAttach.get? fl.srcHost = some s ∧ fabric.hostAttach.get? fl.dstHost = some d

def Attached (fabric : VerifiedFabric) (fl : FlowDecl) : Prop :=
  ∃ s d, fabric.hostAttach.get? fl.srcHost = some s ∧ fabric.hostAttach.get? fl.dstHost = some d

private theorem group_loop (fabric : VerifiedFabric)
    (step : FlowDecl → GroupState → Except String (ForInStep GroupState))
    (hSkip : ∀ fl r c o g i, fl.flowId = i → fl.routed = false →
      step fl (r, c, o, g, i) = .ok (.yield (r, c, o, g, i + 1)))
    (hAdd : ∀ fl r c o g i s d, fl.flowId = i → fl.routed = true →
      fabric.hostAttach.get? fl.srcHost = some s → fabric.hostAttach.get? fl.dstHost = some d →
      step fl (r, c, o, g, i) = .ok (.yield (r, c, o, g.insert s ((fl, d) :: g.getD s []), i + 1)))
    (hBad : ∀ fl r c o g i, fl.flowId = i → fl.routed = true → ¬ Attached fabric fl →
      ∃ e, step fl (r, c, o, g, i) = .error e) :
    ∀ (flows done : List FlowDecl) (g : Requests) (i : Nat), Groups fabric done g →
      (∀ j (hj : j < flows.length), flows[j].flowId = i + j) →
      ((∀ fl ∈ flows, fl.routed = true → Attached fabric fl) →
        ∃ g' n, (forIn flows (({}, {}, {}, g, i) : GroupState) step : Except String GroupState) =
          .ok ({}, {}, {}, g', n) ∧ Groups fabric (done ++ flows) g') ∧
      ((∃ out, (forIn flows (({}, {}, {}, g, i) : GroupState) step : Except String GroupState) =
          .ok out) → ∀ fl ∈ flows, fl.routed = true → Attached fabric fl)
  | [], done, g, i, hG, _ =>
    ⟨fun _ => ⟨g, i, rfl, by rwa [List.append_nil]⟩, fun _ _ h => (List.not_mem_nil h).elim⟩
  | fl :: flows, done, g, i, hG, hI => by
    have hId : fl.flowId = i := (hI 0 (Nat.succ_pos _)).trans (Nat.add_zero i)
    have hRest : ∀ j (hj : j < flows.length), flows[j].flowId = (i + 1) + j := by
      intro j hj
      have := hI (j + 1) (by simpa using Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_succ] at this
      omega
    rw [List.forIn_cons]
    cases hR : fl.routed with
    | false =>
      rw [hSkip fl _ _ _ g i hId hR]
      have hG' : Groups fabric (done ++ [fl]) g := by
        intro s fl' d
        rw [hG s fl' d, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨Or.inl h, h'⟩
        · rintro ⟨h | rfl, h'⟩
          · exact ⟨h, h'⟩
          · rw [hR] at h'; cases h'.1
      obtain ⟨h1, h2⟩ := group_loop fabric step hSkip hAdd hBad flows (done ++ [fl]) g (i + 1) hG' hRest
      rw [List.append_assoc] at h1
      refine ⟨fun h => h1 fun x hx => h x (List.mem_cons_of_mem _ hx), fun h x hx hxR => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hR] at hxR; cases hxR
      · exact h2 h x hx hxR
    | true =>
      by_cases hA : Attached fabric fl
      · obtain ⟨s, d, hs, hd⟩ := hA
        rw [hAdd fl _ _ _ g i s d hId hR hs hd]
        have hG' : Groups fabric (done ++ [fl]) (g.insert s ((fl, d) :: g.getD s [])) := by
          intro s' fl' d'
          rw [hm_getD_eq, hm_get?_insert, List.mem_append, List.mem_singleton]
          by_cases e : s = s'
          · subst e
            simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, List.mem_cons, Prod.mk.injEq,
              hG s fl' d']
            constructor
            · rintro (⟨rfl, rfl⟩ | ⟨h, h'⟩)
              · exact ⟨Or.inr rfl, hR, hs, hd⟩
              · exact ⟨Or.inl h, h'⟩
            · rintro ⟨h | rfl, h'⟩
              · exact Or.inr ⟨h, h'⟩
              · rw [hd] at h'
                exact Or.inl ⟨rfl, (Option.some.inj h'.2.2).symm⟩
          · rw [beq_false_of_ne e]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hm_getD_eq, hG s' fl' d']
            constructor
            · rintro ⟨h, h'⟩; exact ⟨Or.inl h, h'⟩
            · rintro ⟨h | rfl, h'⟩
              · exact ⟨h, h'⟩
              · rw [hs] at h'; exact absurd (Option.some.inj h'.2.1) e
        obtain ⟨h1, h2⟩ := group_loop fabric step hSkip hAdd hBad flows (done ++ [fl]) _ (i + 1) hG' hRest
        rw [List.append_assoc] at h1
        refine ⟨fun h => h1 fun x hx => h x (List.mem_cons_of_mem _ hx), fun h x hx hxR => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨s, d, hs, hd⟩
        · exact h2 h x hx hxR
      · obtain ⟨e, he⟩ := hBad fl {} {} {} g i hId hR hA
        rw [he]
        exact ⟨fun h => absurd (h fl List.mem_cons_self hR) hA, fun ⟨_, h⟩ => (by cases h)⟩

/-- A group member is found by looking up its source. -/
theorem mem_groups (g : Requests) (s : Nat) (x : FlowDecl × Nat) :
    (s, x) ∈ (g.toList.flatMap fun y => y.2.map fun b => (y.1, b)) ↔ x ∈ g.getD s [] := by
  rw [hm_getD_eq, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s', xs⟩, hM, hx⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hx
    cases e
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hM]
    exact hb
  · intro h
    cases hg : g.get? s with
    | none => rw [hg] at h; exact (List.not_mem_nil h).elim
    | some xs =>
      rw [hg] at h
      rw [Std.HashMap.get?_eq_getElem?] at hg
      exact ⟨(s, xs), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg, List.mem_map_of_mem h⟩

/-- The checker's loop body for one request. -/
private def requestStep (fabric : VerifiedFabric) (adj : Std.HashMap Nat (List Nat)) (src : Nat)
    (x : FlowDecl × Nat) (routes : Std.HashMap Nat ExpectedFlowRoutes) :
    Except String (ForInStep (Std.HashMap Nat ExpectedFlowRoutes)) := do
  let some rev := (shortestPaths adj src).get? x.2
    | throw s!"flow {x.1.flowId} has no path from {src} to {x.2}"
  let fwd ← materializeHops fabric x.1.srcHost x.1.dstHost rev.reverse
  let back ← materializeHops fabric x.1.dstHost x.1.srcHost rev
  pure (.yield (routes.insert x.1.flowId ⟨x.1.srcHost, x.1.dstHost, fwd, back⟩))

private theorem requestStep_ok {fabric : VerifiedFabric} {adj : Std.HashMap Nat (List Nat)}
    {src : Nat} {x : FlowDecl × Nat} {v : ExpectedFlowRoutes}
    (r : Std.HashMap Nat ExpectedFlowRoutes) (h : requestRoutes fabric adj src x.1 x.2 = .ok v) :
    requestStep fabric adj src x r = .ok (.yield (r.insert x.1.flowId v)) := by
  unfold requestRoutes at h
  unfold requestStep
  cases hp : (shortestPaths adj src).get? x.2 with
  | none => rw [hp] at h; cases h
  | some rev =>
    rw [hp] at h
    dsimp only at h ⊢
    cases hf : materializeHops fabric x.1.srcHost x.1.dstHost rev.reverse with
    | error e => rw [hf] at h; cases h
    | ok fwd =>
      cases hb : materializeHops fabric x.1.dstHost x.1.srcHost rev with
      | error e => rw [hf, hb] at h; cases h
      | ok back => rw [hf, hb] at h; cases h; rfl

private theorem requestStep_error {fabric : VerifiedFabric} {adj : Std.HashMap Nat (List Nat)}
    {src : Nat} {x : FlowDecl × Nat} {e : String}
    (r : Std.HashMap Nat ExpectedFlowRoutes) (h : requestRoutes fabric adj src x.1 x.2 = .error e) :
    ∃ e', requestStep fabric adj src x r = .error e' := by
  unfold requestRoutes at h
  unfold requestStep
  cases hp : (shortestPaths adj src).get? x.2 with
  | none => exact ⟨_, rfl⟩
  | some rev =>
    rw [hp] at h
    dsimp only at h ⊢
    cases hf : materializeHops fabric x.1.srcHost x.1.dstHost rev.reverse with
    | error e => exact ⟨_, rfl⟩
    | ok fwd =>
      cases hb : materializeHops fabric x.1.dstHost x.1.srcHost rev with
      | error e => exact ⟨_, rfl⟩
      | ok back => rw [hf, hb] at h; cases h

private theorem requestStep_yields {fabric : VerifiedFabric} {adj : Std.HashMap Nat (List Nat)}
    (src : Nat) (x : FlowDecl × Nat) (r : Std.HashMap Nat ExpectedFlowRoutes)
    (t : ForInStep (Std.HashMap Nat ExpectedFlowRoutes))
    (h : requestStep fabric adj src x r = .ok t) : ∃ r', t = .yield r' := by
  cases hv : requestRoutes fabric adj src x.1 x.2 with
  | ok v => rw [requestStep_ok r hv] at h; cases h; exact ⟨_, rfl⟩
  | error e =>
    obtain ⟨e', he⟩ := requestStep_error r hv
    rw [he] at h; cases h

private def adjStep (x : Endpoint × List Endpoint) (adj : Std.HashMap Nat (List Nat)) :
    Std.HashMap Nat (List Nat) :=
  match x.1 with
  | .switch u => adj.insert u ((x.2.filterMap fun
      | .host _ => none
      | .switch v => some v).mergeSort (· ≥ ·))
  | _ => adj

/-- The checker's adjacency loop, in `Except`, is `switchAdjOf`. -/
private theorem adj_loop (fwdAdj : Std.HashMap Endpoint (List Endpoint)) :
    (forIn fwdAdj (∅ : Std.HashMap Nat (List Nat)) (fun x adj =>
      match x.1 with
      | .switch u =>
        let vs := x.2.filterMap fun
          | .host _ => none
          | .switch v => some v
        pure (ForInStep.yield (adj.insert u (vs.mergeSort (· ≥ ·))))
      | _ => pure (ForInStep.yield adj)) : Except String _) = .ok (switchAdjOf fwdAdj) := by
  have hE : ∀ (xs : List (Endpoint × List Endpoint)) (adj : Std.HashMap Nat (List Nat)),
      (forIn xs adj (fun x adj =>
        match x.1 with
        | .switch u =>
          let vs := x.2.filterMap fun
            | .host _ => none
            | .switch v => some v
          pure (ForInStep.yield (adj.insert u (vs.mergeSort (· ≥ ·))))
        | _ => pure (ForInStep.yield adj)) : Except String _) =
        .ok (xs.foldl (fun adj x => adjStep x adj) adj) := by
    intro xs
    induction xs with
    | nil => intro adj; rfl
    | cons x xs ih =>
      intro adj
      obtain ⟨ep, ns⟩ := x
      rw [List.forIn_cons, List.foldl_cons]
      cases ep with
      | host _ => exact ih adj
      | switch u => exact ih _
  have hI : ∀ (xs : List (Endpoint × List Endpoint)) (adj : Std.HashMap Nat (List Nat)),
      (forIn xs adj (fun x adj =>
        match x.1 with
        | .switch u =>
          let vs := x.2.filterMap fun
            | .host _ => none
            | .switch v => some v
          pure (ForInStep.yield (adj.insert u (vs.mergeSort (· ≥ ·))))
        | _ => pure (ForInStep.yield adj)) : Id _) =
        xs.foldl (fun adj x => adjStep x adj) adj := by
    intro xs
    induction xs with
    | nil => intro adj; rfl
    | cons x xs ih =>
      intro adj
      obtain ⟨ep, ns⟩ := x
      rw [List.forIn_cons, List.foldl_cons]
      cases ep with
      | host _ => exact ih adj
      | switch u => exact ih _
  rw [Std.HashMap.forIn_eq_forIn_toList, hE]
  refine congrArg Except.ok ?_
  unfold switchAdjOf
  dsimp only
  rw [Std.HashMap.forIn_eq_forIn_toList]
  exact (hI _ _).symm

private def requestsOf (g : Requests) : List (Nat × FlowDecl × Nat) :=
  g.toList.flatMap fun y => y.2.map fun b => (y.1, b)

/-- `computeFlowRoutes` is the grouping loop followed by one loop over the requests. -/
private theorem route_loops (m : Manifest) (fabric : VerifiedFabric)
    (hPol : m.policy = .shortestPath) (hFlowSets : checkFlowSets m = .ok ()) :
    ∃ (step : FlowDecl → GroupState → Except String (ForInStep GroupState))
      (post : GroupState →
        Except String (Std.HashMap Nat ExpectedFlowRoutes × Std.HashMap Endpoint (Std.HashMap Endpoint Nat))),
      computeFlowRoutes m fabric = (forIn m.flows (({}, {}, {}, ∅, 0) : GroupState) step >>= post) ∧
      (∀ fl r c o g i, fl.flowId = i → fl.routed = false →
        step fl (r, c, o, g, i) = .ok (.yield (r, c, o, g, i + 1))) ∧
      (∀ fl r c o g i s d, fl.flowId = i → fl.routed = true →
        fabric.hostAttach.get? fl.srcHost = some s → fabric.hostAttach.get? fl.dstHost = some d →
        step fl (r, c, o, g, i) = .ok (.yield (r, c, o, g.insert s ((fl, d) :: g.getD s []), i + 1))) ∧
      (∀ fl r c o g i, fl.flowId = i → fl.routed = true → ¬ Attached fabric fl →
        ∃ e, step fl (r, c, o, g, i) = .error e) ∧
      (∀ g n, post ({}, {}, {}, g, n) =
        (forIn (requestsOf g) ({} : Std.HashMap Nat ExpectedFlowRoutes)
          (fun y s => requestStep fabric (switchAdjOf fabric.fwdAdj) y.1 y.2 s) >>=
            fun r => .ok (r, {}))) := by
  have hReq : ∀ (fl : FlowDecl) msg, LeanGuard.Shared.require fl.line
      (decide (fl.flowId = fl.flowId)) msg = .ok () := by simp [LeanGuard.Shared.require]
  unfold computeFlowRoutes
  rw [hFlowSets]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · intro fl r c o g i hId hR
    subst hId
    refine GuardStep.bound (Q := (· = _)) (a := ()) (hReq _ _) ?_
    dsimp -zeta only
    step_value
    exact GuardStep.yes (P := (· = _)) (by rw [hR]; rfl) rfl
  · intro fl r c o g i s d hId hR hs hd
    subst hId
    refine GuardStep.bound (Q := (· = _)) (a := ()) (hReq _ _) ?_
    dsimp -zeta only
    step_value
    refine GuardStep.no (P := (· = _)) (by rw [hR]; decide) ?_
    rw [hs, hd]
    dsimp -zeta only
    exact GuardStep.yes (P := (· = _)) (by rw [hPol]; decide) rfl
  · intro fl r c o g i hId hR hA
    subst hId
    refine GuardStep.bound (Q := GuardStep.Fails) (a := ()) (hReq _ _) ?_
    dsimp -zeta only
    step_value
    refine GuardStep.no (P := GuardStep.Fails) (by rw [hR]; decide) ?_
    cases hs : fabric.hostAttach.get? fl.srcHost with
    | none => exact GuardStep.fails _
    | some s =>
      cases hd : fabric.hostAttach.get? fl.dstHost with
      | none => exact GuardStep.fails _
      | some d => exact absurd ⟨s, d, hs, hd⟩ hA
  · intro g n
    have hNested := nested_loop (requestStep fabric (switchAdjOf fabric.fwdAdj)) requestStep_yields
    have hSearch : ∀ (s : Std.HashMap Nat ExpectedFlowRoutes),
        (forIn g s fun x s => do
          let s ← forIn x.2 s (requestStep fabric (switchAdjOf fabric.fwdAdj) x.1)
          pure (ForInStep.yield s)) =
        forIn (requestsOf g) s
          (fun y s => requestStep fabric (switchAdjOf fabric.fwdAdj) y.1 y.2 s) := by
      intro s
      rw [Std.HashMap.forIn_eq_forIn_toList]
      exact hNested g.toList s
    dsimp -zeta only
    iterate 7 step_value
    step_let search hs
    by_cases hE : g.isEmpty = true
    · have hL : g.toList = [] := by
        have := Std.HashMap.isEmpty_toList (m := g)
        rw [hE] at this
        exact List.isEmpty_iff.mp this
      refine GuardStep.no (P := (· = _)) (by simp [hE]) ?_
      rw [requestsOf, hL]
      subst hs
      dsimp -zeta only
      rw [Std.HashMap.forIn_eq_forIn_toList, hL]
      rfl
    · refine GuardStep.yes (P := (· = _)) (by simp [hE]) ?_
      refine GuardStep.bound (Q := (· = _)) (a := switchAdjOf fabric.fwdAdj) ?_ ?_
      · exact adj_loop fabric.fwdAdj
      · subst hs
        exact congrArg (fun e : Except String (Std.HashMap Nat ExpectedFlowRoutes) =>
          e >>= fun r => .ok (r, ({} : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)))) (hSearch ∅)

/-- The hops follow the spec's links along `path`, ending at `dst`'s LP. -/
def FollowsPath (fabric : VerifiedFabric) (src dst : Nat) (path : List Nat)
    (hops : Array ExpectedHop) : Prop :=
  ∃ links lp, ((RailSpec.links src dst path).map fun p => (endpointOf p.1, endpointOf p.2)).mapM
      fabric.linkByEndpoints.get? = some links ∧
    fabric.hostLp.get? dst = some lp ∧ hops.toList = expectedHopsOf links lp

/-- End-to-end shortest-path bridge: the checker accepts the routing inputs exactly when every
routed flow joins two attached hosts whose switches are connected, and then it stores, for each of
them, one path that is shortest in both directions, and nothing for the other flows. -/
theorem computeFlowRoutes_shortestPath_iff (m : Manifest) (count : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .shortestPath) (hTopo : m.topology = .graph count)
    (hUntagged : UntaggedSwitchLinks m count) (hVer : verifyFabric m = .ok fabric)
    (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i) :
    let g := graphOf m count
    ((∃ out, computeFlowRoutes m fabric = .ok out) ↔ ∀ fl ∈ m.flows, fl.routed = true →
      ∃ s d, fabric.hostAttach.get? fl.srcHost = some s ∧
        fabric.hostAttach.get? fl.dstHost = some d ∧ ¬ Disconnected g s d) ∧
    ∀ routes cache, computeFlowRoutes m fabric = .ok (routes, cache) →
      ∀ i (hi : i < m.flows.length),
        let fl := m.flows[i]
        if fl.routed then
          ∃ er s d path, routes.get? i = some er ∧
            fabric.hostAttach.get? fl.srcHost = some s ∧ fabric.hostAttach.get? fl.dstHost = some d ∧
            Shortest g s d path ∧ Shortest g d s path.reverse ∧
            er.srcHost = fl.srcHost ∧ er.dstHost = fl.dstHost ∧
            FollowsPath fabric fl.srcHost fl.dstHost path er.forwardHops ∧
            FollowsPath fabric fl.dstHost fl.srcHost path.reverse er.reverseHops
        else routes.get? i = none := by
  intro g
  obtain ⟨step, post, hEq, hSkip, hAdd, hBad, hPost⟩ := route_loops m fabric hPol hFlowSets
  obtain ⟨hGo, hBack⟩ := group_loop fabric step hSkip hAdd hBad m.flows [] ∅ 0
    (by intro s fl d; rw [hm_getD_eq]; simp [Std.HashMap.get?_eq_getElem?])
    (fun j hj => by rw [hContig j hj, Nat.zero_add])
  rw [List.nil_append] at hGo
  set adj := switchAdjOf fabric.fwdAdj
  -- One request succeeds exactly when its switches are connected.
  have hOne : ∀ (fl : FlowDecl) s d, fabric.hostAttach.get? fl.srcHost = some s →
      fabric.hostAttach.get? fl.dstHost = some d →
      ((∃ v, requestRoutes fabric adj s fl d = .ok v) ↔ ¬ Disconnected g s d) ∧
      ∀ v, requestRoutes fabric adj s fl d = .ok v → ∃ path, Shortest g s d path ∧
        Shortest g d s path.reverse ∧ v.srcHost = fl.srcHost ∧ v.dstHost = fl.dstHost ∧
        FollowsPath fabric fl.srcHost fl.dstHost path v.forwardHops ∧
        FollowsPath fabric fl.dstHost fl.srcHost path.reverse v.reverseHops := by
    intro fl s d hs hd
    obtain ⟨_, _, _, hSome, hNone⟩ := shortestPath_bridge m count fabric hPol hTopo hUntagged hVer
      fl.srcHost fl.dstHost s d hs hd
    unfold requestRoutes
    cases hp : (shortestPaths adj s).get? d with
    | none =>
      exact ⟨⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd (hNone.mp hp) h⟩, fun _ h => (by cases h)⟩
    | some rev =>
      obtain ⟨h1, h2, ⟨fwd, hf⟩, ⟨back, hb⟩⟩ := hSome rev hp
      dsimp only
      rw [hf, hb]
      refine ⟨⟨fun _ h => h _ h1.1, fun _ => ⟨_, rfl⟩⟩, fun v hv => ?_⟩
      cases hv
      have hNe : ∀ {a b p}, Walk g a b p → p ≠ [] := by
        intro a b p h; cases h <;> exact List.cons_ne_nil _ _
      refine ⟨rev.reverse, h1, by rwa [List.reverse_reverse], rfl, rfl, ?_, ?_⟩
      · have := (materializeHops_iff ..).mp hf
        rwa [hopPairsOf_eq_links _ _ _ (hNe h1.1)] at this
      · have := (materializeHops_iff ..).mp hb
        rw [hopPairsOf_eq_links _ _ _ (hNe h2.1)] at this
        rwa [List.reverse_reverse]
  have hStore := store_loop (fun y : Nat × FlowDecl × Nat => y.2.1.flowId)
    (fun y => requestRoutes fabric adj y.1 y.2.1 y.2.2)
    (fun y r => requestStep fabric adj y.1 y.2 r)
    (fun _ _ r h => requestStep_ok r h) (fun _ _ r h => requestStep_error r h)
  -- After the grouping loop succeeds, the result is the request loop's.
  have hRun : (∀ fl ∈ m.flows, fl.routed = true → Attached fabric fl) →
      ∃ gs, Groups fabric m.flows gs ∧ computeFlowRoutes m fabric =
        (forIn (requestsOf gs) ({} : Std.HashMap Nat ExpectedFlowRoutes)
          (fun y r => requestStep fabric adj y.1 y.2 r) >>= fun r => .ok (r, {})) := by
    intro h
    obtain ⟨gs, n, hLoop, hGs⟩ := hGo h
    exact ⟨gs, hGs, by rw [hEq, hLoop]; exact hPost gs n⟩
  have hAttach : (∃ out, computeFlowRoutes m fabric = .ok out) →
      ∀ fl ∈ m.flows, fl.routed = true → Attached fabric fl := by
    rintro ⟨out, h⟩
    rw [hEq, bind_ok_iff] at h
    obtain ⟨a, h, _⟩ := h
    exact hBack ⟨a, h⟩
  refine ⟨⟨fun h fl hfl hR => ?_, fun h => ?_⟩, fun routes cache h i hi => ?_⟩
  · obtain ⟨s, d, hs, hd⟩ := hAttach h fl hfl hR
    obtain ⟨gs, hGs, hC⟩ := hRun (hAttach h)
    obtain ⟨out, h⟩ := h
    rw [hC, bind_ok_iff] at h
    obtain ⟨r, hr, _⟩ := h
    have hx := ((hStore (requestsOf gs) {}).1.mp ⟨r, hr⟩) (s, fl, d)
      ((mem_groups gs s (fl, d)).mpr ((hGs s fl d).mpr ⟨hfl, hR, hs, hd⟩))
    exact ⟨s, d, hs, hd, (hOne fl s d hs hd).1.mp hx⟩
  · obtain ⟨gs, hGs, hC⟩ := hRun fun fl hfl hR => by
      obtain ⟨s, d, hs, hd, _⟩ := h fl hfl hR
      exact ⟨s, d, hs, hd⟩
    obtain ⟨r, hr⟩ := (hStore (requestsOf gs) {}).1.mpr fun y hy => by
      obtain ⟨s, fl, d⟩ := y
      obtain ⟨hfl, hR, hs, hd⟩ := (hGs s fl d).mp ((mem_groups gs s (fl, d)).mp hy)
      obtain ⟨s', d', hs', hd', hCon⟩ := h fl hfl hR
      rw [hs] at hs'; rw [hd] at hd'
      cases hs'; cases hd'
      exact (hOne fl s d hs hd).1.mpr hCon
    exact ⟨(r, {}), by rw [hC, hr]; rfl⟩
  · have hA := hAttach ⟨_, h⟩
    obtain ⟨gs, hGs, hC⟩ := hRun hA
    rw [hC, bind_ok_iff] at h
    obtain ⟨r, hr, hrc⟩ := h
    cases hrc
    obtain ⟨hOnly, _, hAll⟩ := (hStore (requestsOf gs) {}).2 routes hr
    -- Whatever is stored under `i` belongs to flow `i`.
    have hOwn : ∀ v, routes.get? i = some v → ∃ s d, m.flows[i].routed = true ∧
        fabric.hostAttach.get? m.flows[i].srcHost = some s ∧
        fabric.hostAttach.get? m.flows[i].dstHost = some d ∧
        requestRoutes fabric adj s m.flows[i] d = .ok v := by
      intro v hv
      rcases hOnly i v hv with h0 | ⟨⟨s, fl, d⟩, hy, hk, hval⟩
      · simp [Std.HashMap.get?_eq_getElem?] at h0
      · obtain ⟨hfl, hR, hs, hd⟩ := (hGs s fl d).mp ((mem_groups gs s (fl, d)).mp hy)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfl
        have : j = i := (hContig j hj).symm.trans hk
        subst this
        exact ⟨s, d, hR, hs, hd, hval⟩
    cases hR : m.flows[i].routed with
    | true =>
      simp only [hR, ↓reduceIte]
      obtain ⟨s, d, hs, hd⟩ := hA _ (List.getElem_mem hi) hR
      have hIn := hAll (s, m.flows[i], d)
        ((mem_groups gs s (m.flows[i], d)).mpr ((hGs s _ d).mpr ⟨List.getElem_mem hi, hR, hs, hd⟩))
      dsimp only at hIn
      rw [hContig i hi] at hIn
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hIn
      obtain ⟨s', d', _, hs', hd', hval⟩ := hOwn v hv
      obtain ⟨path, hP⟩ := (hOne _ s' d' hs' hd').2 v hval
      exact ⟨v, s', d', path, hv, hs', hd', hP⟩
    | false =>
      simp only [hR, Bool.false_eq_true, ↓reduceIte]
      cases hv : routes.get? i with
      | none => rfl
      | some v =>
        obtain ⟨_, _, hR', _⟩ := hOwn v hv
        rw [hR] at hR'; cases hR'

/-- The checker hands on no distances, and routes for declared flows only. -/
theorem computeFlowRoutes_shortestPath_rest (m : Manifest) (fabric : VerifiedFabric)
    (hPol : m.policy = .shortestPath) (hFlowSets : checkFlowSets m = .ok ())
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i)
    {routes : Std.HashMap Nat ExpectedFlowRoutes}
    {cache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)}
    (h : computeFlowRoutes m fabric = .ok (routes, cache)) :
    cache = {} ∧ ∀ k ≥ m.flows.length, routes.get? k = none := by
  obtain ⟨step, post, hEq, hSkip, hAdd, hBad, hPost⟩ := route_loops m fabric hPol hFlowSets
  obtain ⟨hGo, hBack⟩ := group_loop fabric step hSkip hAdd hBad m.flows [] ∅ 0
    (by intro s fl d; rw [hm_getD_eq]; simp [Std.HashMap.get?_eq_getElem?])
    (fun j hj => by rw [hContig j hj, Nat.zero_add])
  rw [List.nil_append] at hGo
  rw [hEq] at h
  obtain ⟨a, ha, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨gs, n, hLoop, hGs⟩ := hGo (hBack ⟨a, ha⟩)
  rw [hLoop] at ha
  cases ha
  rw [hPost, bind_ok_iff] at h
  obtain ⟨r, hr, hrc⟩ := h
  cases hrc
  refine ⟨rfl, fun k hk => ?_⟩
  cases hv : routes.get? k with
  | none => rfl
  | some v =>
    rcases ((store_loop (fun y : Nat × FlowDecl × Nat => y.2.1.flowId)
      (fun y => requestRoutes fabric (switchAdjOf fabric.fwdAdj) y.1 y.2.1 y.2.2)
      (fun y r => requestStep fabric (switchAdjOf fabric.fwdAdj) y.1 y.2 r)
      (fun _ _ r h => requestStep_ok r h) (fun _ _ r h => requestStep_error r h)
      (requestsOf gs) {}).2 routes hr).1 k v hv with h0 | ⟨⟨s, fl, d⟩, hy, hId, _⟩
    · simp [Std.HashMap.get?_eq_getElem?] at h0
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
        ((hGs s fl d).mp ((mem_groups gs s (fl, d)).mp hy)).1
      have : j = k := (hContig j hj).symm.trans hId
      omega

end ShortestGuard
