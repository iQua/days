import Proof.Shortest.GuardTrace
import Proof.Shortest.GuardStep

/-!
# The row comparison of the ECMP checker

`checkRows` derives every flow's route and then reads the log. For each `tx_start` row it compares
the link, the sender and the target with hop `k` of the flow's route, where `k` counts the earlier
rows of that payload. It also checks that the link belongs to the sender, that the target sits at
the link's far end and that each hop gets closer to the destination.

`checkRows_split` separates these from the rest. On a route that is a shortest path (`Tight`), a
trace is accepted exactly when every `tx_start` row is on its route (`OnRoute`), the start rows are
well formed (`WellFormed`: key order, one flow per payload, times and fresh event keys), and a
remaining check accepts the log. That remaining check joins completions, arrivals and pending
events with the start rows. It sees the log and the path lengths, never the manifest or the routes.
-/

namespace ShortestGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog

open private verifyFabric computeReverseDistances materializeHops materializeHops.pairs
  computeFlowRoutes TxCompleteObligation
  TxCompleteObligation.mk RemoteArrivalObligation RemoteArrivalObligation.mk
  from LeanGuard.Days.EcmpEventLog

/-! ## Shortest chains -/

/-- `ps` leads from `u` to `v` along `Edge`. -/
def Chain (Edge : Endpoint → Endpoint → Prop) : Endpoint → List (Endpoint × Endpoint) → Endpoint → Prop
  | u, [], v => u = v
  | u, p :: ps, v => p.1 = u ∧ Edge p.1 p.2 ∧ Chain Edge p.2 ps v

variable {Edge : Endpoint → Endpoint → Prop}

theorem Chain.reach : ∀ {ps : List (Endpoint × Endpoint)} {u v : Endpoint},
    Chain Edge u ps v → Reach Edge u v ps.length
  | [], _, _, h => by cases h; exact .refl
  | _ :: _, _, _, ⟨h, hE, hs⟩ => by cases h; exact .step hE hs.reach

/-- Along a shortest chain, every endpoint's distance is the number of links left. -/
theorem Chain.tight : ∀ {ps : List (Endpoint × Endpoint)} {u v : Endpoint},
    Chain Edge u ps v → MinDist Edge u v ps.length → ∀ i (hi : i < ps.length),
      MinDist Edge ps[i].1 v (ps.length - i) ∧ MinDist Edge ps[i].2 v (ps.length - i - 1)
  | p :: ps, u, v, ⟨h, hE, hs⟩, hm, i, hi => by
    cases h
    have hNext : MinDist Edge p.2 v ps.length := by
      refine ⟨hs.reach, fun k hk => ?_⟩
      have := hm.2 _ (.step hE hk)
      simp only [List.length_cons] at this
      omega
    cases i with
    | zero => exact ⟨by simpa using hm, by simpa using hNext⟩
    | succ i =>
      have hi' : i < ps.length := by simpa using hi
      have := hs.tight hNext i hi'
      simpa [Nat.add_sub_add_right] using this

theorem Chain.next : ∀ {ps : List (Endpoint × Endpoint)} {u v : Endpoint}, Chain Edge u ps v →
    ∀ i (hi : i < ps.length),
      (∀ hn : i + 1 < ps.length, ps[i].2 = ps[i + 1].1) ∧ (i + 1 = ps.length → ps[i].2 = v)
  | [p], _, _, ⟨_, _, hs⟩, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨fun h => absurd h (by simp), fun _ => hs⟩
  | p :: q :: ps, _, _, ⟨_, _, hs⟩, i, hi => by
    cases i with
    | zero => exact ⟨fun _ => hs.1.symm, fun h => by simp at h⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := hs.next i (by simpa using hi)
      exact ⟨fun hn => h1 (by simpa using hn), fun h => h2 (by simpa using h)⟩

/-- A stored route is a shortest chain of declared links from host `src` to host `dst`. -/
def Tight (Edge : Endpoint → Endpoint → Prop) (fabric : VerifiedFabric) (src dst : Nat)
    (hops : List ExpectedHop) : Prop :=
  ∃ links lp, (∀ l ∈ links, fabric.linkByEndpoints.get? (l.src, l.dst) = some l) ∧
    fabric.hostLp.get? dst = some lp ∧ hops = expectedHopsOf links lp ∧
    Chain Edge (.host src) (links.map fun l => (l.src, l.dst)) (.host dst) ∧
    MinDist Edge (.host src) (.host dst) links.length ∧ ∃ sw, Edge (.host dst) (.switch sw)

variable {m : Manifest} {fabric : VerifiedFabric}

/-- The hop at position `k` passes every check that `checkRows` makes on its link. -/
theorem Tight.checks (hM : FabricModel m Edge fabric) {src dst : Nat} {hops : List ExpectedHop}
    (h : Tight Edge fabric src dst hops) {k : Nat} {hop : ExpectedHop} (hk : hops[k]? = some hop) :
    let dist := computeReverseDistances fabric.revAdj (.host dst)
    ∃ link d, fabric.linkById.get? hop.linkId = some link ∧ link.sendingLp = hop.senderLp ∧
      fabric.lpOwner.get? hop.remoteTargetLp = some link.dst ∧
      dist.get? link.src = some (d + 1) ∧ dist.get? link.dst = some d ∧
      ∀ sw, link.dst = .switch sw → ∃ next d', d = d' + 1 ∧
        fabric.switchLpEgress.get? hop.remoteTargetLp = some next ∧
        dist.get? next.dst = some d' := by
  intro dist
  obtain ⟨links, lp, hL, hLp, rfl, hC, hm, out, hOut⟩ := h
  have hDist := computeReverseDistances_exact hM.revAdj_iff (dest := .host dst)
  have hLen : (links.map fun l => (l.src, l.dst)).length = links.length := List.length_map _
  have hkL : k < links.length := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    simpa [expectedHopsOf] using this
  have hAt : ∀ i, (hi : i < links.length) → links[i]! = links[i] := fun i hi => getElem!_pos links i hi
  have hHop : hop = ⟨links[k].linkId, links[k].sendingLp,
      if h : k + 1 < links.length then links[k + 1].sendingLp else lp⟩ := by
    unfold expectedHopsOf at hk
    rw [List.getElem?_map, List.getElem?_range hkL, Option.map_some, Option.some.injEq] at hk
    rw [← hk, hAt k hkL]
    by_cases h : k + 1 < links.length
    · rw [dite_eq_left h, ite_eq_left h, hAt _ h]
    · rw [dite_eq_right h, ite_eq_right h]
  have hTight := hC.tight (by rw [hLen]; exact hm)
  have hNext := hC.next
  obtain ⟨_, _, _, hId, hOwn, hHost, hSw⟩ :=
    hM.linkByEndpoints_spec _ _ (hL links[k] (List.getElem_mem hkL))
  have hk1 := hTight k (by rw [hLen]; exact hkL)
  simp only [List.length_map, List.getElem_map] at hk1
  refine ⟨links[k], links.length - k - 1, by rw [hHop]; exact hId, by rw [hHop], ?_, ?_, ?_, ?_⟩
  · rw [hHop]
    by_cases h : k + 1 < links.length
    · dsimp only
      rw [dite_eq_left h]
      obtain ⟨_, _, _, _, hOwn', _⟩ := hM.linkByEndpoints_spec _ _ (hL _ (List.getElem_mem h))
      have := (hNext k (by rw [hLen]; exact hkL)).1 (by rw [hLen]; exact h)
      simp only [List.getElem_map] at this
      rw [hOwn', this]
    · dsimp only
      rw [dite_eq_right h]
      have := (hNext k (by rw [hLen]; exact hkL)).2 (by rw [hLen]; omega)
      simp only [List.getElem_map] at this
      rw [this]
      have hIn := (hM.linkByEndpoints_mem (.host dst, .switch out)).mpr hOut
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? _ _).mp hIn)
      obtain ⟨_, hS, _, _, hO, hH, _⟩ := hM.linkByEndpoints_spec _ _ hl
      have := (hH dst hS).symm.trans hLp
      rw [← Option.some.inj this, hO, hS]
  · exact (hDist _ _).mpr (by rw [show links.length - k - 1 + 1 = links.length - k by omega]; exact hk1.1)
  · exact (hDist _ _).mpr hk1.2
  · intro sw hDst
    have h : k + 1 < links.length := by
      by_contra hn
      have := (hNext k (by rw [hLen]; exact hkL)).2 (by rw [hLen]; omega)
      simp only [List.getElem_map] at this
      rw [hDst] at this
      cases this
    obtain ⟨_, _, _, _, _, _, hEg⟩ := hM.linkByEndpoints_spec _ _ (hL _ (List.getElem_mem h))
    have hSrc := (hNext k (by rw [hLen]; exact hkL)).1 (by rw [hLen]; exact h)
    simp only [List.getElem_map] at hSrc
    have h2 := (hTight (k + 1) (by rw [hLen]; exact h)).2
    simp only [List.length_map, List.getElem_map] at h2
    refine ⟨links[k + 1], links.length - (k + 1) - 1, by omega, ?_, (hDist _ _).mpr h2⟩
    rw [hHop]
    dsimp only
    rw [dite_eq_left h]
    exact hEg sw (by rw [← hSrc]; exact hDst)

/-! ## The event order in the checker's maps -/

private theorem key_compare (a b : DaysExecutor.EventKey) : compare a b =
    compareLex (compareOn (·.timeNs)) (compareLex (compareOn (·.phase))
      (compareLex (compareOn (·.originNode)) (compareOn (·.originSeq)))) a b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  change DaysExecutor.instOrdEventKey.ord _ _ = _
  unfold DaysExecutor.instOrdEventKey.ord
  simp only [Ordering.then_eq]
  rfl

instance : Std.TransCmp (α := DaysExecutor.EventKey) compare := by
  have h : (compare : DaysExecutor.EventKey → DaysExecutor.EventKey → Ordering) =
      compareLex (compareOn (·.timeNs)) (compareLex (compareOn (·.phase))
        (compareLex (compareOn (·.originNode)) (compareOn (·.originSeq)))) := by
    funext a b; exact key_compare a b
  rw [h]
  infer_instance

instance : Std.LawfulEqCmp (α := DaysExecutor.EventKey) compare where
  eq_of_compare {a b} h := by
    rw [key_compare] at h
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    simp only [compareLex, compareOn, Ordering.then_eq_eq, Nat.compare_eq_eq] at h
    simp [h]

/-! ## What the start loop keeps -/

/-- Everything the start loop hands on, except its cache of distances. -/
private abbrev Emitted :=
  Std.HashMap Nat (Nat × String × Nat) × Std.HashMap Nat Nat × Std.HashMap Nat Nat ×
  Std.HashMap (Nat × Nat) DaysExecutor.EventKey ×
  Std.TreeMap DaysExecutor.EventKey TxCompleteObligation ×
  Std.TreeMap DaysExecutor.EventKey RemoteArrivalObligation × Option DaysExecutor.EventKey

private abbrev Dists := Std.HashMap Endpoint (Std.HashMap Endpoint Nat)

def Exact (fabric : VerifiedFabric) (c : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)) : Prop :=
  ∀ ep dm, c.get? ep = some dm → dm = computeReverseDistances fabric.revAdj ep

/-- The event that ends a row's transmission, and the one that delivers it. -/
def completeKey (r : TxStartRow) : DaysExecutor.EventKey :=
  { timeNs := r.txCompleteTimeNs, phase := 1, originNode := r.senderLp, originSeq := r.txCompleteSeq }

def arrivalKey (r : TxStartRow) : DaysExecutor.EventKey :=
  { timeNs := r.remoteArrivalTimeNs, phase := 0, originNode := r.senderLp,
    originSeq := r.remoteArrivalSeq }

def packetOf (r : TxStartRow) : Nat × String × Nat := (r.flow, r.packetKind, r.sizeBytes)

/-- Data follows the forward route and every other packet the reverse one. -/
def pathOf (route : ExpectedFlowRoutes) (kind : String) : Array ExpectedHop :=
  if isDataPacketKind kind then route.forwardHops else route.reverseHops

private def advance (len : Nat → Bool → Nat) (e : Emitted) (r : TxStartRow) : Emitted :=
  let hop := e.2.1.getD r.payload 0
  (if (e.1.get? r.payload).isSome then e.1 else e.1.insert r.payload (packetOf r),
    e.2.1.insert r.payload (hop + 1), e.2.2.1.insert r.payload hop,
    e.2.2.2.1.insert (r.payload, hop) r.key,
    e.2.2.2.2.1.insert (completeKey r)
      (TxCompleteObligation.mk r.senderLp r.payload r.flow r.packetKind r.sizeBytes),
    e.2.2.2.2.2.1.insert (arrivalKey r)
      (RemoteArrivalObligation.mk r.remoteTargetLp r.payload r.flow r.packetKind r.sizeBytes hop
        (hop + 1 == len r.flow (isDataPacketKind r.packetKind)) (isDataPacketKind r.packetKind)),
    some r.key)

/-- The row is hop `hop` of its flow's route. -/
def OnRoute (routes : Nat → Option ExpectedFlowRoutes) (r : TxStartRow) (hop : Nat) : Prop :=
  ∃ route, routes r.flow = some route ∧
    (pathOf route r.packetKind)[hop]? = some ⟨r.egressLink, r.senderLp, r.remoteTargetLp⟩

/-- Positive serialization, nonnegative propagation and consecutive event numbers. -/
def Timed (r : TxStartRow) : Prop :=
  r.key.timeNs < r.txCompleteTimeNs ∧ r.txCompleteTimeNs ≤ r.remoteArrivalTimeNs ∧
    r.key.originSeq < r.txCompleteSeq ∧ r.remoteArrivalSeq = r.txCompleteSeq + 1

private def Fits (e : Emitted) (r : TxStartRow) : Prop :=
  (∀ k, e.2.2.2.2.2.2 = some k → k < r.key) ∧ (∀ p, e.1.get? r.payload = some p → p = packetOf r) ∧
    Timed r ∧ e.2.2.2.2.1.contains (completeKey r) = false ∧
    e.2.2.2.2.2.1.contains (arrivalKey r) = false

/-- `e` returns `t` only if `R`. -/
private def Tells {α : Type} (t : α) (R : Prop) (e : Except String α) : Prop := e = .ok t → R

private theorem tells_asks {α : Type} {t : α} {R : Prop} {n : Nat} {b : Bool} {msg : String}
    {k : Unit → Except String α} (h : b = true → Tells t R (k ())) :
    Tells t R (LeanGuard.Shared.require n b msg >>= k) := by
  cases b
  · intro e; cases e
  · exact h rfl

private theorem tells_stop {α : Type} {t : α} {R : Prop} {x : String} :
    Tells t R (.error x) := by intro e; cases e

private theorem meets {α : Type} {Q : Except String α → Prop} {n : Nat} {b : Bool} {msg : String}
    {k : Unit → Except String α} (hb : b = true) (h : Q (k ())) :
    Q (LeanGuard.Shared.require n b msg >>= k) := by subst hb; exact h

/-! ## The rows of a log, by kind -/

def startsOf (rs : List EventRecord) : List TxStartRow :=
  rs.filterMap fun | .txStart r => some r | _ => none

private def completesOf (rs : List EventRecord) : List TxCompleteRow :=
  rs.filterMap fun | .txComplete r => some r | _ => none

private def arrivalsOf (rs : List EventRecord) : List RemoteArrivalRow :=
  rs.filterMap fun | .remoteArrival r => some r | _ => none

private def pendingOf (rs : List EventRecord) : List PendingEventRow :=
  rs.filterMap fun | .pendingEvent r => some r | _ => none

def summariesOf (rs : List EventRecord) : List SummaryRow :=
  rs.filterMap fun | .summary r => some r | _ => none

private theorem split_loop (rs : List EventRecord) :
    ∀ (a : List TxStartRow) (b : List TxCompleteRow) (c : List RemoteArrivalRow)
      (d : List PendingEventRow) (e : List SummaryRow),
    (forIn rs (a, b, c, d, e) (fun rec s =>
      match rec with
      | .txStart r => pure (.yield (r :: s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2))
      | .txComplete r => pure (.yield (s.1, r :: s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2))
      | .remoteArrival r => pure (.yield (s.1, s.2.1, r :: s.2.2.1, s.2.2.2.1, s.2.2.2.2))
      | .pendingEvent r => pure (.yield (s.1, s.2.1, s.2.2.1, r :: s.2.2.2.1, s.2.2.2.2))
      | .summary r => pure (.yield (s.1, s.2.1, s.2.2.1, s.2.2.2.1, r :: s.2.2.2.2))) :
      Except String _) =
    .ok ((startsOf rs).reverse ++ a, (completesOf rs).reverse ++ b, (arrivalsOf rs).reverse ++ c,
      (pendingOf rs).reverse ++ d, (summariesOf rs).reverse ++ e) := by
  induction rs with
  | nil => intros; rfl
  | cons r rs ih =>
    intro a b c d e
    rw [List.forIn_cons]
    cases r <;>
      (refine (ih _ _ _ _ _).trans ?_
       simp [startsOf, completesOf, arrivalsOf, pendingOf, summariesOf])

/-- `e` accepts exactly when `R`. -/
private def Accepts (R : Prop) (e : Except String Unit) : Prop := e = .ok () ↔ R

private theorem accepts_stop {R : Prop} {x : String} (h : ¬ R) : Accepts R (.error x) :=
  ⟨fun e => (by cases e), fun r => absurd r h⟩

/-- The step stores `e'` and keeps the distance cache exact. -/
private def Keeps (fabric : VerifiedFabric) (e' : Emitted)
    (x : Except String (ForInStep (Dists × Emitted))) : Prop :=
  ∃ dc', x = .ok (.yield (dc', e')) ∧ Exact fabric dc'

private theorem exact_insert {c : Dists} (hC : Exact fabric c) (ep : Endpoint) :
    Exact fabric (c.insert ep (computeReverseDistances fabric.revAdj ep)) := by
  intro ep' d hQ
  rw [hm_get?_insert] at hQ
  by_cases hEq : ep == ep'
  · have : ep = ep' := beq_iff_eq.mp hEq
    subst this
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hQ
    exact hQ.symm
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hQ
    exact hC ep' d hQ

def lengths (routes : Std.HashMap Nat ExpectedFlowRoutes) (flow : Nat) (data : Bool) : Nat :=
  match routes.get? flow with
  | some r => if data then r.forwardHops.size else r.reverseHops.size
  | none => 0

/-- Every stored route is a shortest chain, in both directions. -/
def AllTight (Edge : Endpoint → Endpoint → Prop) (fabric : VerifiedFabric)
    (routes : Std.HashMap Nat ExpectedFlowRoutes) : Prop :=
  ∀ flow r, routes.get? flow = some r → Tight Edge fabric r.srcHost r.dstHost r.forwardHops.toList ∧
    Tight Edge fabric r.dstHost r.srcHost r.reverseHops.toList

private theorem row_loops : ∃ settle : List EventRecord → SummaryRow → Emitted → Except String Unit,
    ∀ (m : Manifest) (fabric : VerifiedFabric) (routes : Std.HashMap Nat ExpectedFlowRoutes)
      (cache : Dists) (records : List EventRecord),
      verifyFabric m = .ok fabric → computeFlowRoutes m fabric = .ok (routes, cache) →
      ∃ step : TxStartRow → Dists × Emitted → Except String (ForInStep (Dists × Emitted)),
        (checkRows m records = .ok () ↔ startsOf records ≠ [] ∧ ∃ s, summariesOf records = [s] ∧
          ∃ dc e, forIn (startsOf records) ((cache, ∅, ∅, ∅, ∅, ∅, ∅, none) : Dists × Emitted) step =
            .ok (dc, e) ∧ settle records s e = .ok ()) ∧
        (∀ dc e row t, step row (dc, e) = .ok t →
          OnRoute routes.get? row (e.2.1.getD row.payload 0) ∧ Fits e row) ∧
        (∀ Edge, FabricModel m Edge fabric → AllTight Edge fabric routes → ∀ dc e row,
          Exact fabric dc → OnRoute routes.get? row (e.2.1.getD row.payload 0) → Fits e row →
          ∃ dc', step row (dc, e) = .ok (.yield (dc', advance (lengths routes) e row)) ∧
            Exact fabric dc') := by
  apply Exists.intro
  intro m fabric routes cache records hV hC
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · show Accepts _ (checkRows m records)
    unfold checkRows
    refine GuardStep.bound hV ?_
    refine GuardStep.bound hC ?_
    dsimp -zeta only
    iterate 5 step_value
    refine GuardStep.bound (split_loop records [] [] [] [] []) ?_
    dsimp -zeta only
    iterate 13 step_value
    simp -zeta only [List.append_nil, List.reverse_reverse]
    step_let go hGo
    by_cases hE : startsOf records = []
    · rw [hE]
      exact accepts_stop fun h => h.1 rfl
    refine GuardStep.no (by simpa using hE) ?_
    rw [hGo]
    dsimp -zeta only
    step_let run hRun
    cases hS : summariesOf records with
    | nil => exact accepts_stop fun h => by obtain ⟨_, _, h, _⟩ := h; cases h
    | cons s rest =>
      cases rest with
      | cons _ _ => exact accepts_stop fun h => by obtain ⟨_, _, h, _⟩ := h; cases h
      | nil =>
        dsimp -zeta only
        rw [hRun]
        refine GuardStep.bound (a := s) rfl ?_
        dsimp -zeta only
        iterate 9 step_value
        unfold Accepts
        rw [bind_ok_iff]
        constructor
        · rintro ⟨⟨dc, e⟩, hLoop, h⟩
          dsimp -zeta only at h
          exact ⟨hE, s, rfl, dc, e, hLoop, h⟩
        · rintro ⟨_, s', hs, dc, e, hLoop, h⟩
          cases hs
          exact ⟨(dc, e), hLoop, h⟩
  · intro dc e row t
    show Tells t _ _
    dsimp -zeta only
    iterate 14 step_value
    step_let body hBody
    have atBody : (∀ k, e.2.2.2.2.2.2 = some k → k < row.key) → Tells t
        (OnRoute routes.get? row (e.2.1.getD row.payload 0) ∧ Fits e row) (body ()) := by
      intro hOrder
      rw [hBody]
      dsimp -zeta only
      step_value
      cases hR : routes.get? row.flow with
      | none => exact tells_stop
      | some route =>
        dsimp -zeta only
        step_value
        step_let known hKnown
        have atKnown : ∀ pm, (∀ p, e.1.get? row.payload = some p → p = packetOf row) → Tells t
            (OnRoute routes.get? row (e.2.1.getD row.payload 0) ∧ Fits e row) (known () pm) := by
          intro pm hMeta
          rw [hKnown]
          dsimp -zeta only
          iterate 3 step_value
          cases fabric.linkById.get? row.egressLink with
          | none => exact tells_stop
          | some link =>
            dsimp -zeta only
            refine tells_asks fun _ => ?_
            cases fabric.lpOwner.get? row.remoteTargetLp with
            | none => exact tells_stop
            | some target =>
              dsimp -zeta only
              refine tells_asks fun _ => ?_
              step_let far hFar
              have atFar : ∀ dist dc', Tells t
                  (OnRoute routes.get? row (e.2.1.getD row.payload 0) ∧ Fits e row) (far dist dc') := by
                intro dist dc'
                rw [hFar]
                dsimp -zeta only
                cases dist.get? link.src with
                | none => exact tells_stop
                | some d =>
                  dsimp -zeta only
                  cases dist.get? link.dst with
                  | none => exact tells_stop
                  | some d' =>
                    dsimp -zeta only
                    refine tells_asks fun _ => ?_
                    step_let last hLast
                    have atLast : Tells t
                        (OnRoute routes.get? row (e.2.1.getD row.payload 0) ∧ Fits e row) (last ()) := by
                      rw [hLast]
                      dsimp -zeta only
                      step_value
                      cases hHop : (if isDataPacketKind row.packetKind = true then route.forwardHops
                          else route.reverseHops)[e.2.1.getD row.payload 0]? with
                      | none => exact tells_stop
                      | some hop =>
                        dsimp -zeta only
                        refine tells_asks fun hSame => ?_
                        iterate 3 step_value
                        refine tells_asks fun hT1 => ?_
                        refine tells_asks fun hT2 => ?_
                        refine tells_asks fun hT3 => ?_
                        iterate 2 step_value
                        refine tells_asks fun hF1 => ?_
                        refine tells_asks fun hF2 => fun _ => ?_
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hSame hT1 hT2 hT3
                        refine ⟨⟨route, hR, ?_⟩, hOrder, hMeta, ⟨hT1.1, hT1.2, hT2, hT3⟩, ?_, ?_⟩
                        · rw [pathOf, hHop, hSame.1.1, hSame.1.2, hSame.2]
                        · exact (Bool.not_eq_true' _).mp hF1
                        · exact (Bool.not_eq_true' _).mp hF2
                    clear hLast
                    cases link.dst with
                    | host _ => exact atLast
                    | switch sw =>
                      dsimp -zeta only
                      cases fabric.switchLpEgress.get? row.remoteTargetLp with
                      | none => exact tells_stop
                      | some next =>
                        dsimp -zeta only
                        cases dist.get? next.dst with
                        | none => exact tells_stop
                        | some _ => exact tells_asks fun _ => atLast
              clear hFar
              cases dc.get? (Endpoint.host (if isDataPacketKind row.packetKind = true then route.dstHost
                  else route.srcHost)) with
              | none => exact atFar _ _
              | some _ => exact atFar _ _
        clear hKnown
        cases hM : e.1.get? row.payload with
        | none => exact atKnown _ fun p hp => by rw [hM] at hp; cases hp
        | some prior =>
          refine tells_asks fun h => atKnown _ fun p hp => ?_
          rw [hM] at hp
          cases hp
          exact of_decide_eq_true h
    clear hBody
    cases hP : e.2.2.2.2.2.2 with
    | none => exact atBody fun k hk => by rw [hP] at hk; cases hk
    | some prev =>
      refine tells_asks fun h => atBody fun k hk => ?_
      rw [hP] at hk
      cases hk
      exact of_decide_eq_true h
  · intro Edge hM hTight dc e row hDc hOn hFits
    obtain ⟨route, hR, hHop⟩ := hOn
    obtain ⟨hOrder, hMeta, ⟨hT1, hT2, hT3, hT4⟩, hF1, hF2⟩ := hFits
    -- The hop's link passes the owner, distance and successor checks.
    have hLink : ∃ link d, fabric.linkById.get? row.egressLink = some link ∧
        link.sendingLp = row.senderLp ∧ fabric.lpOwner.get? row.remoteTargetLp = some link.dst ∧
        (computeReverseDistances fabric.revAdj (.host (if isDataPacketKind row.packetKind = true
          then route.dstHost else route.srcHost))).get? link.src = some (d + 1) ∧
        (computeReverseDistances fabric.revAdj (.host (if isDataPacketKind row.packetKind = true
          then route.dstHost else route.srcHost))).get? link.dst = some d ∧
        ∀ sw, link.dst = .switch sw → ∃ next d', d = d' + 1 ∧
          fabric.switchLpEgress.get? row.remoteTargetLp = some next ∧
          (computeReverseDistances fabric.revAdj (.host (if isDataPacketKind row.packetKind = true
            then route.dstHost else route.srcHost))).get? next.dst = some d' := by
      obtain ⟨hF, hB⟩ := hTight _ _ hR
      unfold pathOf at hHop
      cases hD : isDataPacketKind row.packetKind with
      | true =>
        rw [hD] at hHop
        exact hF.checks hM (by rw [Array.getElem?_toList]; exact hHop)
      | false =>
        rw [hD] at hHop
        exact hB.checks hM (by rw [Array.getElem?_toList]; exact hHop)
    obtain ⟨link, d, hId, hSend, hOwn, hSrc, hDst, hSucc⟩ := hLink
    have hSize : lengths routes row.flow (isDataPacketKind row.packetKind) =
        (if isDataPacketKind row.packetKind = true then route.forwardHops
          else route.reverseHops).size := by
      rw [lengths, hR]
      cases isDataPacketKind row.packetKind <;> rfl
    show Keeps fabric _ _
    dsimp -zeta only
    iterate 14 step_value
    step_let body hBody
    have atBody : Keeps fabric (advance (lengths routes) e row) (body ()) := by
      rw [hBody]
      dsimp -zeta only
      step_value
      rw [hR]
      dsimp -zeta only
      step_value
      step_let known hKnown
      have atKnown : ∀ pm, pm = (if (e.1.get? row.payload).isSome then e.1
          else e.1.insert row.payload (packetOf row)) →
          Keeps fabric (advance (lengths routes) e row) (known () pm) := by
        intro pm hPm
        rw [hKnown]
        dsimp -zeta only
        iterate 3 step_value
        rw [hId]
        dsimp -zeta only
        refine meets (by simpa using hSend) ?_
        rw [hOwn]
        dsimp -zeta only
        refine meets (by simp) ?_
        step_let far hFar
        have atFar : ∀ dc', Exact fabric dc' → Keeps fabric (advance (lengths routes) e row)
            (far (computeReverseDistances fabric.revAdj (.host
              (if isDataPacketKind row.packetKind = true then route.dstHost else route.srcHost))) dc') := by
          intro dc' hDc'
          rw [hFar]
          dsimp -zeta only
          rw [hSrc]
          dsimp -zeta only
          rw [hDst]
          dsimp -zeta only
          refine meets (by simp) ?_
          step_let last hLast
          have atLast : Keeps fabric (advance (lengths routes) e row) (last ()) := by
            rw [hLast]
            dsimp -zeta only
            step_value
            unfold pathOf at hHop
            rw [hHop]
            dsimp -zeta only
            refine meets (by simp) ?_
            iterate 3 step_value
            refine meets (by simp [hT1, hT2]) ?_
            refine meets (by simpa using hT3) ?_
            refine meets (by simpa using hT4) ?_
            iterate 2 step_value
            refine meets ((Bool.not_eq_true' _).mpr hF1) ?_
            refine meets ((Bool.not_eq_true' _).mpr hF2) ?_
            refine ⟨dc', ?_, hDc'⟩
            unfold advance
            rw [hSize, hPm]
            rfl
          clear hLast hFar
          cases hE : link.dst with
          | host _ => exact atLast
          | switch sw =>
            obtain ⟨next, d', hd, hEg, hNext⟩ := hSucc sw hE
            dsimp -zeta only
            rw [hEg]
            dsimp -zeta only
            rw [hNext]
            exact meets (by simpa using hd) atLast
        clear hFar
        cases hG : dc.get? (Endpoint.host (if isDataPacketKind row.packetKind = true
            then route.dstHost else route.srcHost)) with
        | none => exact atFar _ (exact_insert hDc _)
        | some dm => cases hDc _ _ hG; exact atFar _ hDc
      clear hKnown
      cases hP : e.1.get? row.payload with
      | none => exact atKnown _ (by rw [hP]; rfl)
      | some prior =>
        exact meets (decide_eq_true (hMeta _ hP)) (atKnown _ (by rw [hP]; rfl))
    clear hBody
    cases hP : e.2.2.2.2.2.2 with
    | none => exact atBody
    | some prev => exact meets (by simpa using hOrder _ hP) atBody

/-! ## The start loop over the whole log -/

/-- How many of the rows `xs` carry payload `p`. -/
def earlier (xs : List TxStartRow) (p : Nat) : Nat := (xs.filter fun r => r.payload == p).length

/-- Every `tx_start` row is the next hop of its flow's route: hop `k` for the row that has `k`
earlier rows of the same payload. -/
def RowsFollow (routes : Nat → Option ExpectedFlowRoutes) (xs : List TxStartRow) : Prop :=
  ∀ pre row post, xs = pre ++ row :: post → OnRoute routes row (earlier pre row.payload)

/-- An earlier start row `a` and a later one `b`: the keys ascend, one payload is one packet, and
the two rows emit different events. -/
def Before (a b : TxStartRow) : Prop :=
  a.key < b.key ∧ (a.payload = b.payload → packetOf a = packetOf b) ∧
    completeKey a ≠ completeKey b ∧ arrivalKey a ≠ arrivalKey b

def WellFormed (xs : List TxStartRow) : Prop := xs.Pairwise Before ∧ ∀ r ∈ xs, Timed r

private def Tracks (pre : List TxStartRow) (e : Emitted) : Prop :=
  (∀ p, e.2.1.getD p 0 = earlier pre p) ∧
  (∀ p, e.1.get? p = (pre.find? fun r => r.payload == p).map packetOf) ∧
  (∀ k, e.2.2.2.2.1.contains k = true ↔ ∃ r ∈ pre, completeKey r = k) ∧
  (∀ k, e.2.2.2.2.2.1.contains k = true ↔ ∃ r ∈ pre, arrivalKey r = k) ∧
  e.2.2.2.2.2.2 = pre.getLast?.map (·.key)

private theorem tracks_next {pre : List TxStartRow} {e : Emitted} (h : Tracks pre e)
    (len : Nat → Bool → Nat) (r : TxStartRow) : Tracks (pre ++ [r]) (advance len e r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun p => ?_, fun p => ?_, fun k => ?_, fun k => ?_, by simp [advance]⟩
  · simp only [advance, hm_getD_eq, hm_get?_insert, earlier, List.filter_append, List.length_append]
    by_cases hp : r.payload = p
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, List.filter_cons, List.filter_nil,
        List.length_singleton]
      rw [← hm_getD_eq, h1]; rfl
    · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
        List.filter_nil, List.length_nil, Nat.add_zero]
      rw [← hm_getD_eq, h1]; rfl
  · simp only [advance, List.find?_append]
    cases hF : pre.find? fun x => x.payload == p with
    | some x =>
      have hp := h2 p
      rw [hF] at hp
      simp only [Option.map_some, Option.some_or]
      split
      · exact hp
      · rename_i hN
        rw [hm_get?_insert]
        by_cases hq : r.payload = p
        · rw [hq, hp] at hN; exact absurd rfl hN
        · rw [beq_false_of_ne hq]; exact hp
    | none =>
      have hp := h2 p
      rw [hF] at hp
      by_cases hq : r.payload = p
      · subst hq
        rw [hp]
        simp
      · have hF' : ([r].find? fun x => x.payload == p) = none := by simp [hq]
        rw [hF']
        split
        · exact hp
        · rw [hm_get?_insert, beq_false_of_ne hq]; exact hp
  · simp only [advance, Std.TreeMap.contains_insert, Bool.or_eq_true, beq_iff_eq, h3,
      List.mem_append, List.mem_singleton, Std.LawfulEqCmp.compare_eq_iff_eq]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨r, Or.inr rfl, h⟩
      · exact ⟨x, Or.inl hx, h⟩
    · rintro ⟨x, hx | rfl, h⟩
      · exact Or.inr ⟨x, hx, h⟩
      · exact Or.inl h
  · simp only [advance, Std.TreeMap.contains_insert, Bool.or_eq_true, beq_iff_eq, h4,
      List.mem_append, List.mem_singleton, Std.LawfulEqCmp.compare_eq_iff_eq]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨r, Or.inr rfl, h⟩
      · exact ⟨x, Or.inl hx, h⟩
    · rintro ⟨x, hx | rfl, h⟩
      · exact Or.inr ⟨x, hx, h⟩
      · exact Or.inl h

private theorem fits_iff {pre : List TxStartRow} {e : Emitted} (hW : pre.Pairwise Before)
    (h : Tracks pre e) (r : TxStartRow) :
    Fits e r ↔ (∀ a ∈ pre, Before a r) ∧ Timed r := by
  obtain ⟨_, h2, h3, h4, h5⟩ := h
  have hC : e.2.2.2.2.1.contains (completeKey r) = false ↔ ∀ a ∈ pre, completeKey a ≠ completeKey r := by
    rw [← Bool.not_eq_true, h3]
    exact ⟨fun h a ha e => h ⟨a, ha, e⟩, fun h ⟨a, ha, e⟩ => h a ha e⟩
  have hA : e.2.2.2.2.2.1.contains (arrivalKey r) = false ↔ ∀ a ∈ pre, arrivalKey a ≠ arrivalKey r := by
    rw [← Bool.not_eq_true, h4]
    exact ⟨fun h a ha e => h ⟨a, ha, e⟩, fun h ⟨a, ha, e⟩ => h a ha e⟩
  have hK : (∀ k, e.2.2.2.2.2.2 = some k → k < r.key) ↔ ∀ a ∈ pre, a.key < r.key := by
    rw [h5]
    constructor
    · intro h a ha
      obtain ⟨ini, last, rfl⟩ : ∃ ini last, pre = ini ++ [last] :=
        ⟨pre.dropLast, pre.getLast (List.ne_nil_of_mem ha),
          (List.dropLast_concat_getLast (List.ne_nil_of_mem ha)).symm⟩
      have hl := h last.key (by simp)
      rcases List.mem_append.mp ha with ha | ha
      · exact DaysExecutor.EventKey.lt_trans
          ((List.pairwise_append.mp hW).2.2 a ha last (List.mem_singleton.mpr rfl)).1 hl
      · rw [List.mem_singleton.mp ha]; exact hl
    · intro h k hk
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact h a (List.mem_of_getLast? ha)
  have hP : (∀ p, e.1.get? r.payload = some p → p = packetOf r) ↔
      ∀ a ∈ pre, a.payload = r.payload → packetOf a = packetOf r := by
    rw [h2]
    constructor
    · intro h a ha he
      cases hF : pre.find? fun x => x.payload == r.payload with
      | none => exact absurd he (by simpa using List.find?_eq_none.mp hF a ha)
      | some x =>
        have hx : x.payload = r.payload := by simpa using List.find?_some hF
        have hxr := h (packetOf x) (by rw [hF]; rfl)
        have hxm := List.mem_of_find?_eq_some hF
        by_cases hax : a = x
        · rw [hax, hxr]
        · have : packetOf x = packetOf a ∨ packetOf a = packetOf x := by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxm
            rcases Nat.lt_trichotomy i j with hij | hij | hij
            · exact Or.inr ((List.pairwise_iff_getElem.mp hW i j hi hj hij).2.1 (he.trans hx.symm))
            · subst hij; exact absurd rfl hax
            · exact Or.inl ((List.pairwise_iff_getElem.mp hW j i hj hi hij).2.1 (hx.trans he.symm))
          rcases this with h' | h'
          · rw [← h', hxr]
          · rw [h', hxr]
    · intro h p hp
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact h x (List.mem_of_find?_eq_some hx) (by simpa using List.find?_some hx)
  unfold Fits
  rw [hK, hP, hC, hA]
  exact ⟨fun ⟨a, b, t, c, d⟩ => ⟨fun x hx => ⟨a x hx, b x hx, c x hx, d x hx⟩, t⟩,
    fun ⟨h, t⟩ => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2.1, t,
      fun x hx => (h x hx).2.2.1, fun x hx => (h x hx).2.2.2⟩⟩

private theorem start_loop {routes : Std.HashMap Nat ExpectedFlowRoutes}
    {step : TxStartRow → Dists × Emitted → Except String (ForInStep (Dists × Emitted))}
    (hTell : ∀ dc e row t, step row (dc, e) = .ok t →
      OnRoute routes.get? row (e.2.1.getD row.payload 0) ∧ Fits e row)
    (hKeep : ∀ dc e row, Exact fabric dc → OnRoute routes.get? row (e.2.1.getD row.payload 0) →
      Fits e row → ∃ dc', step row (dc, e) = .ok (.yield (dc', advance (lengths routes) e row)) ∧
        Exact fabric dc') :
    ∀ (xs pre : List TxStartRow) (dc : Dists) (e : Emitted), Exact fabric dc →
      pre.Pairwise Before → Tracks pre e →
      ((∃ dc' e', forIn xs (dc, e) step = .ok (dc', e')) ↔
        (∀ a row b, xs = a ++ row :: b → OnRoute routes.get? row (earlier (pre ++ a) row.payload)) ∧
          (pre ++ xs).Pairwise Before ∧ ∀ r ∈ xs, Timed r) ∧
      ∀ dc' e', forIn xs (dc, e) step = .ok (dc', e') → e' = xs.foldl (advance (lengths routes)) e
  | [], pre, dc, e, _, hW, _ => by
    refine ⟨⟨fun _ => ⟨fun a row b h => (by simp at h), by simpa using hW,
      fun _ h => (List.not_mem_nil h).elim⟩, fun _ => ⟨dc, e, rfl⟩⟩, fun dc' e' h => ?_⟩
    cases h; rfl
  | x :: xs, pre, dc, e, hDc, hW, hT => by
    rw [List.forIn_cons]
    by_cases hx : OnRoute routes.get? x (e.2.1.getD x.payload 0) ∧ Fits e x
    · obtain ⟨dc1, hStep, hDc1⟩ := hKeep dc e x hDc hx.1 hx.2
      obtain ⟨hB, hTx⟩ := (fits_iff hW hT x).mp hx.2
      have hW' : (pre ++ [x]).Pairwise Before := List.pairwise_append.mpr
        ⟨hW, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hB a ha⟩
      obtain ⟨h1, h2⟩ := start_loop hTell hKeep xs (pre ++ [x]) dc1 _ hDc1 hW'
        (tracks_next hT (lengths routes) x)
      rw [hStep]
      refine ⟨h1.trans ⟨fun ⟨hO, hP, hR⟩ => ⟨fun a row b h => ?_, by simpa using hP, ?_⟩,
        fun ⟨hO, hP, hR⟩ => ⟨fun a row b h => ?_, by simpa using hP,
          fun r hr => hR r (List.mem_cons_of_mem _ hr)⟩⟩, h2⟩
      · cases a with
        | nil =>
          cases h
          rw [List.append_nil, ← hT.1]
          exact hx.1
        | cons y a =>
          cases h
          have := hO a row b rfl
          rwa [List.append_assoc] at this
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hTx
        · exact hR r hr
      · subst h
        have := hO (x :: a) row b rfl
        rwa [List.append_assoc]
    · have hErr : ∀ t, step x (dc, e) ≠ .ok t := fun t h => hx (hTell dc e x t h)
      cases hS : step x (dc, e) with
      | ok t => exact absurd hS (hErr t)
      | error _ =>
        refine ⟨⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨hO, hP, hR⟩ => ?_⟩, fun _ _ h => (by cases h)⟩
        refine absurd ⟨?_, (fits_iff hW hT x).mpr ⟨fun a ha => ?_, hR x List.mem_cons_self⟩⟩ hx
        · have := hO [] x xs rfl
          rwa [List.append_nil, ← hT.1] at this
        · exact (List.pairwise_append.mp hP).2.2 a ha x List.mem_cons_self

/-- On shortest routes, `checkRows` accepts a log exactly when it has a start row and one summary,
every start row follows its flow's route, the start rows are well formed, and `settle` accepts.
`settle` is the checker's join of completions, arrivals and pending events. It depends on the log
and on the lengths of the routes, and on neither the manifest nor the routes themselves. -/
theorem checkRows_split : ∃ settle : List EventRecord → SummaryRow → (Nat → Bool → Nat) →
      Except String Unit,
    ∀ (m : Manifest) (fabric : VerifiedFabric) (Edge : Endpoint → Endpoint → Prop)
      (routes : Std.HashMap Nat ExpectedFlowRoutes)
      (cache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)) (records : List EventRecord),
      verifyFabric m = .ok fabric → FabricModel m Edge fabric →
      computeFlowRoutes m fabric = .ok (routes, cache) → Exact fabric cache →
      AllTight Edge fabric routes →
      (checkRows m records = .ok () ↔ startsOf records ≠ [] ∧
        RowsFollow routes.get? (startsOf records) ∧ WellFormed (startsOf records) ∧
        ∃ s, summariesOf records = [s] ∧ settle records s (lengths routes) = .ok ()) := by
  obtain ⟨settle, h⟩ := row_loops
  refine ⟨fun records s len => settle records s
    ((startsOf records).foldl (advance len) (∅, ∅, ∅, ∅, ∅, ∅, none)), ?_⟩
  intro m fabric Edge routes cache records hV hM hC hE hT
  obtain ⟨step, hIff, hTell, hKeep⟩ := h m fabric routes cache records hV hC
  obtain ⟨hLoop, hFold⟩ := start_loop (fabric := fabric) hTell (hKeep Edge hM hT) (startsOf records) []
    cache (∅, ∅, ∅, ∅, ∅, ∅, none) hE List.Pairwise.nil
    ⟨fun p => by simp [earlier], fun p => by simp [Std.HashMap.get?_eq_getElem?],
      fun k => by simp, fun k => by simp, rfl⟩
  rw [hIff]
  constructor
  · rintro ⟨hN, s, hS, dc, e, hL, hR⟩
    obtain ⟨h1, h2, h3⟩ := hLoop.mp ⟨dc, e, hL⟩
    cases hFold dc e hL
    exact ⟨hN, fun a r b h => by simpa using h1 a r b h, ⟨by simpa using h2, h3⟩, s, hS, hR⟩
  · rintro ⟨hN, h1, ⟨h2, h3⟩, s, hS, hR⟩
    obtain ⟨dc, e, hL⟩ := hLoop.mpr ⟨fun a r b h => by simpa using h1 a r b h, by simpa using h2, h3⟩
    cases hFold dc e hL
    exact ⟨hN, s, hS, dc, _, hL, hR⟩

/-! ## Rows against the specification's routes -/

/-- Forward and feedback links of each flow. -/
abbrev SpecRoutes := List (List (RailSpec.Node × RailSpec.Node) × List (RailSpec.Node × RailSpec.Node))

/-- The hops realize the links `pairs` of a route that ends at host `dst`. -/
def Placed (fabric : VerifiedFabric) (pairs : List (RailSpec.Node × RailSpec.Node)) (dst : Nat)
    (hops : Array ExpectedHop) : Prop :=
  ∃ links lp, (pairs.map fun p => (endpointOf p.1, endpointOf p.2)).mapM
      fabric.linkByEndpoints.get? = some links ∧
    fabric.hostLp.get? dst = some lp ∧ hops.toList = expectedHopsOf links lp

/-- The checker stores the specification's route of every routed flow, and nothing else. -/
structure Stored (fabric : VerifiedFabric) (flows : List FlowDecl) (rs : SpecRoutes)
    (routes : Std.HashMap Nat ExpectedFlowRoutes) : Prop where
  size : rs.length = flows.length
  outside : ∀ k ≥ flows.length, routes.get? k = none
  each : ∀ i (hi : i < flows.length),
    if flows[i].routed then
      ∃ er, routes.get? i = some er ∧ er.srcHost = flows[i].srcHost ∧
        er.dstHost = flows[i].dstHost ∧ Placed fabric (rs[i]!).1 flows[i].dstHost er.forwardHops ∧
        Placed fabric (rs[i]!).2 flows[i].srcHost er.reverseHops
    else routes.get? i = none ∧ rs[i]! = ([], [])

/-- The row carries link `hop` of its flow's route in `rs`: the forward links for data and the
feedback links for every other packet. `trace` reads the link, its sender and the next owner from
the manifest. -/
def RowOn (m : Manifest) (rs : SpecRoutes) (r : TxStartRow) (hop : Nat) : Prop :=
  ∃ fl hops, m.flows[r.flow]? = some fl ∧ fl.routed = true ∧
    (if isDataPacketKind r.packetKind then trace m (rs[r.flow]!).1 fl.dstHost
      else trace m (rs[r.flow]!).2 fl.srcHost) = some hops ∧
    hops[hop]? = some (r.egressLink, r.senderLp, r.remoteTargetLp)

/-- The number of links of a flow's forward route, or of its feedback route. -/
def lengthsOf (rs : SpecRoutes) (flow : Nat) (data : Bool) : Nat :=
  if data then (rs[flow]!).1.length else (rs[flow]!).2.length

/-- The joins of completions, arrivals and pending events with the start rows. It is given the log
and the route lengths. -/
noncomputable def settle : List EventRecord → SummaryRow → (Nat → Bool → Nat) → Except String Unit :=
  checkRows_split.choose

/-- Every start row follows the specification's route, one hop per row of its payload, and the start
rows are well formed. -/
def Follows (m : Manifest) (rs : SpecRoutes) (xs : List TxStartRow) : Prop :=
  xs ≠ [] ∧ (∀ i (hi : i < xs.length), RowOn m rs xs[i] (earlier (xs.take i) xs[i].payload)) ∧
    WellFormed xs

/-- The start rows follow the specification's routes, and the log passes `settle`, which does not
concern routes. -/
def Accepted (m : Manifest) (rs : SpecRoutes) (records : List EventRecord) : Prop :=
  Follows m rs (startsOf records) ∧ ∃ s, summariesOf records = [s] ∧ settle records s (lengthsOf rs) = .ok ()

/-- A row on link `link`, as the log's CSV lists it. -/
def startRow (line time seq sender link target payload flow : Nat) (kind : String)
    (size doneTime doneSeq arriveTime arriveSeq : Nat) : TxStartRow :=
  { key := ⟨time, 2, sender, seq⟩, senderLp := sender, egressLink := link, remoteTargetLp := target,
    payload, flow, packetKind := kind, sizeBytes := size, txCompleteTimeNs := doneTime,
    txCompleteSeq := doneSeq, remoteArrivalTimeNs := arriveTime, remoteArrivalSeq := arriveSeq, line }

instance (m : Manifest) (rs : SpecRoutes) (r : TxStartRow) (hop : Nat) : Decidable (RowOn m rs r hop) :=
  decidable_of_iff ((match m.flows[r.flow]? with
    | some fl => fl.routed && (match (if isDataPacketKind r.packetKind then trace m (rs[r.flow]!).1 fl.dstHost
        else trace m (rs[r.flow]!).2 fl.srcHost) with
      | some hops => decide (hops[hop]? = some (r.egressLink, r.senderLp, r.remoteTargetLp))
      | none => false)
    | none => false) = true) <| by
  unfold RowOn
  cases m.flows[r.flow]? with
  | none => exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩
  | some fl =>
    dsimp only
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      split at h2
      · rename_i hops hT
        exact ⟨fl, hops, rfl, h1, hT, of_decide_eq_true h2⟩
      · cases h2
    · rintro ⟨_, hops, h, h1, hT, h2⟩
      cases h
      rw [hT]
      exact ⟨h1, decide_eq_true h2⟩

instance (r : TxStartRow) : Decidable (Timed r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (a b : TxStartRow) : Decidable (Before a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (xs : List TxStartRow) : Decidable (WellFormed xs) := inferInstanceAs (Decidable (_ ∧ _))

instance (m : Manifest) (rs : SpecRoutes) (xs : List TxStartRow) : Decidable (Follows m rs xs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem links_of_mapM (hM : FabricModel m Edge fabric) :
    ∀ {ps : List (Endpoint × Endpoint)} {links : List LinkDecl},
      ps.mapM fabric.linkByEndpoints.get? = some links →
      (links.map fun l => (l.src, l.dst)) = ps ∧
        ∀ l ∈ links, fabric.linkByEndpoints.get? (l.src, l.dst) = some l
  | [], _, h => by cases h; exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | p :: ps, _, h => by
    rw [List.mapM_cons] at h
    cases hp : fabric.linkByEndpoints.get? p with
    | none => rw [hp] at h; cases h
    | some l =>
      cases hs : ps.mapM fabric.linkByEndpoints.get? with
      | none => rw [hp, hs] at h; cases h
      | some ls =>
        rw [hp, hs] at h
        cases h
        obtain ⟨h1, h2⟩ := links_of_mapM hM hs
        obtain ⟨_, hS, hD, _⟩ := hM.linkByEndpoints_spec _ _ hp
        have hl : (l.src, l.dst) = p := Prod.ext hS hD
        refine ⟨by rw [List.map_cons, hl, h1], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hl]; exact hp
        · exact h2 x hx

theorem Placed.trace (hM : FabricModel m Edge fabric) {pairs : List (RailSpec.Node × RailSpec.Node)}
    {dst : Nat} {hops : Array ExpectedHop} (h : Placed fabric pairs dst hops) :
    ShortestGuard.trace m pairs dst = some (hopTriples hops.toList) := by
  obtain ⟨links, lp, hL, hLp, hH⟩ := h
  have e1 : (pairs.map fun p => (endpointOf p.1, endpointOf p.2)).mapM (linkIn m) = some links := by
    refine mapM_found (fun uv l hl => ?_) hL
    obtain ⟨hIn, hS, hD, _⟩ := hM.linkByEndpoints_spec _ _ hl
    cases hF : linkIn m uv with
    | none => exact absurd (Prod.ext hS hD) (by simpa using List.find?_eq_none.mp hF l hIn)
    | some l' =>
      have hEq : (l'.src, l'.dst) = uv := by simpa using List.find?_some hF
      rw [nodup_map_inj hM.links_nodup (List.mem_of_find?_eq_some hF) hIn
        (hEq.trans (Prod.ext hS hD).symm)]
  obtain ⟨d, hdM, hdI, hdL⟩ := (hM.hostLp_iff dst lp).mp hLp
  have e2 : hostIn m dst = some d := by
    cases hF : hostIn m dst with
    | none => exact absurd hdI (by simpa using List.find?_eq_none.mp hF d hdM)
    | some d' =>
      obtain ⟨h1, h2⟩ := hostIn_found hF
      rw [nodup_map_inj hM.hosts_nodup h1 hdM (h2.trans hdI.symm)]
  unfold ShortestGuard.trace
  rw [e1, e2, hH, ← hdL]

theorem Placed.length (hM : FabricModel m Edge fabric) {pairs : List (RailSpec.Node × RailSpec.Node)}
    {dst : Nat} {hops : Array ExpectedHop} (h : Placed fabric pairs dst hops) :
    hops.size = pairs.length := by
  obtain ⟨links, lp, hL, _, hH⟩ := h
  have := congrArg List.length (links_of_mapM hM hL).1
  rw [← Array.length_toList, hH]
  simpa [expectedHopsOf] using this

private theorem pairs_chain (b : Endpoint) : ∀ (a : Endpoint) (mid : List Endpoint),
    (∀ p ∈ materializeHops.pairs (a :: mid ++ [b]), Edge p.1 p.2) →
    Chain Edge a (materializeHops.pairs (a :: mid ++ [b])) b
  | _, [], h => ⟨rfl, h _ List.mem_cons_self, rfl⟩
  | _, c :: mid, h => ⟨rfl, h _ List.mem_cons_self,
      pairs_chain b c mid fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

private theorem pairs_length (b : Endpoint) : ∀ (a : Endpoint) (mid : List Endpoint),
    (materializeHops.pairs (a :: mid ++ [b])).length = mid.length + 1
  | _, [] => rfl
  | _, c :: mid => congrArg (· + 1) (pairs_length b c mid)

/-- Hops placed along a switch path that is as short as possible form a tight route. -/
theorem Placed.tight (hM : FabricModel m Edge fabric) {src dst : Nat} {path : List Nat}
    {hops : Array ExpectedHop} (h : Placed fabric (RailSpec.links src dst path) dst hops)
    (hNe : path ≠ []) (hD : MinDist Edge (.host src) (.host dst) (path.length + 1))
    (hOut : ∃ sw, Edge (.host dst) (.switch sw)) : Tight Edge fabric src dst hops.toList := by
  obtain ⟨links, lp, hL, hLp, hH⟩ := h
  rw [← hopPairsOf_eq_links src dst path hNe] at hL
  obtain ⟨h1, h2⟩ := links_of_mapM hM hL
  have hLen : links.length = path.length + 1 := by
    have := congrArg List.length h1
    rw [List.length_map] at this
    rw [this]
    exact (pairs_length (.host dst) (.host src) (path.map Endpoint.switch)).trans
      (by rw [List.length_map])
  refine ⟨links, lp, h2, hLp, hH, ?_, by rw [hLen]; exact hD, hOut⟩
  rw [h1]
  refine pairs_chain (.host dst) (.host src) (path.map Endpoint.switch) fun p hp => ?_
  have hp' : p ∈ links.map fun l => (l.src, l.dst) := by rw [h1]; exact hp
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp'
  exact (hM.linkByEndpoints_mem (l.src, l.dst)).mp
    ((hm_mem_iff_isSome_get? _ _).mpr (by rw [h2 l hl]; rfl))

/-- A host whose only link leads to switch `a` is one hop further away than `a`. -/
theorem minDist_host {s d a k : Nat} (hs : ∀ x, Edge (.host s) x ↔ x = .switch a) (hNe : s ≠ d)
    (h : MinDist Edge (.switch a) (.host d) k) : MinDist Edge (.host s) (.host d) (k + 1) := by
  refine ⟨.step ((hs _).mpr rfl) h.1, fun j hj => ?_⟩
  cases hj with
  | refl => exact absurd rfl hNe
  | step hE hR => cases (hs _).mp hE; exact Nat.succ_le_succ (h.2 _ hR)

theorem Stored.lengths {rs : SpecRoutes} {routes : Std.HashMap Nat ExpectedFlowRoutes}
    (hM : FabricModel m Edge fabric) (h : Stored fabric m.flows rs routes) :
    ShortestGuard.lengths routes = lengthsOf rs := by
  funext flow data
  unfold ShortestGuard.lengths lengthsOf
  by_cases hi : flow < m.flows.length
  · have hE := h.each flow hi
    cases hR : m.flows[flow].routed with
    | true =>
      rw [hR] at hE
      obtain ⟨er, hG, _, _, hF, hB⟩ := hE
      rw [hG]
      cases data
      · exact hB.length hM
      · exact hF.length hM
    | false =>
      rw [hR] at hE
      obtain ⟨hG, hN⟩ := hE
      rw [hG, hN]
      cases data <;> rfl
  · rw [h.outside flow (Nat.le_of_not_lt hi)]
    have : rs[flow]! = ([], []) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.size]; omega)]; rfl
    rw [this]
    cases data <;> rfl

theorem Stored.onRoute_iff {rs : SpecRoutes} {routes : Std.HashMap Nat ExpectedFlowRoutes}
    (hM : FabricModel m Edge fabric) (h : Stored fabric m.flows rs routes) (r : TxStartRow)
    (hop : Nat) : OnRoute routes.get? r hop ↔ RowOn m rs r hop := by
  have hAt : ∀ (hops : Array ExpectedHop), hops[hop]? = some ⟨r.egressLink, r.senderLp, r.remoteTargetLp⟩ ↔
      (hopTriples hops.toList)[hop]? = some (r.egressLink, r.senderLp, r.remoteTargetLp) := by
    intro hops
    rw [hopTriples, List.getElem?_map, Array.getElem?_toList]
    cases hops[hop]? with
    | none => simp
    | some x => cases x; simp
  constructor
  · rintro ⟨er, hG, hHop⟩
    by_cases hi : r.flow < m.flows.length
    · have hE := h.each r.flow hi
      cases hR : m.flows[r.flow].routed with
      | false => rw [hR] at hE; rw [hE.1] at hG; cases hG
      | true =>
        rw [hR] at hE
        obtain ⟨er', hG', _, _, hF, hB⟩ := hE
        rw [hG] at hG'
        cases hG'
        refine ⟨_, _, List.getElem?_eq_getElem hi, hR, ?_, (hAt _).mp hHop⟩
        unfold pathOf
        cases isDataPacketKind r.packetKind
        · exact hB.trace hM
        · exact hF.trace hM
    · rw [h.outside _ (Nat.le_of_not_lt hi)] at hG; cases hG
  · rintro ⟨fl, hops, hFl, hR, hT, hHop⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hFl
    have hE := h.each r.flow hi
    rw [hR] at hE
    obtain ⟨er, hG, _, _, hF, hB⟩ := hE
    refine ⟨er, hG, (hAt _).mpr ?_⟩
    unfold pathOf
    cases hD : isDataPacketKind r.packetKind with
    | false =>
      rw [hD] at hT
      have := (hB.trace hM).symm.trans hT
      cases this; exact hHop
    | true =>
      rw [hD] at hT
      have := (hF.trace hM).symm.trans hT
      cases this; exact hHop

/-- `rs` gives every routed flow two switch paths that are as short as possible. -/
def ShortRoutes (Edge : Endpoint → Endpoint → Prop) (flows : List FlowDecl) (rs : SpecRoutes) : Prop :=
  ∀ i (hi : i < flows.length), flows[i].routed = true →
    let s := flows[i].srcHost
    let d := flows[i].dstHost
    ∃ p q, p ≠ [] ∧ q ≠ [] ∧ rs[i]! = (RailSpec.links s d p, RailSpec.links d s q) ∧
      MinDist Edge (.host s) (.host d) (p.length + 1) ∧
      MinDist Edge (.host d) (.host s) (q.length + 1) ∧
      (∃ sw, Edge (.host s) (.switch sw)) ∧ ∃ sw, Edge (.host d) (.switch sw)

/-- When the checker stores the specification's routes and these are shortest, it accepts a trace
exactly when every start row follows the specification's route and the remaining joins hold. -/
theorem checkRows_iff_spec {rs : SpecRoutes} {routes : Std.HashMap Nat ExpectedFlowRoutes}
    {cache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)}
    (hV : verifyFabric m = .ok fabric) (hM : FabricModel m Edge fabric)
    (hC : computeFlowRoutes m fabric = .ok (routes, cache)) (hE : Exact fabric cache)
    (hS : Stored fabric m.flows rs routes) (hR : ShortRoutes Edge m.flows rs)
    (records : List EventRecord) :
    checkRows m records = .ok () ↔ Accepted m rs records := by
  have hTight : AllTight Edge fabric routes := by
    intro flow er hG
    by_cases hi : flow < m.flows.length
    · have hEach := hS.each flow hi
      cases hRt : m.flows[flow].routed with
      | false => rw [hRt] at hEach; rw [hEach.1] at hG; cases hG
      | true =>
        rw [hRt] at hEach
        obtain ⟨er', hG', h1, h2, hF, hB⟩ := hEach
        rw [hG] at hG'
        cases hG'
        obtain ⟨p, q, hp, hq, hEq, hDp, hDq, hOs, hOd⟩ := hR flow hi hRt
        rw [hEq] at hF hB
        rw [h1, h2]
        exact ⟨hF.tight hM hp hDp hOd, hB.tight hM hq hDq hOs⟩
    · rw [hS.outside _ (Nat.le_of_not_lt hi)] at hG; cases hG
  have h := checkRows_split.choose_spec m fabric Edge routes cache records hV hM hC hE hTight
  rw [hS.lengths hM] at h
  rw [h]
  have hRows : RowsFollow routes.get? (startsOf records) ↔ ∀ i (hi : i < (startsOf records).length),
      RowOn m rs (startsOf records)[i] (earlier ((startsOf records).take i) (startsOf records)[i].payload) := by
    constructor
    · intro h i hi
      exact (hS.onRoute_iff hM _ _).mp (h _ _ ((startsOf records).drop (i + 1)) (by
        rw [List.getElem_cons_drop, List.take_append_drop]))
    · intro h pre row post hEq
      have := h pre.length (by rw [hEq]; simp)
      simp only [hEq, List.take_left, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at this
      exact (hS.onRoute_iff hM _ _).mpr this
  rw [hRows]
  unfold Accepted Follows
  rw [and_assoc, and_assoc]
  rfl

/-- The checker accepts no log when it cannot derive the routes. -/
theorem checkRows_computes {records : List EventRecord} (hV : verifyFabric m = .ok fabric)
    (h : checkRows m records = .ok ()) : ∃ out, computeFlowRoutes m fabric = .ok out := by
  unfold checkRows at h
  obtain ⟨fabric', hV', h⟩ := (bind_ok_iff ..).mp h
  cases hV.symm.trans hV'
  obtain ⟨out, hC, _⟩ := (bind_ok_iff ..).mp h
  exact ⟨out, hC⟩

/-- An invariant indexed by the flow ID holds after a loop over consecutive flow IDs. -/
theorem flow_loop {σ : Type} {step : FlowDecl → σ → Except String (ForInStep σ)} (P : Nat → σ → Prop) :
    ∀ (flows : List FlowDecl) (i : Nat) (s out : σ),
      (∀ fl ∈ flows, ∀ i s t, fl.flowId = i → P i s → step fl s = .ok t →
        ∃ s', t = .yield s' ∧ P (i + 1) s') →
      (∀ j (hj : j < flows.length), flows[j].flowId = i + j) → P i s →
      forIn flows s step = .ok out → P (i + flows.length) out
  | [], _, _, _, _, _, hP, h => by cases h; exact hP
  | fl :: flows, i, s, out, hStep, hI, hP, h => by
    rw [List.forIn_cons] at h
    cases hS : step fl s with
    | error _ => rw [hS] at h; cases h
    | ok t =>
      rw [hS] at h
      obtain ⟨s', rfl, hP'⟩ := hStep fl List.mem_cons_self i s t (hI 0 (Nat.succ_pos _)) hP hS
      have := flow_loop P flows (i + 1) s' out (fun x hx => hStep x (List.mem_cons_of_mem _ hx))
        (fun j hj => by
          have := hI (j + 1) (by simpa using Nat.succ_lt_succ hj)
          simp only [List.getElem_cons_succ] at this
          omega) hP' h
      rwa [List.length_cons, Nat.add_comm flows.length, ← Nat.add_assoc]

end ShortestGuard
