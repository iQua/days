import Proof.Shortest.Guard

/-!
# Hop traces read from the manifest

The kernel cannot reduce a populated `Std.HashMap`, so a witness cannot evaluate a verified
fabric. These lemmas read the same links and hosts from the manifest's lists instead: whatever
`trace` returns is what the checker materializes on the verified fabric.
-/

namespace ShortestGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog

open private verifyFabric from LeanGuard.Days.EcmpEventLog

theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {xs : List α}, (xs.map f).Nodup →
    ∀ {a b : α}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (e ▸ List.mem_map_of_mem ha') h.1
    · exact nodup_map_inj h.2 ha' hb' e

/-- The `(linkId, senderLp, remoteTargetLp)` columns of a `tx_start` row. -/
def hopTriples (hs : List ExpectedHop) : List (Nat × Nat × Nat) :=
  hs.map fun h => (h.linkId, h.senderLp, h.remoteTargetLp)

def linkIn (m : Manifest) (uv : Endpoint × Endpoint) : Option LinkDecl :=
  m.links.find? fun l => decide ((l.src, l.dst) = uv)

def hostIn (m : Manifest) (hid : Nat) : Option HostDecl :=
  m.hosts.find? fun h => decide (h.hostId = hid)

/-- The hop columns along `pairs` toward `dst`, from the manifest alone. -/
def trace (m : Manifest) (pairs : List (RailSpec.Node × RailSpec.Node)) (dst : Nat) :
    Option (List (Nat × Nat × Nat)) :=
  match (pairs.map fun p => (endpointOf p.1, endpointOf p.2)).mapM (linkIn m), hostIn m dst with
  | some ls, some h => some (hopTriples (expectedHopsOf ls h.hostLp))
  | _, _ => none

variable {m : Manifest} {Edge : Endpoint → Endpoint → Prop} {fabric : VerifiedFabric}

theorem link_found (hM : FabricModel m Edge fabric)
    (hNd : (m.links.map fun l => (l.src, l.dst)).Nodup) (hSub : ∀ l ∈ m.links, Edge l.src l.dst)
    {l : LinkDecl} (hl : l ∈ m.links) : fabric.linkByEndpoints.get? (l.src, l.dst) = some l := by
  have hIn := (hM.linkByEndpoints_mem (l.src, l.dst)).mpr (hSub l hl)
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? _ _).mp hIn)
  obtain ⟨hMem, hS, hD, _⟩ := hM.linkByEndpoints_spec _ _ hl'
  rw [hl', nodup_map_inj hNd hMem hl (Prod.ext hS hD)]

theorem links_found {ls : List LinkDecl}
    (h : ∀ l ∈ ls, fabric.linkByEndpoints.get? (l.src, l.dst) = some l) :
    (ls.map fun l => (l.src, l.dst)).mapM fabric.linkByEndpoints.get? = some ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, List.mapM_cons, h l List.mem_cons_self,
      ih fun l' hl => h l' (List.mem_cons_of_mem l hl)]
    rfl

theorem linkIn_found (hM : FabricModel m Edge fabric)
    (hNd : (m.links.map fun l => (l.src, l.dst)).Nodup) (hSub : ∀ l ∈ m.links, Edge l.src l.dst)
    {uv : Endpoint × Endpoint} {l : LinkDecl} (h : linkIn m uv = some l) :
    fabric.linkByEndpoints.get? uv = some l := by
  have hEq : (l.src, l.dst) = uv := by simpa using List.find?_some h
  rw [← hEq]
  exact link_found hM hNd hSub (List.mem_of_find?_eq_some h)

theorem hostIn_found {hid : Nat} {h : HostDecl} (hh : hostIn m hid = some h) :
    h ∈ m.hosts ∧ h.hostId = hid :=
  ⟨List.mem_of_find?_eq_some hh, by simpa using List.find?_some hh⟩

theorem mapM_found {α β : Type} {f g : α → Option β} (h : ∀ x y, f x = some y → g x = some y) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, e => by simpa using e
  | x :: xs, ys, e => by
    rw [List.mapM_cons] at e ⊢
    cases hx : f x with
    | none => rw [hx] at e; cases e
    | some y =>
      cases hs : xs.mapM f with
      | none => rw [hx, hs] at e; cases e
      | some zs => rw [hx, hs] at e; rw [h x y hx, mapM_found h hs]; exact e

/-- The checker's hops along `pairs` have the columns that `trace` reads. -/
theorem trace_found (hM : FabricModel m Edge fabric)
    (hNd : (m.links.map fun l => (l.src, l.dst)).Nodup) (hSub : ∀ l ∈ m.links, Edge l.src l.dst)
    {pairs : List (RailSpec.Node × RailSpec.Node)} {dst : Nat} {t : List (Nat × Nat × Nat)}
    (ht : trace m pairs dst = some t) {hops : List ExpectedHop}
    (hh : ∃ links lp, (pairs.map fun p => (endpointOf p.1, endpointOf p.2)).mapM
        fabric.linkByEndpoints.get? = some links ∧
      fabric.hostLp.get? dst = some lp ∧ hops = expectedHopsOf links lp) :
    hopTriples hops = t := by
  obtain ⟨links, lp, hLinks, hLp, rfl⟩ := hh
  unfold trace at ht
  split at ht
  · rename_i ls h hLs hHost
    have e1 := mapM_found (fun _ _ => linkIn_found hM hNd hSub) hLs
    obtain ⟨hMem, hId⟩ := hostIn_found hHost
    have e2 := (hM.hostLp_iff dst h.hostLp).mpr ⟨h, hMem, hId, rfl⟩
    rw [hLinks] at e1
    rw [hLp] at e2
    cases e1; cases e2; cases ht; rfl
  · cases ht

/-- When every flow's stored hops follow its spec links `rs`, and `trace` reads `expected` from
those links, the stored hops have the columns `expected`. -/
theorem traces_found (hM : FabricModel m Edge fabric)
    (hNd : (m.links.map fun l => (l.src, l.dst)).Nodup) (hSub : ∀ l ∈ m.links, Edge l.src l.dst)
    {routes : Nat → Option ExpectedFlowRoutes} {flows : List FlowDecl}
    {rs : List (List (RailSpec.Node × RailSpec.Node) × List (RailSpec.Node × RailSpec.Node))}
    {expected : List (List (Nat × Nat × Nat) × List (Nat × Nat × Nat))}
    (hFlows : ∀ i (hi : i < flows.length), ∃ er, routes i = some er ∧
      (∃ links lp, ((rs[i]!).1.map fun p => (endpointOf p.1, endpointOf p.2)).mapM
          fabric.linkByEndpoints.get? = some links ∧
        fabric.hostLp.get? flows[i].dstHost = some lp ∧
        er.forwardHops.toList = expectedHopsOf links lp) ∧
      (∃ links lp, ((rs[i]!).2.map fun p => (endpointOf p.1, endpointOf p.2)).mapM
          fabric.linkByEndpoints.get? = some links ∧
        fabric.hostLp.get? flows[i].srcHost = some lp ∧
        er.reverseHops.toList = expectedHopsOf links lp))
    (hT : (flows.zip rs).map (fun x => (trace m x.2.1 x.1.dstHost, trace m x.2.2 x.1.srcHost)) =
      expected.map fun x => (some x.1, some x.2))
    {i : Nat} {a b : List (Nat × Nat × Nat)} (h : expected[i]? = some (a, b)) :
    (routes i).map (fun r => (hopTriples r.forwardHops.toList, hopTriples r.reverseHops.toList)) =
      some (a, b) := by
  have hRow := congrArg (·[i]?) hT
  simp only [List.getElem?_map, h, Option.map_some] at hRow
  cases hZ : (flows.zip rs)[i]? with
  | none => rw [hZ] at hRow; cases hRow
  | some z =>
    rw [hZ] at hRow
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRow
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hZ
    obtain ⟨hLt, h1'⟩ := List.getElem?_eq_some_iff.mp h1
    have h2' : rs[i]! = z.2 := by rw [List.getElem!_eq_getElem?_getD, h2]; rfl
    obtain ⟨er, hG, hFwd, hRev⟩ := hFlows i hLt
    rw [h1', h2'] at hFwd hRev
    rw [hG, Option.map_some, trace_found hM hNd hSub hRow.1 hFwd,
      trace_found hM hNd hSub hRow.2 hRev]

/-- The verified attachment map is the manifest's. -/
theorem attach_found (hM : FabricModel m Edge fabric) (hid : Nat) :
    fabric.hostAttach.get? hid = (hostIn m hid).map (·.switchId) := by
  cases hh : hostIn m hid with
  | some h =>
    obtain ⟨hMem, hId⟩ := hostIn_found hh
    exact (hM.hostAttach_iff hid h.switchId).mpr ⟨h, hMem, hId, rfl⟩
  | none =>
    cases hA : fabric.hostAttach.get? hid with
    | none => rfl
    | some sw =>
      obtain ⟨h, hMem, hId, _⟩ := (hM.hostAttach_iff hid sw).mp hA
      have := List.find?_eq_none.mp hh h hMem
      simp [hId] at this

end ShortestGuard
