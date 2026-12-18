import Proof.EcmpRoute.Ports

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute.scenario.ids RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private VerifiedFabric VerifiedFabric.hostLp ExpectedHop materializeHops
  from LeanGuard.Days.EcmpEventLog

/-- BTreeMap keys are unique. The two projections preserve all key fields. -/
def UniqueKeys (ids : StableIds) : Prop :=
  (ids.links.map (fun kv => edge kv.1)).Nodup ∧ (ids.nodes.map (fun kv => process kv.1)).Nodup

/-- Correspondence requires only the table entries actually visited. -/
def LinkEntries (ids : StableIds) (f : VerifiedFabric) (edges : List Edge) : Prop :=
  ∀ e ∈ edges, ∃ k id l, (k, id) ∈ ids.links ∧ edge k = e ∧
    declaredLink f e = some l ∧ l.linkId = id.val

def HostEntry (ids : StableIds) (f : VerifiedFabric) (h : U64) : Prop :=
  ∃ id, (LpKey.Host h, id) ∈ ids.nodes ∧ (VerifiedFabric.hostLp f).get? h.val = some id.val

private theorem first_entry {K P : Type} [DecidableEq P]
    (project : K → P) (read : List (K × U64) → P → Option U64)
    (step : ∀ k v ks q, read ((k,v)::ks) q = if project k = q then some v else read ks q)
    (ks : List (K × U64)) (unique : (ks.map (fun kv => project kv.1)).Nodup)
    (k : K) (v : U64) (mem : (k, v) ∈ ks) :
    read ks (project k) = some v := by
  induction ks with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [step]
    rcases List.mem_cons.mp mem with hit | rest
    · cases hit
      simp
    · rw [List.map_cons, List.nodup_cons] at unique
      have different : project a ≠ project k := by
        intro eq
        exact unique.1 (List.mem_map.mpr ⟨(k,v), rest, eq.symm⟩)
      rw [ite_eq_right different]
      exact ih unique.2 rest

theorem link_entry (ids : StableIds) (k : LinkKey) (id : U64) (unique : UniqueKeys ids)
    (mem : (k, id) ∈ ids.links) :
    lookup ids.links (edge k) = some id := by
  exact first_entry edge lookup (by intros; rfl) ids.links unique.1 k id mem

theorem node_entry (ids : StableIds) (k : LpKey) (id : U64) (unique : UniqueKeys ids)
    (mem : (k, id) ∈ ids.nodes) :
    lookupNode ids.nodes (process k) = some id := by
  exact first_entry process lookupNode (by intros; rfl) ids.nodes unique.2 k id mem

theorem host_entry (ids : StableIds) (f : VerifiedFabric) (h : U64)
    (unique : UniqueKeys ids) (entry : HostEntry ids f h) :
    ∃ id, ids.node (.Host h) = ok id ∧ (VerifiedFabric.hostLp f).get? h.val = some id.val := by
  obtain ⟨id, mem, hit⟩ := entry
  exact ⟨id, by rw [node_refines, node_entry ids _ id unique mem], hit⟩

theorem aligned_of_entries (ids : StableIds) (f : VerifiedFabric) (es : List Edge)
    (unique : UniqueKeys ids) (entries : LinkEntries ids f es) :
    Aligned ids f es ∧ ∃ links, es.mapM (declaredLink f) = some links := by
  constructor
  · intro e mem
    obtain ⟨k, id, l, hit, rfl, present, val⟩ := entries e mem
    simp [link_entry ids _ _ unique hit, present, val]
  · induction es with
    | nil => exact ⟨[], rfl⟩
    | cons e es ih =>
      obtain ⟨_, _, l, _, _, hit, _⟩ := entries e List.mem_cons_self
      obtain ⟨ls, done⟩ := ih (fun a mem => entries a (List.mem_cons_of_mem e mem))
      exact ⟨l :: ls, by simp [List.mapM_cons, hit, done]⟩

theorem checked_path (src dst : U64) (s : Slice U32) (ids : StableIds) (f : VerifiedFabric)
    (nonempty : s.val ≠ []) (room : s.val.length < Usize.max)
    (unique : UniqueKeys ids) (target : HostEntry ids f dst)
    (entries : LinkEntries ids f (pathEdges src dst s.val)) :
    ∃ route hops, image_route src dst s ids = ok route ∧
      materializeHops f src.val dst.val (switchIds s.val) = .ok hops ∧
      route.val.map UScalar.val = routeIds hops := by
  obtain ⟨same, links, read⟩ := aligned_of_entries ids f _ unique entries
  obtain ⟨lp, _, hit⟩ := target
  have rendered := materialize f src.val dst.val (switchIds s.val) lp.val hit
  unfold pathEdges at read
  rw [read] at rendered
  cases r : materializeHops f src.val dst.val (switchIds s.val) with
  | error msg => rw [r] at rendered; contradiction
  | ok hops =>
    obtain ⟨route, run, ids⟩ := route_materialized src dst s ids f nonempty room same hops r
    exact ⟨route, hops, run, rfl, ids⟩

end EcmpRouteProof
