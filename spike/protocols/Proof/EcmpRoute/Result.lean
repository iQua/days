import Proof.EcmpRoute.HopAt
import Proof.EcmpRoute.Duplicates

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute.scenario.ids
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private VerifiedFabric VerifiedFabric.linkById VerifiedFabric.linkByEndpoints
  from LeanGuard.Days.EcmpEventLog

theorem endpoint_injective : Function.Injective endpoint := by
  intro a b
  cases a <;> cases b <;> simp [endpoint, UScalar.eq_equiv]

theorem edge_injective : Function.Injective edge := by
  rintro ⟨x,y⟩ ⟨u,v⟩
  simp [edge, endpoint_injective.eq_iff]

theorem process_injective : Function.Injective process := by
  intro a b
  cases a <;> cases b <;> simp [process, edge_injective.eq_iff, UScalar.eq_equiv]

/-- UniqueKeys is precisely key uniqueness in the two Rust maps.
    No uniqueness assumption on map values is needed. -/
theorem unique_iff (ids : StableIds) :
    UniqueKeys ids ↔ (ids.links.map Prod.fst).Nodup ∧ (ids.nodes.map Prod.fst).Nodup := by
  rw [← List.nodup_map_iff edge_injective, ← List.nodup_map_iff process_injective,
    List.map_map, List.map_map]
  rfl

def SendingEntry (ids : StableIds) (e : Edge) (l : LinkDecl) : Prop :=
  ∃ key lp, (key, lp) ∈ ids.nodes ∧ process key = sender e ∧ l.sendingLp = lp.val

/-- The physical row joins by ID, then by the swapped endpoints. Only
    entries for these ports and the outgoing link are needed. -/
theorem physical_row_iff (ids : StableIds) (f : VerifiedFabric) (k : LinkKey) (id : U64)
    (l back : LinkDecl) (row : RunLink) (unique : UniqueKeys ids)
    (entry : (k, id) ∈ ids.links) (forward : (VerifiedFabric.linkById f).get? id.val = some l)
    (endpoints : (l.src, l.dst) = edge k) (reverse : declaredLink f (edge k).swap = some back)
    (outgoing : SendingEntry ids (edge k) l) (returning : SendingEntry ids (edge k).swap back) :
    ∃ source target,
      ids.link k = ok id ∧
      (LpKey.for_link_source k >>= StableIds.node ids) = ok source ∧
      (LpKey.for_link_target k >>= StableIds.node ids) = ok target ∧
      (VerifiedFabric.linkById f).get? id.val = some l ∧
      (VerifiedFabric.linkByEndpoints f).get? (l.dst, l.src) = some back ∧
      ((row.source == l.sendingLp && row.target == back.sendingLp) = true ↔
        row.source = source.val ∧ row.target = target.val) := by
  have resolve {e : Edge} {link : LinkDecl} (entry : SendingEntry ids e link) :
      (lookupNode ids.nodes (sender e)).map UScalar.val = some link.sendingLp := by
    obtain ⟨p, lp, hit, key, sending⟩ := entry
    rw [← key, node_entry ids p lp unique hit, sending]
    rfl
  obtain ⟨a, b, src, dst, accepted⟩ :=
    link_endpoints ids k l back row (resolve outgoing) (resolve returning)
  refine ⟨a, b, ?_, src, dst, forward, ?_, accepted⟩
  · rw [link_refines, link_entry ids k id unique entry]
  · rw [← endpoints] at reverse
    exact reverse

end EcmpRouteProof
