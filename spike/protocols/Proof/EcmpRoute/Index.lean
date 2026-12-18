import Proof.EcmpRoute.Funs
import LeanGuard.Days.EcmpEventLog

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.ids
open LeanGuard.Days.MechanismEventLog.EcmpLog

abbrev Edge := Endpoint × Endpoint

def endpoint : PhysicalNodeKey → Endpoint
  | .Host n => .host n.val
  | .Switch n => .switch n.val

def edge (k : LinkKey) : Edge := (endpoint k.source, endpoint k.target)

def endpointOrder : Endpoint → Endpoint → Ordering
  | .host a, .host b | .switch a, .switch b => compare a b
  | .host _, .switch _ => .lt
  | .switch _, .host _ => .gt

def edgeOrder (a b : Edge) : Ordering :=
  match endpointOrder a.1 b.1 with
  | .eq => endpointOrder a.2 b.2
  | c => c

def lookup : List (LinkKey × U64) → Edge → Option U64
  | [], _ => none
  | (k, v) :: ks, q => if edge k = q then some v else lookup ks q

theorem endpoint_cmp (a b : PhysicalNodeKey) :
    PhysicalNodeKey.Insts.CoreCmpOrd.cmp a b = ok (endpointOrder (endpoint a) (endpoint b)) := by
  cases a <;> cases b <;> first | rfl | simp [PhysicalNodeKey.Insts.CoreCmpOrd.cmp,
    endpoint, endpointOrder, core.cmp.impls.OrdIsize.cmp, PhysicalNodeKey.read_discriminant]
  all_goals rfl

theorem edge_cmp (a b : LinkKey) :
    LinkKey.Insts.CoreCmpOrd.cmp a b = ok (edgeOrder (edge a) (edge b)) := by
  simp only [LinkKey.Insts.CoreCmpOrd.cmp, endpoint_cmp, bind_ok, edgeOrder, edge]
  cases endpointOrder (endpoint a.source) (endpoint b.source) <;> rfl

theorem edge_equal (a b : Edge) : edgeOrder a b = .eq ↔ a = b := by
  have equal (x y : Endpoint) : endpointOrder x y = .eq ↔ x = y := by
    cases x <;> cases y <;> simp [endpointOrder]
  rw [Prod.ext_iff, ← equal, ← equal, edgeOrder]
  cases endpointOrder a.1 b.1 <;> simp

theorem link_refines (ids : StableIds) (k : LinkKey) :
    ids.link k = match lookup ids.links (edge k) with
      | some id => ok id
      | none => fail .panic := by
  simp only [StableIds.link,
    RustEcmpRoute.alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index]
  induction ids.links with
  | nil => simp [RustEcmpRoute.alloc.collections.btree.map.indexBy, lookup]
  | cons x xs ih =>
    obtain ⟨a, v⟩ := x
    simp only [RustEcmpRoute.alloc.collections.btree.map.indexBy, core.borrow.Borrow.Blanket.borrow, edge_cmp,
      bind_ok, lookup, beq_iff_eq, edge_equal]
    split
    · simp
    · exact ih

/-- The extracted petgraph NodeIndex implementation is a u32 index.
    The two widening conversions preserve every bit. -/
theorem node_index (x : U32) :
    petgraph.graph_impl.NodeIndex.index U32.Insts.PetgraphGraph_implIndexType x =
      ok (UScalar.cast .Usize x) ∧
    (UScalar.cast .U64 (UScalar.cast .Usize x)).val = x.val := by
  refine ⟨rfl, ?_⟩
  rw [UScalar.cast_val_eq, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
    UScalarTy.Usize_numBits_eq]
  have := U32.le_max x
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

end EcmpRouteProof
