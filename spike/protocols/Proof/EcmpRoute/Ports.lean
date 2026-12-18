import Proof.EcmpRoute.Bridge

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.ids
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private VerifiedFabric VerifiedFabric.hostLp from LeanGuard.Days.EcmpEventLog

inductive Process where
  | host (id : Nat)
  | port (id : Nat) (egress : Edge)
  deriving DecidableEq

def process : LpKey → Process
  | .Host n => .host n.val
  | .SwitchPort n k => .port n.val (edge k)

def processOrder : Process → Process → Ordering
  | .host a, .host b => compare a b
  | .host _, .port .. => .lt
  | .port .., .host _ => .gt
  | .port a k, .port b l =>
    match compare a b with
    | .eq => edgeOrder k l
    | c => c

def lookupNode : List (LpKey × U64) → Process → Option U64
  | [], _ => none
  | (k, v) :: ks, q => if process k = q then some v else lookupNode ks q

theorem process_cmp (a b : LpKey) :
    LpKey.Insts.CoreCmpOrd.cmp a b = ok (processOrder (process a) (process b)) := by
  cases a <;> cases b <;> first | rfl | simp [LpKey.Insts.CoreCmpOrd.cmp, process, processOrder,
    core.cmp.impls.OrdIsize.cmp, LpKey.read_discriminant, core.cmp.impls.OrdU64.cmp,
    lift, bind_ok, edge_cmp]
  · rfl
  · rfl
  · rename_i x k y l
    cases compare x.val y.val <;> rfl

theorem process_equal (a b : Process) : processOrder a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [processOrder]
  rename_i x a y b
  rw [← compare_eq_iff_eq (a := x) (b := y)]
  cases compare x y <;> simp [edge_equal]

theorem node_refines (ids : StableIds) (k : LpKey) :
    ids.node k = match lookupNode ids.nodes (process k) with
      | some id => ok id
      | none => fail .panic := by
  simp only [StableIds.node,
    RustEcmpRoute.alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index]
  induction ids.nodes with
  | nil => simp [RustEcmpRoute.alloc.collections.btree.map.indexBy, lookupNode]
  | cons x xs ih =>
    obtain ⟨a, v⟩ := x
    simp only [RustEcmpRoute.alloc.collections.btree.map.indexBy, core.borrow.Borrow.Blanket.borrow,
      process_cmp, bind_ok, lookupNode, beq_iff_eq, process_equal]
    split
    · simp
    · exact ih

def sender (e : Edge) : Process :=
  match e.1 with
  | .host h => .host h
  | .switch s => .port s e

def opposite (k : LinkKey) : LinkKey := ⟨k.target, k.source⟩

theorem source_port (k : LinkKey) :
    ∃ p, LpKey.for_link_source k = ok p ∧ process p = sender (edge k) := by
  rcases k with ⟨a,b⟩
  cases a <;> exact ⟨_, rfl, rfl⟩

theorem opposite_port (k : LinkKey) :
    LpKey.for_link_target k = LpKey.for_link_source (opposite k) ∧
      edge (opposite k) = (edge k).swap := by
  rcases k with ⟨a,b⟩
  cases b <;> exact ⟨rfl, rfl⟩

theorem host_refines (ids : StableIds) (f : VerifiedFabric) (h : U64)
    (same : (lookupNode ids.nodes (.host h.val)).map UScalar.val = (VerifiedFabric.hostLp f).get? h.val)
    (present : ∃ lp, (VerifiedFabric.hostLp f).get? h.val = some lp) :
    ∃ id, ids.node (.Host h) = ok id ∧ (VerifiedFabric.hostLp f).get? h.val = some id.val := by
  obtain ⟨lp, found⟩ := present
  rw [found] at same
  obtain ⟨id, hit, val⟩ := Option.map_eq_some_iff.mp same
  exact ⟨id, by rw [node_refines, process, hit], by rw [found, val]⟩

/-- The physical target LP belongs to the opposite port. A packet's
    remote target depends on the next hop and appears in renderedHop. -/
theorem link_endpoints (ids : StableIds) (k : LinkKey) (out back : LinkDecl) (row : RunLink)
    (src : (lookupNode ids.nodes (sender (edge k))).map UScalar.val = some out.sendingLp)
    (dst : (lookupNode ids.nodes (sender (edge k).swap)).map UScalar.val = some back.sendingLp) :
    ∃ source target,
      (LpKey.for_link_source k >>= StableIds.node ids) = ok source ∧
      (LpKey.for_link_target k >>= StableIds.node ids) = ok target ∧
      ((row.source == out.sendingLp && row.target == back.sendingLp) = true ↔
        row.source = source.val ∧ row.target = target.val) := by
  obtain ⟨p, outKey, outProcess⟩ := source_port k
  obtain ⟨q, backKey, backProcess⟩ := source_port (opposite k)
  obtain ⟨rev, flipped⟩ := opposite_port k
  obtain ⟨a, left, source⟩ := Option.map_eq_some_iff.mp src
  obtain ⟨b, right, target⟩ := Option.map_eq_some_iff.mp dst
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [outKey]
    rw [bind_tc_ok]
    rw [node_refines, outProcess, left]
  · rw [rev, backKey]
    rw [bind_tc_ok]
    rw [node_refines, backProcess, flipped, right]
  · simp [source, target]

end EcmpRouteProof
