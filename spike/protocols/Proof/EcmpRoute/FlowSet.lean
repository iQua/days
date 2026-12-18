import Proof.EcmpRoute.Ranks

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.compile RustEcmpRoute.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private flowSetOrdKey from LeanGuard.Days.EcmpEventLog

theorem kind_cmp (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : TrafficKind) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a = some ka) (right : trafficKind rs b = some kb) :
    Compares (TrafficKind.Insts.CoreCmpOrd.cmp a b) (kindWords ka) (kindWords kb) := by
  cases a <;> cases b
  case Roce.Roce i j =>
    obtain ⟨a, hitA, rfl⟩ := Option.map_eq_some_iff.mp left
    obtain ⟨b, hitB, rfl⟩ := Option.map_eq_some_iff.mp right
    exact rank_cmp rs sorted i j a b hitA hitB
  case Dcqcn.Dcqcn a b =>
    simp only [trafficKind, Option.some.injEq] at left right
    subst ka kb
    change Compares _ (3 :: (dcqcn a).seedWords) (3 :: (dcqcn b).seedWords)
    simpa [Compares, TrafficKind.Insts.CoreCmpOrd.cmp, List.compare_cons_cons] using dcqcn_cmp a b
  all_goals
    repeat' cases_type TcpAlgorithm
  all_goals
    simp only [trafficKind, Option.some.injEq, Option.map_eq_some_iff] at left right
    first | subst ka | obtain ⟨ra, _, rfl⟩ := left
    first | subst kb | obtain ⟨rb, _, rfl⟩ := right
    try (cases control : ra.control <;> simp only [roce, control])
    try (cases control : rb.control <;> simp only [roce, control])
  all_goals
    simp [Compares, TrafficKind.Insts.CoreCmpOrd.cmp, TcpAlgorithm.Insts.CoreCmpOrd.cmp,
      TrafficKind.read_discriminant, TcpAlgorithm.read_discriminant, core.cmp.impls.OrdIsize.cmp,
      kindWords, TrafficInputs.ordKey, List.compare_cons_cons, Nat.compare_eq_ite_lt]
  all_goals rfl

theorem traffic_cmp (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : TrafficKey) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a.kind = some ka) (right : trafficKind rs b.kind = some kb) :
    Compares (TrafficKey.Insts.CoreCmpOrd.cmp a b) (traffic a ka).ordKey (traffic b kb).ordKey := by
  have term := termination_cmp a.termination b.termination
  have kind := kind_cmp rs sorted a.kind b.kind ka kb left right
  simp only [Compares, TrafficKey.Insts.CoreCmpOrd.cmp, term.1, kind.1, core.cmp.impls.OrdU64.cmp,
    lift, bind_ok, split_traffic, List.append_assoc, term.2, kind.2, List.cons_append, List.nil_append,
    List.compare_cons_cons, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

def manifestOrder (f : FlowSetKey) (k : TrafficKindInputs) :=
  flowSetOrdKey f.flow_count.val f.priority.val (traffic f.traffic k) (pairing f.pairing)

/-- Rust's derived ordering on every canonical flow-set key coincides
    with the private comparison key used by LeanGuard.checkFlowSets. -/
theorem flow_set_cmp (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : FlowSetKey) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a.traffic.kind = some ka) (right : trafficKind rs b.traffic.kind = some kb) :
    FlowSetKey.Insts.CoreCmpOrd.cmp a b = ok (compare (manifestOrder a ka) (manifestOrder b kb)) := by
  have tr := traffic_cmp rs sorted a.traffic b.traffic ka kb left right
  simp only [FlowSetKey.Insts.CoreCmpOrd.cmp, tr.1, core.cmp.impls.OrdU64.cmp,
    core.cmp.impls.OrdU8.cmp, lift, bind_ok, pairing_cmp, manifestOrder, flowSetOrdKey,
    tr.2, List.cons_append, List.nil_append, List.compare_cons_cons,
    List.compare_nil_nil, Ordering.then_eq]
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

end EcmpRouteProof
