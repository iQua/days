import Proof.EcmpRoute.Equality
import Proof.EcmpRoute.Ordinal

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.compile RustEcmpRoute.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private flowSetOrdKey from LeanGuard.Days.EcmpEventLog

theorem kind_agrees (a b : TrafficKind) (o : Ordering) (cmp : TrafficKind.Insts.CoreCmpOrd.cmp a b = ok o) :
    TrafficKind.Insts.CoreCmpPartialEqTrafficKind.eq a b = ok (o == .eq) := by
  cases a <;> cases b
  case Dcqcn.Dcqcn a b =>
    simp [TrafficKind.Insts.CoreCmpOrd.cmp, (dcqcn_cmp a b).1] at cmp
    subst o
    simp [TrafficKind.Insts.CoreCmpPartialEqTrafficKind.eq, TrafficKind.read_discriminant, dcqcn_eq]
    apply Bool.eq_iff_iff.mpr
    simp
  all_goals repeat' cases_type TcpAlgorithm
  all_goals
    simp [TrafficKind.Insts.CoreCmpOrd.cmp, TrafficKind.read_discriminant, core.cmp.impls.OrdIsize.cmp,
      TcpAlgorithm.Insts.CoreCmpOrd.cmp, TcpAlgorithm.read_discriminant, core.cmp.impls.OrdU64.cmp] at cmp
    subst o
    simp [TrafficKind.Insts.CoreCmpPartialEqTrafficKind.eq, TrafficKind.read_discriminant,
      TcpAlgorithm.Insts.CoreCmpPartialEqTcpAlgorithm.eq, TcpAlgorithm.read_discriminant,
      core.cmp.impls.PartialEqU64.eq, lift, UScalar.eq_equiv]
  apply Bool.eq_iff_iff.mpr
  simp

theorem kind_eq (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : TrafficKind) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a = some ka) (right : trafficKind rs b = some kb) :
    TrafficKind.Insts.CoreCmpPartialEqTrafficKind.eq a b =
      ok (decide (kindWords ka = kindWords kb)) := by
  rw [kind_agrees a b _ (kind_cmp rs sorted a b ka kb left right).1]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

theorem traffic_eq (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : TrafficKey) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a.kind = some ka) (right : trafficKind rs b.kind = some kb) :
    TrafficKey.Insts.CoreCmpPartialEqTrafficKey.eq a b =
      ok (decide ((traffic a ka).ordKey = (traffic b kb).ordKey)) := by
  simp only [TrafficKey.Insts.CoreCmpPartialEqTrafficKey.eq, term_eq, bind_ok,
    kind_eq rs sorted a.kind b.kind ka kb left right, eq_field, split_traffic,
    List.cons_append, List.nil_append, List.cons.injEq,
    same_append (termination_cmp a.termination b.termination)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

theorem flow_set_eq (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : FlowSetKey) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a.traffic.kind = some ka) (right : trafficKind rs b.traffic.kind = some kb) :
    FlowSetKey.Insts.CoreCmpPartialEqFlowSetKey.eq a b =
      ok (decide (manifestOrder a ka = manifestOrder b kb)) := by
  simp only [FlowSetKey.Insts.CoreCmpPartialEqFlowSetKey.eq,
    traffic_eq rs sorted a.traffic b.traffic ka kb left right, bind_ok, pairing_eq, eq_field,
    manifestOrder, flowSetOrdKey, List.cons_append, List.nil_append, List.cons.injEq,
    same_append (traffic_cmp rs sorted a.traffic b.traffic ka kb left right)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

theorem flow_set_partial_cmp (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : FlowSetKey) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a.traffic.kind = some ka) (right : trafficKind rs b.traffic.kind = some kb) :
    FlowSetKey.Insts.CoreCmpPartialOrdFlowSetKey.partial_cmp a b =
      ok (some (compare (manifestOrder a ka) (manifestOrder b kb))) := by
  simp [FlowSetKey.Insts.CoreCmpPartialOrdFlowSetKey.partial_cmp, flow_set_cmp rs sorted a b ka kb left right]

end EcmpRouteProof
