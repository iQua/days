import Proof.Endpoints.KeyRoce

namespace KeyProof

open Aeneas.Std Result RustEndpoints.scenario.compile RustEndpoints.topos.build
open scoped Classical

private theorem termination_eq (a b : Termination) :
    Termination.Insts.CoreCmpPartialEqTermination.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [Termination.Insts.CoreCmpPartialEqTermination.eq,
    Termination.read_discriminant, lift, core.cmp.impls.PartialEqU64.eq]

private theorem pairing_eq (a b : PairingPolicy) :
    PairingPolicy.Insts.CoreCmpPartialEqPairingPolicy.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [PairingPolicy.Insts.CoreCmpPartialEqPairingPolicy.eq,
    PairingPolicy.read_discriminant]

private theorem tcp_eq (a b : TcpAlgorithm) :
    TcpAlgorithm.Insts.CoreCmpPartialEqTcpAlgorithm.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [TcpAlgorithm.Insts.CoreCmpPartialEqTcpAlgorithm.eq,
    TcpAlgorithm.read_discriminant]

private theorem kind_eq (a b : TrafficKind) :
    TrafficKind.Insts.CoreCmpPartialEqTrafficKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [TrafficKind.Insts.CoreCmpPartialEqTrafficKind.eq,
    TrafficKind.read_discriminant, tcp_eq, KeyFlag.Insts.CoreCmpPartialEqKeyFlag.eq, equalField, lift, core.cmp.impls.PartialEqU64.eq]

private theorem traffic_eq (a b : TrafficKey) :
    TrafficKey.Insts.CoreCmpPartialEqTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [TrafficKey.Insts.CoreCmpPartialEqTrafficKey.eq, termination_eq, kind_eq,
    bind_ok, decide_eq_true_eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

/-- Duplicate detection uses exact declaration equality, including the pairing policy. -/
theorem set_eq (a b : FlowSetKey) :
    FlowSetKey.Insts.CoreCmpPartialEqFlowSetKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [FlowSetKey.Insts.CoreCmpPartialEqFlowSetKey.eq, traffic_eq, pairing_eq,
    bind_ok, decide_eq_true_eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

theorem explicit_eq (a b : ExplicitFlowKey) :
    ExplicitFlowKey.Insts.CoreCmpPartialEqExplicitFlowKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [ExplicitFlowKey.Insts.CoreCmpPartialEqExplicitFlowKey.eq, traffic_eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

end KeyProof
