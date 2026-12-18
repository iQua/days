import Proof.EcmpRoute.FlowSet

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.compile RustEcmpRoute.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private flowSetOrdKey from LeanGuard.Days.EcmpEventLog

theorem same_append {run : Result Ordering} {a b : List Nat}
    (law : Compares run a b) (xs ys : List Nat) :
    a ++ xs = b ++ ys ↔ a = b ∧ xs = ys := by
  rw [← Std.compare_eq_iff_eq, law.2]
  simp

theorem eq_field (p : Prop) [Decidable p] (b : Bool) :
    (if p then ok b else ok false) = ok (decide p && b) := by
  by_cases h : p <;> simp [h]

private theorem bool_nat (x y : Bool) : x.toNat = y.toNat ↔ x = y := by
  cases x <;> cases y <;> decide

theorem dcqcn_eq (a b : DcqcnTrafficKey) :
    DcqcnTrafficKey.Insts.CoreCmpPartialEqDcqcnTrafficKey.eq a b =
      ok (decide ((dcqcn a).seedWords = (dcqcn b).seedWords)) := by
  simp only [DcqcnTrafficKey.Insts.CoreCmpPartialEqDcqcnTrafficKey.eq, eq_field]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [dcqcn, DcqcnInputs.seedWords, UScalar.eq_equiv, bool_nat]

theorem control_eq (a b : RoceControlKey) :
    RoceControlKey.Insts.CoreCmpPartialEqRoceControlKey.eq a b =
      ok (decide (controlWords a = controlWords b)) := by
  cases a <;> cases b <;> simp [RoceControlKey.Insts.CoreCmpPartialEqRoceControlKey.eq,
    RoceControlKey.read_discriminant, controlWords, dcqcn_eq, lift, core.cmp.impls.PartialEqU8.eq,
    UScalar.eq_equiv]

theorem roce_eq (a b : RoceTrafficKey) :
    RoceTrafficKey.Insts.CoreCmpPartialEqRoceTrafficKey.eq a b =
      ok (decide (kindWords (roce a) = kindWords (roce b))) := by
  simp only [RoceTrafficKey.Insts.CoreCmpPartialEqRoceTrafficKey.eq, control_eq, eq_field,
    split_roce, same_append (control_cmp a.control b.control)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [qpWords, UScalar.eq_equiv, bool_nat, and_assoc, and_left_comm, and_comm]

theorem roce_partial_cmp (a b : RoceTrafficKey) :
    RoceTrafficKey.Insts.CoreCmpPartialOrdRoceTrafficKey.partial_cmp a b =
      ok (some (compare (kindWords (roce a)) (kindWords (roce b)))) := by
  simp [RoceTrafficKey.Insts.CoreCmpPartialOrdRoceTrafficKey.partial_cmp, (roce_cmp a b).1]

theorem term_eq (a b : Termination) :
    Termination.Insts.CoreCmpPartialEqTermination.eq a b =
      ok (decide (termWords a = termWords b)) := by
  cases a <;> cases b <;> simp [Termination.Insts.CoreCmpPartialEqTermination.eq,
    Termination.read_discriminant, termWords, TrafficInputs.ordKey, termination, lift,
    core.cmp.impls.PartialEqU64.eq, UScalar.eq_equiv]

theorem pairing_eq (a b : PairingPolicy) :
    PairingPolicy.Insts.CoreCmpPartialEqPairingPolicy.eq a b =
      ok (decide ((pairing a).ordTag = (pairing b).ordTag)) := by
  cases a <;> cases b <;> simp [PairingPolicy.Insts.CoreCmpPartialEqPairingPolicy.eq,
    PairingPolicy.read_discriminant, pairing, Pairing.ordTag]

end EcmpRouteProof
