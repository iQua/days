import Proof.Endpoints.Key
import Proof.Endpoints.Funs

namespace KeyProof

open Aeneas.Std Result RustEndpoints.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open scoped Classical

theorem list_before (a b : List Nat) : compare a b = .lt ↔ a < b := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      rw [List.compare_cons_cons, List.cons_lt_cons_iff, ← ih, ← Nat.compare_eq_lt,
        ← Nat.compare_eq_eq (a := x) (b := y)]
      cases compare x y <;> simp

/-- The first unequal field decides the comparison even with further fields appended. -/
def Compares (run : Result Ordering) (a b : List Nat) : Prop :=
  run = ok (compare a b) ∧
  ∀ xs ys : List Nat, compare (a ++ xs) (b ++ ys) = (compare a b).then (compare xs ys)

theorem equalField (p : Prop) [Decidable p] (b : Bool) :
    (if p then ok b else ok false) = ok (decide p && b) := by
  by_cases h : p <;> simp [h]

theorem flag_cmp (a b : KeyFlag) :
    KeyFlag.Insts.CoreCmpOrd.cmp a b = ok (compare a.toNat b.toNat) := by
  simp [KeyFlag.Insts.CoreCmpOrd.cmp, lift]

theorem dcqcn_cmp (a b : DcqcnTrafficKey) :
    Compares (DcqcnTrafficKey.Insts.CoreCmpOrd.cmp a b) (dcqcn a).seedWords (dcqcn b).seedWords := by
  simp only [Compares, DcqcnTrafficKey.Insts.CoreCmpOrd.cmp, flag_cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU32.cmp, core.cmp.impls.OrdU8.cmp,
    dcqcn, DcqcnInputs.seedWords, show compare (0 : Nat) 0 = .eq from rfl, Ordering.eq_then,
    List.cons_append, List.nil_append, List.compare_cons_cons,
    List.compare_nil_nil, Ordering.then_eq, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem plb_cmp (a b : Option PlbKey) :
    Compares (RustEndpoints.core.option.Option.Insts.CoreCmpOrd.cmp
      PlbKey.Insts.CoreCmpOrd a b) (plbWords a) (plbWords b) := by
  cases a <;> cases b
  case some.some =>
    simp only [Compares, RustEndpoints.core.option.Option.Insts.CoreCmpOrd.cmp,
      PlbKey.Insts.CoreCmpOrd.cmp,
      RustEndpoints.days_executor.plb.PlbConfig.Insts.CoreCmpOrd.cmp, lift, bind_ok,
      core.cmp.impls.OrdU32.cmp, plbWords, List.cons_append, List.nil_append,
      List.compare_cons_cons, List.compare_nil_nil, Ordering.then_eq, Ordering.then_assoc,
      show compare (1 : Nat) 1 = .eq from rfl, Ordering.eq_then]
    refine ⟨?_, fun _ _ => trivial⟩
    repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]
  all_goals exact ⟨rfl, fun _ _ => rfl⟩

theorem swift_cmp (a b : SwiftTrafficKey) :
    Compares (SwiftTrafficKey.Insts.CoreCmpOrd.cmp a b) (swiftWords a) (swiftWords b) := by
  have tail := plb_cmp a.plb b.plb
  simp only [Compares, SwiftTrafficKey.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU32.cmp, core.cmp.impls.OrdU8.cmp,
    swiftWords, swift, SwiftInputs.seedWords, List.cons_append, List.nil_append,
    tail.1, tail.2, List.compare_cons_cons, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem hpcc_cmp (a b : HpccTrafficKey) :
    Compares (HpccTrafficKey.Insts.CoreCmpOrd.cmp a b) (hpcc a).ordWords (hpcc b).ordWords := by
  simp only [Compares, HpccTrafficKey.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU32.cmp, core.cmp.impls.OrdU8.cmp,
    hpcc, HpccInputs.ordWords, List.cons_append, List.nil_append, List.compare_cons_cons,
    List.compare_nil_nil, Ordering.then_eq, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem nscc_cmp (a b : nscc.NsccTrafficKey) :
    Compares (nscc.NsccTrafficKey.Insts.CoreCmpOrd.cmp a b) (nsccWords a) (nsccWords b) := by
  simp only [Compares, nscc.NsccTrafficKey.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU8.cmp, nsccWords, List.cons_append,
    List.nil_append, List.compare_cons_cons, List.compare_nil_nil, Ordering.then_eq,
    Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

private theorem loss_cmp (a b : RustEndpoints.days_executor.falcon.FalconRecovery) :
    RustEndpoints.days_executor.falcon.FalconRecovery.Insts.CoreCmpOrd.cmp a b =
      ok (compare (lossWord a) (lossWord b)) := by
  cases a <;> cases b <;> rfl

theorem falcon_config_cmp (a b : RustEndpoints.days_executor.falcon.FalconConfig) :
    Compares (RustEndpoints.days_executor.falcon.FalconConfig.Insts.CoreCmpOrd.cmp a b)
      (falconConfigWords a) (falconConfigWords b) := by
  simp only [Compares, RustEndpoints.days_executor.falcon.FalconConfig.Insts.CoreCmpOrd.cmp, loss_cmp, lift,
    bind_ok, core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU32.cmp, falconConfigWords, List.cons_append,
    List.nil_append, List.compare_cons_cons, List.compare_nil_nil, Ordering.then_eq, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem falcon_cmp (a b : falcon.FalconTrafficKey) :
    Compares (falcon.FalconTrafficKey.Insts.CoreCmpOrd.cmp a b) (falconWords a) (falconWords b) := by
  have head := swift_cmp a.swift b.swift
  have tail := falcon_config_cmp a.config b.config
  simp only [Compares, falcon.FalconTrafficKey.Insts.CoreCmpOrd.cmp, falconWords, head.1, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, List.append_assoc, List.cons_append, head.2, List.compare_cons_cons,
    tail.1, tail.2, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

private theorem recovery_cmp (a b : RoceRecoveryKey) :
    Compares (RoceRecoveryKey.Insts.CoreCmpOrd.cmp a b) (recoveryWords a) (recoveryWords b) := by
  cases a <;> cases b
  · simp [Compares, RoceRecoveryKey.Insts.CoreCmpOrd.cmp, recoveryWords, recovery,
      RoceRecoveryInputs.ordWords, RoceRecoveryKey.read_discriminant]
  · simp [Compares, RoceRecoveryKey.Insts.CoreCmpOrd.cmp, recoveryWords, recovery,
      RoceRecoveryInputs.ordWords, RoceRecoveryKey.read_discriminant, List.compare_cons_cons,
      Nat.compare_eq_ite_lt]
    rfl
  · simp [Compares, RoceRecoveryKey.Insts.CoreCmpOrd.cmp, recoveryWords, recovery,
      RoceRecoveryInputs.ordWords, RoceRecoveryKey.read_discriminant, List.compare_cons_cons,
      Nat.compare_eq_ite_lt]
    rfl
  · rename_i ra la rb lb
    simp only [Compares, RoceRecoveryKey.Insts.CoreCmpOrd.cmp, recoveryWords, recovery,
      RoceRecoveryInputs.ordWords, core.cmp.impls.OrdU16.cmp,
      core.cmp.impls.OrdU32.cmp, lift, bind_ok, List.cons_append, List.nil_append,
      List.compare_cons_cons, List.compare_nil_nil, Ordering.then_eq, Ordering.then_assoc,
      show compare (1 : Nat) 1 = .eq from rfl, Ordering.eq_then]
    refine ⟨?_, fun _ _ => trivial⟩
    repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

private theorem control_cmp (a b : RoceControlKey) :
    Compares (RoceControlKey.Insts.CoreCmpOrd.cmp a b) (controlWords a) (controlWords b) := by
  cases a <;> cases b
  · rename_i a b
    simpa [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      List.compare_cons_cons] using dcqcn_cmp a b
  case Swift.Swift a b =>
    simpa [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      List.compare_cons_cons] using swift_cmp a b
  case Hpcc.Hpcc a b =>
    simpa [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      List.compare_cons_cons] using hpcc_cmp a b
  case Nscc.Nscc a b =>
    simpa [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      List.compare_cons_cons] using nscc_cmp a b
  case Falcon.Falcon a b =>
    simpa [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, FalconKey.Insts.CoreCmpOrd.cmp, controlWords,
      List.compare_cons_cons] using falcon_cmp a b
  all_goals
    simp [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      RoceControlKey.read_discriminant, List.compare_cons_cons, Nat.compare_eq_ite_lt]
  all_goals rfl

theorem roce_compares (a b : RoceTrafficKey) :
    Compares (RoceTrafficKey.Insts.CoreCmpOrd.cmp a b) (roceWords a) (roceWords b) := by
  have ctrl := control_cmp a.control b.control
  have recov := recovery_cmp a.recovery b.recovery
  simp only [Compares, RoceTrafficKey.Insts.CoreCmpOrd.cmp, ctrl.1, recov.1, flag_cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, roceWords, List.append_assoc, ctrl.2, qpWords, List.cons_append,
    List.nil_append, List.compare_cons_cons, Ordering.then_assoc, recov.2]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem roce_cmp (a b : RoceTrafficKey) :
    RoceTrafficKey.Insts.CoreCmpOrd.cmp a b = ok (compare (roceWords a) (roceWords b)) :=
  (roce_compares a b).1

theorem roce_partial_cmp (a b : RoceTrafficKey) :
    RoceTrafficKey.Insts.CoreCmpPartialOrdRoceTrafficKey.partial_cmp a b =
      ok (some (compare (roceWords a) (roceWords b))) := by
  simp [RoceTrafficKey.Insts.CoreCmpPartialOrdRoceTrafficKey.partial_cmp, roce_cmp]

theorem dcqcn_eq (a b : DcqcnTrafficKey) :
    DcqcnTrafficKey.Insts.CoreCmpPartialEqDcqcnTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [DcqcnTrafficKey.Insts.CoreCmpPartialEqDcqcnTrafficKey.eq,
    KeyFlag.Insts.CoreCmpPartialEqKeyFlag.eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [and_left_comm, and_comm]

theorem plb_eq (a b : Option PlbKey) :
    RustEndpoints.core.option.Option.Insts.CoreCmpPartialEqOption.eq
      PlbKey.Insts.CoreCmpPartialEqPlbKey a b = ok (decide (a = b)) := by
  cases a <;> cases b
  case some.some a b =>
    cases a
    cases b
    simp only [RustEndpoints.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      PlbKey.Insts.CoreCmpPartialEqPlbKey.eq,
      RustEndpoints.days_executor.plb.PlbConfig.Insts.CoreCmpPartialEqPlbConfig.eq, equalField]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp
  all_goals simp [RustEndpoints.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    read_discriminant]

theorem swift_eq (a b : SwiftTrafficKey) :
    SwiftTrafficKey.Insts.CoreCmpPartialEqSwiftTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [SwiftTrafficKey.Insts.CoreCmpPartialEqSwiftTrafficKey.eq, plb_eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [and_left_comm, and_comm]

theorem hpcc_eq (a b : HpccTrafficKey) :
    HpccTrafficKey.Insts.CoreCmpPartialEqHpccTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [HpccTrafficKey.Insts.CoreCmpPartialEqHpccTrafficKey.eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [and_left_comm, and_comm]

theorem nscc_eq (a b : nscc.NsccTrafficKey) :
    nscc.NsccTrafficKey.Insts.CoreCmpPartialEqNsccTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [nscc.NsccTrafficKey.Insts.CoreCmpPartialEqNsccTrafficKey.eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

private theorem loss_eq (a b : RustEndpoints.days_executor.falcon.FalconRecovery) :
    RustEndpoints.days_executor.falcon.FalconRecovery.Insts.CoreCmpPartialEqFalconRecovery.eq a b =
      ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [RustEndpoints.days_executor.falcon.FalconRecovery.Insts.CoreCmpPartialEqFalconRecovery.eq,
      RustEndpoints.days_executor.falcon.FalconRecovery.read_discriminant]

theorem falcon_config_eq (a b : RustEndpoints.days_executor.falcon.FalconConfig) :
    RustEndpoints.days_executor.falcon.FalconConfig.Insts.CoreCmpPartialEqFalconConfig.eq a b =
      ok (decide (a = b)) := by
  cases a
  cases b
  simp only [RustEndpoints.days_executor.falcon.FalconConfig.Insts.CoreCmpPartialEqFalconConfig.eq, loss_eq,
    equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [and_left_comm, and_comm]

theorem falcon_eq (a b : falcon.FalconTrafficKey) :
    falcon.FalconTrafficKey.Insts.CoreCmpPartialEqFalconTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [falcon.FalconTrafficKey.Insts.CoreCmpPartialEqFalconTrafficKey.eq, swift_eq, falcon_config_eq,
    bind_ok, decide_eq_true_eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [and_left_comm, and_comm]

private theorem control_eq (a b : RoceControlKey) :
    RoceControlKey.Insts.CoreCmpPartialEqRoceControlKey.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [RoceControlKey.Insts.CoreCmpPartialEqRoceControlKey.eq,
    RoceControlKey.read_discriminant, dcqcn_eq, swift_eq, hpcc_eq, nscc_eq,
    FalconKey.Insts.CoreCmpPartialEqFalconKey.eq, falcon_eq, lift, core.cmp.impls.PartialEqU8.eq]

private theorem recovery_eq (a b : RoceRecoveryKey) :
    RoceRecoveryKey.Insts.CoreCmpPartialEqRoceRecoveryKey.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [RoceRecoveryKey.Insts.CoreCmpPartialEqRoceRecoveryKey.eq,
    RoceRecoveryKey.read_discriminant, lift, core.cmp.impls.PartialEqU16.eq,
    core.cmp.impls.PartialEqU32.eq, equalField]

theorem roce_eq (a b : RoceTrafficKey) :
    RoceTrafficKey.Insts.CoreCmpPartialEqRoceTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [RoceTrafficKey.Insts.CoreCmpPartialEqRoceTrafficKey.eq, control_eq, recovery_eq,
    KeyFlag.Insts.CoreCmpPartialEqKeyFlag.eq, bind_ok, decide_eq_true_eq, equalField]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [and_assoc, and_left_comm, and_comm]

private theorem bool_nat (a b : Bool) : a.toNat = b.toNat ↔ a = b := by
  cases a <;> cases b <;> decide

theorem dcqcn_words (a b : DcqcnTrafficKey) :
    (dcqcn a).seedWords = (dcqcn b).seedWords ↔ a = b := by
  cases a
  cases b
  simp [dcqcn, DcqcnInputs.seedWords, UScalar.eq_equiv, bool_nat]

private theorem plb_words (a b : Option PlbKey) : plbWords a = plbWords b ↔ a = b := by
  cases a <;> cases b
  case some.some a b =>
    cases a
    cases b
    simp [plbWords, UScalar.eq_equiv]
  all_goals simp [plbWords]

theorem swift_words (a b : SwiftTrafficKey) :
    swiftWords a = swiftWords b ↔ a = b := by
  cases a
  cases b
  simp [swiftWords, swift, SwiftInputs.seedWords, UScalar.eq_equiv, plb_words]

theorem hpcc_words (a b : HpccTrafficKey) :
    (hpcc a).ordWords = (hpcc b).ordWords ↔ a = b := by
  cases a
  cases b
  simp [hpcc, HpccInputs.ordWords, UScalar.eq_equiv]

theorem nscc_words (a b : nscc.NsccTrafficKey) : nsccWords a = nsccWords b ↔ a = b := by
  cases a
  cases b
  simp [nsccWords, UScalar.eq_equiv]

theorem falcon_config_words (a b : RustEndpoints.days_executor.falcon.FalconConfig) :
    falconConfigWords a = falconConfigWords b ↔ a = b := by
  have loss (a b : RustEndpoints.days_executor.falcon.FalconRecovery) :
      lossWord a = lossWord b ↔ a = b := by
    cases a <;> cases b <;> simp [lossWord]
  cases a
  cases b
  simp [falconConfigWords, UScalar.eq_equiv, loss]

theorem falcon_words (a b : falcon.FalconTrafficKey) : falconWords a = falconWords b ↔ a = b := by
  rw [falconWords, falconWords, ← Std.compare_eq_iff_eq, (swift_cmp _ _).2]
  cases a
  cases b
  simp [swift_words, falcon_config_words, UScalar.eq_equiv]

private theorem control_words (a b : RoceControlKey) : controlWords a = controlWords b ↔ a = b := by
  cases a <;> cases b <;> simp [controlWords, dcqcn_words, swift_words, hpcc_words, nscc_words,
    falcon_words,
    UScalar.eq_equiv]

private theorem recovery_words (a b : RoceRecoveryKey) :
    (recovery a).ordWords = (recovery b).ordWords ↔ a = b := by
  cases a <;> cases b <;> simp [recovery, RoceRecoveryInputs.ordWords, UScalar.eq_equiv]

theorem roceWords_injective {a b : RoceTrafficKey} (same : roceWords a = roceWords b) :
    a = b := by
  rw [roceWords, roceWords, ← Std.compare_eq_iff_eq, (control_cmp _ _).2] at same
  cases a
  cases b
  simpa [control_words, qpWords, recoveryWords, recovery_words, UScalar.eq_equiv, bool_nat] using same

end KeyProof
