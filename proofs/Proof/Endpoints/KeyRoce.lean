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

theorem swift_cmp (a b : SwiftTrafficKey) :
    Compares (SwiftTrafficKey.Insts.CoreCmpOrd.cmp a b) (swift a).seedWords (swift b).seedWords := by
  simp only [Compares, SwiftTrafficKey.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU32.cmp, core.cmp.impls.OrdU8.cmp,
    swift, SwiftInputs.seedWords, List.cons_append, List.nil_append, List.compare_cons_cons,
    List.compare_nil_nil, Ordering.then_eq, Ordering.then_assoc]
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

private def recoveryWords (r : RoceRecoveryKey) : List Nat := (recovery r).ordWords

private def controlWords : RoceControlKey → List Nat
  | .Dcqcn d => 5 :: (dcqcn d).seedWords
  | .LineRate p => [6, p.val]
  | .Swift s => 7 :: (swift s).seedWords
  | .Hpcc h => 8 :: (hpcc h).ordWords

private def qpWords (r : RoceTrafficKey) : List Nat :=
  [r.retransmit_timeout_ns.val, r.ack_every_packets.val, r.nack_interval_ns.val,
    r.duplicate_ack.toNat, r.ack_size_bytes.val, r.window_bytes.val, r.variable_window.toNat] ++
    recoveryWords r.recovery

private theorem split_roce (r : RoceTrafficKey) :
    roceWords r = controlWords r.control ++ qpWords r := by
  unfold roceWords roce
  cases r.control <;> simp [controlWords, qpWords, recoveryWords, FlowSpec.kindWords, TrafficInputs.ordKey,
    List.append_assoc]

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
  all_goals
    simp [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      RoceControlKey.read_discriminant, List.compare_cons_cons, Nat.compare_eq_ite_lt]
  all_goals rfl

theorem roce_compares (a b : RoceTrafficKey) :
    Compares (RoceTrafficKey.Insts.CoreCmpOrd.cmp a b) (roceWords a) (roceWords b) := by
  have ctrl := control_cmp a.control b.control
  have recov := recovery_cmp a.recovery b.recovery
  simp only [Compares, RoceTrafficKey.Insts.CoreCmpOrd.cmp, ctrl.1, recov.1, flag_cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, split_roce, List.append_assoc, ctrl.2, qpWords, List.cons_append,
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

theorem swift_eq (a b : SwiftTrafficKey) :
    SwiftTrafficKey.Insts.CoreCmpPartialEqSwiftTrafficKey.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [SwiftTrafficKey.Insts.CoreCmpPartialEqSwiftTrafficKey.eq, equalField]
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

private theorem control_eq (a b : RoceControlKey) :
    RoceControlKey.Insts.CoreCmpPartialEqRoceControlKey.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [RoceControlKey.Insts.CoreCmpPartialEqRoceControlKey.eq,
    RoceControlKey.read_discriminant, dcqcn_eq, swift_eq, hpcc_eq, lift, core.cmp.impls.PartialEqU8.eq]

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

theorem swift_words (a b : SwiftTrafficKey) :
    (swift a).seedWords = (swift b).seedWords ↔ a = b := by
  cases a
  cases b
  simp [swift, SwiftInputs.seedWords, UScalar.eq_equiv]

theorem hpcc_words (a b : HpccTrafficKey) :
    (hpcc a).ordWords = (hpcc b).ordWords ↔ a = b := by
  cases a
  cases b
  simp [hpcc, HpccInputs.ordWords, UScalar.eq_equiv]

private theorem control_words (a b : RoceControlKey) : controlWords a = controlWords b ↔ a = b := by
  cases a <;> cases b <;> simp [controlWords, dcqcn_words, swift_words, hpcc_words, UScalar.eq_equiv]

private theorem recovery_words (a b : RoceRecoveryKey) :
    (recovery a).ordWords = (recovery b).ordWords ↔ a = b := by
  cases a <;> cases b <;> simp [recovery, RoceRecoveryInputs.ordWords, UScalar.eq_equiv]

theorem roceWords_injective {a b : RoceTrafficKey} (same : roceWords a = roceWords b) :
    a = b := by
  rw [split_roce, split_roce, ← Std.compare_eq_iff_eq, (control_cmp _ _).2] at same
  cases a
  cases b
  simpa [control_words, qpWords, recoveryWords, recovery_words, UScalar.eq_equiv, bool_nat] using same

end KeyProof
