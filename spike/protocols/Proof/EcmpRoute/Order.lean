import Proof.EcmpRoute.Priority

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.compile RustEcmpRoute.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog

/-- The pinned core Bool comparator branches on the signed difference of
    two values from {0,1}. The unsafe default is unreachable in every case. -/
theorem bool_cmp (a b : Bool) : RustEcmpRoute.Bool.Insts.CoreCmpOrd.cmp a b =
    match (a.toNat : Int) - b.toNat with
    | -1 => ok .lt
    | 0 => ok .eq
    | 1 => ok .gt
    | _ => fail .undef := by
  cases a <;> cases b <;> rfl

/-- No unequal fields are proper prefixes. Later tie-breakers may be
    appended without changing the first unequal field. -/
def Compares (run : Result Ordering) (a b : List Nat) : Prop :=
  run = ok (compare a b) ∧
    ∀ xs ys : List Nat, compare (a ++ xs) (b ++ ys) = (compare a b).then (compare xs ys)

def pairing : PairingPolicy → Pairing
  | .Random => .random
  | .SwitchOffsetHalf => .switchOffsetHalf
  | .SameSwitchNext => .sameSwitchNext

def termination : Termination → TerminationInputs
  | .Bytes b => .bytes b.val
  | .DurationNs d => .durationNs d.val

def termWords (t : Termination) :=
  ((TrafficInputs.ordKey ⟨0,0,0,termination t,.constant⟩).drop 3).take 2

def kindWords (k : TrafficKindInputs) :=
  (TrafficInputs.ordKey ⟨0,0,0,.bytes 0,k⟩).drop 5

def traffic (t : TrafficKey) (k : TrafficKindInputs) : TrafficInputs :=
  ⟨t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val, termination t.termination, k⟩

theorem split_traffic (t : TrafficKey) (k : TrafficKindInputs) :
    (traffic t k).ordKey =
      [t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val] ++
        termWords t.termination ++ kindWords k := by
  cases h : t.termination <;> cases k <;> simp only [traffic, h] <;> rfl

theorem pairing_cmp (a b : PairingPolicy) :
    PairingPolicy.Insts.CoreCmpOrd.cmp a b = ok (compare (pairing a).ordTag (pairing b).ordTag) := by
  cases a <;> cases b <;> simp [PairingPolicy.Insts.CoreCmpOrd.cmp,
    PairingPolicy.read_discriminant, core.cmp.impls.OrdIsize.cmp, pairing, Pairing.ordTag] <;> rfl

theorem termination_cmp (a b : Termination) :
    Compares (Termination.Insts.CoreCmpOrd.cmp a b) (termWords a) (termWords b) := by
  cases a <;> cases b <;>
    simp [Compares, Termination.Insts.CoreCmpOrd.cmp, termWords, termination, TrafficInputs.ordKey,
      core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdIsize.cmp, Termination.read_discriminant,
      List.compare_cons_cons, Ordering.then_assoc] <;> rfl

theorem dcqcn_cmp (a b : DcqcnTrafficKey) :
    Compares (DcqcnTrafficKey.Insts.CoreCmpOrd.cmp a b) (dcqcn a).seedWords (dcqcn b).seedWords := by
  simp only [Compares, DcqcnTrafficKey.Insts.CoreCmpOrd.cmp, RustEcmpRoute.Bool.Insts.CoreCmpOrd.cmp,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU32.cmp, core.cmp.impls.OrdU8.cmp,
    lift, bind_ok, dcqcn, DcqcnInputs.seedWords, List.cons_append, List.nil_append,
    List.compare_cons_cons, List.compare_nil_nil, Ordering.then_eq, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

end EcmpRouteProof
