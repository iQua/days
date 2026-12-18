import Proof.EcmpRoute.Order

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog

def controlWords : RoceControlKey → List Nat
  | .Dcqcn d => 4 :: (dcqcn d).seedWords
  | .LineRate p => [5, p.val]

def qpWords (r : RoceTrafficKey) : List Nat :=
  [r.retransmit_timeout_ns.val, r.ack_every_packets.val, r.nack_interval_ns.val,
    r.duplicate_ack.toNat, r.ack_size_bytes.val, r.window_bytes.val, r.variable_window.toNat]

theorem split_roce (r : RoceTrafficKey) :
    kindWords (roce r) = controlWords r.control ++ qpWords r := by
  unfold roce
  cases r.control <;> rfl

theorem control_cmp (a b : RoceControlKey) :
    Compares (RoceControlKey.Insts.CoreCmpOrd.cmp a b) (controlWords a) (controlWords b) := by
  cases a <;> cases b
  · rename_i a b
    simpa [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      List.compare_cons_cons] using dcqcn_cmp a b
  all_goals
    simp [Compares, RoceControlKey.Insts.CoreCmpOrd.cmp, controlWords,
      core.cmp.impls.OrdU8.cmp, core.cmp.impls.OrdIsize.cmp, RoceControlKey.read_discriminant,
      List.compare_cons_cons, Nat.compare_eq_ite_lt]
  all_goals rfl

theorem roce_cmp (a b : RoceTrafficKey) :
    Compares (RoceTrafficKey.Insts.CoreCmpOrd.cmp a b) (kindWords (roce a)) (kindWords (roce b)) := by
  have control := control_cmp a.control b.control
  simp only [Compares, RoceTrafficKey.Insts.CoreCmpOrd.cmp, control.1, RustEcmpRoute.Bool.Insts.CoreCmpOrd.cmp,
    core.cmp.impls.OrdU64.cmp, lift, bind_ok, split_roce, List.append_assoc, control.2,
    qpWords, List.cons_append, List.nil_append, List.compare_cons_cons, List.compare_nil_nil,
    Ordering.then_eq, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

/-- Canonical tables contain the distinct keys in increasing Rust Ord order. -/
def Canonical (rs : Slice RoceTrafficKey) : Prop :=
  rs.val.Pairwise (fun a b => RoceTrafficKey.Insts.CoreCmpOrd.cmp a b = ok .lt)

/-- The ordinal and inline comparisons agree for every selected pair,
    including equal ranks and different controller variants. -/
theorem rank_cmp (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (i j : U64) (a b : RoceTrafficKey) (left : rs.val[i.val]? = some a) (right : rs.val[j.val]? = some b) :
    Compares (ok (compare i.val j.val)) (kindWords (roce a)) (kindWords (roce b)) := by
  refine ⟨?_, (roce_cmp a b).2⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp right
  have ordered := List.pairwise_iff_getElem.mp sorted
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · rw [Nat.compare_eq_lt.mpr lt, ← (roce_cmp _ _).1, ordered _ _ hi hj lt]
  · rw [Nat.compare_eq_eq.mpr eq]
    simp [eq]
  · rw [Nat.compare_eq_gt.mpr gt, Std.OrientedOrd.eq_swap]
    have before := ordered _ _ hj hi gt
    rw [(roce_cmp _ _).1] at before
    simp at before
    rw [before]
    rfl

end EcmpRouteProof
