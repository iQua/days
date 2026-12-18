import Proof.EcmpRoute.FlowSet

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog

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

/-- The ordinal-table invariant can equivalently be checked on the
    actual LeanGuard keys. Strict order entails distinct keys. -/
theorem canonical_iff (rs : Slice RoceTrafficKey) :
    Canonical rs ↔ rs.val.Pairwise (fun a b => kindWords (roce a) < kindWords (roce b)) := by
  have same (a b : RoceTrafficKey) : RoceTrafficKey.Insts.CoreCmpOrd.cmp a b = ok .lt ↔
      kindWords (roce a) < kindWords (roce b) := by
    rw [(roce_cmp a b).1]
    simp [list_before]
  exact ⟨fun h => List.Pairwise.imp (fun {a b} => (same a b).mp) h,
    fun h => List.Pairwise.imp (fun {a b} => (same a b).mpr) h⟩

theorem canonical_distinct (rs : Slice RoceTrafficKey) (sorted : Canonical rs) :
    (rs.val.map (fun r => kindWords (roce r))).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp _ ((canonical_iff rs).mp sorted)
  intro a b lt eq
  change kindWords (roce a) = kindWords (roce b) at eq
  rw [eq] at lt
  simp at lt

theorem order_iff (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : FlowSetKey) (ka kb : TrafficKindInputs)
    (left : trafficKind rs a.traffic.kind = some ka) (right : trafficKind rs b.traffic.kind = some kb) :
    (FlowSetKey.Insts.CoreCmpOrd.cmp a b = ok .lt ↔ manifestOrder a ka < manifestOrder b kb) ∧
    (FlowSetKey.Insts.CoreCmpOrd.cmp a b = ok .eq ↔ manifestOrder a ka = manifestOrder b kb) := by
  rw [flow_set_cmp rs sorted a b ka kb left right]
  simp [list_before]

/-- The two adjacent-key guards of checkFlowSets select exactly the
    duplicate and strictly increasing cases of the Rust comparator. -/
theorem ordinal_iff (rs : Slice RoceTrafficKey) (sorted : Canonical rs)
    (a b : FlowSetKey) (ka kb : TrafficKindInputs) (prevDup dupOrd : Nat)
    (left : trafficKind rs a.traffic.kind = some ka) (right : trafficKind rs b.traffic.kind = some kb) :
    (let prevKey := some (manifestOrder a ka)
     let key := manifestOrder b kb
     if prevKey == some key then dupOrd == prevDup + 1
     else prevKey.all (· < key) && dupOrd == 0) = true ↔
      (FlowSetKey.Insts.CoreCmpOrd.cmp a b = ok .eq ∧ dupOrd = prevDup + 1) ∨
      (FlowSetKey.Insts.CoreCmpOrd.cmp a b = ok .lt ∧ dupOrd = 0) := by
  obtain ⟨earlier, same⟩ := order_iff rs sorted a b ka kb left right
  rw [earlier, same]
  by_cases eq : manifestOrder a ka = manifestOrder b kb
  · simp [eq]
  · simp [eq]

end EcmpRouteProof
