import Proof.Endpoints.KeyRoce

namespace KeyProof

open Aeneas.Std Result RustEndpoints.scenario.compile RustEndpoints.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog FlowSpec

variable {rs : List RoceTrafficKey}

/-- Strict order in the shared table makes a comparison of two ranks equivalent
to comparing the two resolved queue pairs, even when the same slot is reused. -/
private theorem rank_cmp (canon : Canonical rs) {i j : U64} {a b : RoceTrafficKey}
    (left : rs[i.val]? = some a) (right : rs[j.val]? = some b) :
    Compares (ok (compare i.val j.val)) (roceWords a) (roceWords b) := by
  refine ⟨?_, (roce_compares a b).2⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp right
  have ordered := List.pairwise_iff_getElem.mp canon
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · rw [Nat.compare_eq_lt.mpr lt, (list_before _ _).mpr (ordered _ _ hi hj lt)]
  · simp [eq]
  · rw [Nat.compare_eq_gt.mpr gt, Std.OrientedOrd.eq_swap,
      (list_before _ _).mpr (ordered _ _ hj hi gt)]
    rfl

theorem kind_cmp (canon : Canonical rs) {a b : TrafficKind} {ka kb : TrafficKindInputs}
    (left : trafficKind rs a = some ka) (right : trafficKind rs b = some kb) :
    Compares (TrafficKind.Insts.CoreCmpOrd.cmp a b) (kindWords ka) (kindWords kb) := by
  cases a <;> cases b
  case Roce.Roce i j =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp left
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp right
    exact rank_cmp canon (i := i) (j := j) ha hb
  case Dcqcn.Dcqcn a b =>
    simp only [trafficKind, Option.some.injEq] at left right
    subst ka kb
    change Compares _ (3 :: (dcqcn a).seedWords) (3 :: (dcqcn b).seedWords)
    simpa [Compares, TrafficKind.Insts.CoreCmpOrd.cmp, List.compare_cons_cons] using dcqcn_cmp a b
  all_goals repeat' cases_type TcpAlgorithm
  all_goals
    simp only [trafficKind, Option.some.injEq, Option.map_eq_some_iff] at left right
    first | subst ka | obtain ⟨ra, _, rfl⟩ := left
    first | subst kb | obtain ⟨rb, _, rfl⟩ := right
    try (cases control : ra.control <;> simp only [roce, control])
    try (cases control : rb.control <;> simp only [roce, control])
  all_goals
    simp [Compares, TrafficKind.Insts.CoreCmpOrd.cmp, TcpAlgorithm.Insts.CoreCmpOrd.cmp,
      TrafficKind.read_discriminant, TcpAlgorithm.read_discriminant,
      kindWords, TrafficInputs.ordKey, List.compare_cons_cons, Nat.compare_eq_ite_lt]
  all_goals rfl

private def termWords (t : Termination) : List Nat :=
  ((TrafficInputs.ordKey ⟨0, 0, 0, termination t, .constant⟩).drop 3).take 2

private theorem term_cmp (a b : Termination) :
    Compares (Termination.Insts.CoreCmpOrd.cmp a b) (termWords a) (termWords b) := by
  cases a <;> cases b <;>
    simp [Compares, Termination.Insts.CoreCmpOrd.cmp, termWords, termination, TrafficInputs.ordKey,
      Termination.read_discriminant, List.compare_cons_cons, Ordering.then_assoc] <;> rfl

private theorem split_traffic (t : TrafficKey) (k : TrafficKindInputs) :
    TrafficInputs.ordKey ⟨t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val,
      termination t.termination, k⟩ =
      [t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val] ++
        termWords t.termination ++ kindWords k := by
  cases t.termination <;> cases k <;> rfl

theorem traffic_cmp (canon : Canonical rs) {a b : TrafficKey} {ta tb : TrafficInputs}
    (left : traffic rs a = some ta) (right : traffic rs b = some tb) :
    Compares (TrafficKey.Insts.CoreCmpOrd.cmp a b) ta.ordKey tb.ordKey := by
  obtain ⟨ka, ha, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨kb, hb, rfl⟩ := Option.map_eq_some_iff.mp right
  have term := term_cmp a.termination b.termination
  have kind := kind_cmp canon ha hb
  simp only [Compares, TrafficKey.Insts.CoreCmpOrd.cmp, term.1, kind.1, core.cmp.impls.OrdU64.cmp,
    lift, bind_ok, split_traffic, List.append_assoc, term.2, kind.2, List.cons_append,
    List.nil_append, List.compare_cons_cons, Ordering.then_assoc]
  refine ⟨?_, fun _ _ => trivial⟩
  repeat' split <;> simp_all only [Ordering.lt_then, Ordering.eq_then, Ordering.gt_then]

theorem Compares.same {run : Result Ordering} {a b : List Nat} (h : Compares run a b)
    (xs ys : List Nat) : a ++ xs = b ++ ys ↔ a = b ∧ xs = ys := by
  rw [← Std.compare_eq_iff_eq, h.2]
  simp

private theorem term_words (a b : Termination) : termWords a = termWords b ↔ a = b := by
  cases a <;> cases b <;> simp [termWords, termination, TrafficInputs.ordKey, UScalar.eq_equiv]

private theorem kind_cmp_eq (a b : TrafficKind) :
    TrafficKind.Insts.CoreCmpOrd.cmp a b = ok .eq ↔ a = b := by
  cases a <;> cases b
  case Dcqcn.Dcqcn a b =>
    simp [TrafficKind.Insts.CoreCmpOrd.cmp, (dcqcn_cmp a b).1, dcqcn_words]
  all_goals repeat' cases_type TcpAlgorithm
  all_goals
    simp [TrafficKind.Insts.CoreCmpOrd.cmp, TcpAlgorithm.Insts.CoreCmpOrd.cmp,
      TrafficKind.read_discriminant, TcpAlgorithm.read_discriminant, UScalar.eq_equiv]

theorem traffic_eq_iff (canon : Canonical rs) {a b : TrafficKey} {ta tb : TrafficInputs}
    (left : traffic rs a = some ta) (right : traffic rs b = some tb) :
    a = b ↔ ta.ordKey = tb.ordKey := by
  obtain ⟨ka, ha, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨kb, hb, rfl⟩ := Option.map_eq_some_iff.mp right
  have kinds : kindWords ka = kindWords kb ↔ a.kind = b.kind := by
    simpa only [(kind_cmp canon ha hb).1, ok.injEq, Std.compare_eq_iff_eq] using
      kind_cmp_eq a.kind b.kind
  rw [split_traffic, split_traffic]
  simp only [List.cons_append, List.nil_append, List.cons.injEq,
    (term_cmp a.termination b.termination).same, term_words, kinds]
  cases a
  cases b
  simp [UScalar.eq_equiv]

end KeyProof
