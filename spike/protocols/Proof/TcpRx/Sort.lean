import Proof.TcpRx.Funs
import Proof.Words

namespace TcpRxProof

open Aeneas Aeneas.Std Result
open RustTcpRx.image RustTcpRx.scalar

abbrev Span := Nat × Nat
abbrev Buffer := alloc.vec.Vec TcpReceiveRange

def span (x : TcpReceiveRange) : Span := (x.start.val, x.end.val)

abbrev extractedKey :=
  tcp_receive_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1TcpReceiveRangePairU64U64

abbrev extractedOrder := RustTcpRx.Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64

def lex (a b : TcpReceiveRange) : Prop :=
  a.start.val < b.start.val ∨ a.start.val = b.start.val ∧ a.end.val ≤ b.end.val

theorem key_injective (a b : TcpReceiveRange)
    (h : extractedKey.call_mut () a = extractedKey.call_mut () b) : a = b := by
  simp only [tcp_receive_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1TcpReceiveRangePairU64U64.call_mut,
    Result.ok.injEq, Prod.mk.injEq] at h
  cases a
  cases b
  simp_all

theorem comparator_total (a b : TcpReceiveRange) :
    ∃ o, RustTcpRx.compareKeys extractedKey extractedOrder a b = ok o ∧
      (o.isLE = true ↔ lex a b) := by
  simp only [RustTcpRx.compareKeys,
    tcp_receive_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1TcpReceiveRangePairU64U64.call_mut,
    RustTcpRx.Pair.Insts.CoreCmpOrd.cmp, bind_ok]
  change ∃ o : Ordering, (match compare a.start.val b.start.val with
    | .lt => ok Ordering.lt
    | .eq => ok (compare a.end.val b.end.val)
    | .gt => ok Ordering.gt) = ok o ∧ (o.isLE = true ↔ lex a b)
  cases h : compare a.start.val b.start.val with
  | lt =>
    have := compare_lt_iff_lt.mp h
    exact ⟨.lt, rfl, by simp [lex, this]⟩
  | eq =>
    have := compare_eq_iff_eq.mp h
    exact ⟨compare a.end.val b.end.val, rfl, by
      rw [Ordering.isLE_iff_ne_gt, ← ne_eq, compare_le_iff_le]
      simp [lex, this]⟩
  | gt =>
    have := compare_gt_iff_gt.mp h
    exact ⟨.gt, rfl, by simp [lex, Nat.not_lt.mpr this.le, Nat.ne_of_gt this]⟩

private theorem key_order (a b : TcpReceiveRange) :
    RustTcpRx.keyLE extractedKey extractedOrder a b = true ↔ lex a b := by
  obtain ⟨o, eo, ho⟩ := comparator_total a b
  unfold RustTcpRx.keyLE
  rw [eo]
  simpa [Option.ofResult] using ho

private theorem lex_antisymm (a b : TcpReceiveRange) (ha : lex a b) (hb : lex b a) : a = b := by
  unfold lex at ha hb
  apply key_injective
  simp only [tcp_receive_range.closure.Insts.CoreOpsFunctionFnMutTupleShared1TcpReceiveRangePairU64U64.call_mut,
    Result.ok.injEq, Prod.mk.injEq, UScalar.eq_equiv]
  exact ⟨⟨by omega, by omega⟩, trivial⟩

theorem sort_contract (s : Slice TcpReceiveRange) :
    ∃ sorted, RustTcpRx.core.slice.Slice.sort_unstable_by_key extractedKey extractedOrder s () =
        ok sorted ∧ sorted.val.Perm s.val ∧ sorted.val.Pairwise lex ∧
      ∀ ys : List TcpReceiveRange, ys.Perm s.val → ys.Pairwise lex → ys = sorted.val := by
  let le := RustTcpRx.keyLE extractedKey extractedOrder
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, key_order, lex]
    intros
    omega
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, key_order, lex]
    intros
    omega
  have perm := List.mergeSort_perm s.val le
  have ordered := (List.pairwise_mergeSort trans total s.val).imp
    (fun {a b} hab => (key_order a b).mp hab)
  unfold RustTcpRx.core.slice.Slice.sort_unstable_by_key
  refine ⟨_, rfl, ?_⟩
  simp only [Slice.from_val]
  refine ⟨perm, ordered, ?_⟩
  intro ys hp hs
  exact List.Perm.eq_of_pairwise (fun a b _ _ => lex_antisymm a b)
    hs ordered (hp.trans perm.symm)

end TcpRxProof
