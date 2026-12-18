import Proof.Shortest.Funs
import Proof.Words

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.MinScoredNode.Insts

def index (n : U32) := UScalar.cast .Usize n

theorem index_word (n : U32) :
    RustShortest.petgraph.graph_impl.NodeIndex.index
      RustShortest.U32.Insts.PetgraphGraph_implIndexType n = ok (index n) ∧
      (index n).val = n.val := by
  refine ⟨rfl, ?_⟩
  rw [index, UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq]
  have := U32.le_max n
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem serves (s : FatTreeSearch) (u v : U32) :
    s.serves u v = ok (decide (u.val < s.params.1.val ∧ v.val < s.params.1.val)) := by
  rcases s with ⟨⟨a, b, c⟩, scores, parents, queue, source, probe⟩
  simp [FatTreeSearch.serves, (index_word u).1, (index_word v).1, (index_word u).2,
    (index_word v).2]
  split <;> simp_all

abbrev Score := Usize × Usize × Usize

def before (x y : Score) : Prop :=
  x.1.val < y.1.val ∨ (x.1 = y.1 ∧
    (x.2.1.val < y.2.1.val ∨ (x.2.1 = y.2.1 ∧ x.2.2.val < y.2.2.val)))

instance (x y : Score) : Decidable (before x y) := by unfold before; infer_instance

theorem score_eq (x y : Score) :
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize core.cmp.PartialEqUsize x y = ok (decide (x = y)) := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨d, e, f⟩
  by_cases h : a = d <;> by_cases i : b = e <;>
    simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, liftFun2, h, i]

theorem score_lt (x y : Score) :
    TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.lt core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize x y = ok (decide (before x y)) := by
  by_cases h : x.1 = y.1 <;> by_cases i : x.2.1 = y.2.1 <;>
    simp [TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.lt,
      core.cmp.impls.PartialOrdUsize.lt, liftFun2, before, h, i]

def rank (x y : Score) : Ordering :=
  if x = y then .eq else if before x y then .gt else .lt

theorem compare_all (x y : MinScoredNode) :
    CoreCmpOrd.cmp x y = ok (rank x.score y.score) ∧
    CoreCmpPartialOrdMinScoredNode.partial_cmp x y = ok (some (rank x.score y.score)) ∧
    CoreCmpPartialEqMinScoredNode.eq x y = ok (decide (x.score = y.score)) := by
  have cmp : CoreCmpOrd.cmp x y = ok (rank x.score y.score) := by
    simp [CoreCmpOrd.cmp, score_eq, core.cmp.impls.PartialOrdShared.lt,
      score_lt, rank]
    split_ifs <;> rfl
  refine ⟨cmp, by rw [CoreCmpPartialOrdMinScoredNode.partial_cmp, cmp, bind_ok], ?_⟩
  rw [CoreCmpPartialEqMinScoredNode.eq, cmp, bind_ok, rank]
  split_ifs with h
  · rw [decide_eq_true h]; rfl
  all_goals rw [decide_eq_false h]; rfl

def candidate (g : Usize) (u : U32) : MinScoredNode := ⟨(g, 0#usize, g), u⟩

def entry (x : MinScoredNode) := (x.score.2.2.val, x.node.val)

def Regular (x : MinScoredNode) : Prop := x = candidate x.score.2.2 x.node

theorem compare_distance (d e : Usize) (u v : U32) :
    CoreCmpOrd.cmp (candidate d u) (candidate e v) = ok (compare e.val d.val) := by
  rw [(compare_all _ _).1]
  simp only [candidate, rank, before, Prod.mk.injEq, and_self, true_and, UScalar.eq_equiv]
  rw [Nat.compare_eq_ite_lt]
  split_ifs <;> first | rfl | omega

/-- Both the left-vs-right comparison during a pop, and the new
    element vs parent comparison during a push, use this reversed order. -/
theorem heap_le (d e : Usize) (u v : U32) :
    CoreCmpOrd.partialOrdInst.le (candidate d u) (candidate e v) =
      ok (decide (e.val ≤ d.val)) := by
  change core.cmp.PartialOrd.le_body CoreCmpPartialOrdMinScoredNode.partial_cmp _ _ = _
  simp only [core.cmp.PartialOrd.le_body, CoreCmpPartialOrdMinScoredNode.partial_cmp,
    compare_distance, bind_ok]
  rw [Nat.compare_eq_ite_lt]
  split_ifs <;> simp <;> omega

end ShortestProof
