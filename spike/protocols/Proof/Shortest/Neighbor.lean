import Proof.Shortest.Score

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.MinScoredNode.Insts
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple

def Frontier (h : List MinScoredNode) (k : Nat) : Prop :=
  ∀ x ∈ h, Regular x ∧ x.score.2.2.val ≤ k

theorem append_candidate (h : List MinScoredNode) (d : Usize) (v : U32)
    (front : Frontier h d.val) (room : h.length < Usize.max) :
    RustShortest.alloc.collections.binary_heap.BinaryHeap.push (A := alloc.alloc.Global)
      CoreCmpOrd h (candidate d v) = ok (h ++ [candidate d v]) := by
  rw [RustShortest.alloc.collections.binary_heap.BinaryHeap.push, ite_eq_left room, siftUp]
  split
  · rfl
  next nonzero =>
    have bound : (h.length - 1) / 2 < h.length := by omega
    obtain ⟨repr, prior⟩ := front _ (List.getElem_mem bound)
    have le : CoreCmpOrd.partialOrdInst.le (candidate d v) h[(h.length - 1) / 2] = ok true := by
      conv => lhs; rhs; rw [show h[(h.length - 1) / 2] = _ from repr]
      rw [heap_le, decide_eq_true prior]
    change core.cmp.PartialOrd.le_body CoreCmpPartialOrdMinScoredNode.partial_cmp (candidate d v) h[(h.length - 1) / 2] = ok true at le
    simp only [List.getElem?_append_left bound, List.getElem?_eq_getElem bound, le, bind_ok,
      ↓reduceIte]

structure Scratch where
  distance : Usize
  scores : alloc.vec.Vec (Option Score)
  parents : alloc.vec.Vec Usize
  origin : Usize
  heap : List MinScoredNode

abbrev Frame := FatTreeSearch.search.closure

abbrev Updates := Frame × (Frame → Frame) × (Frame → Frame) × (Frame → Frame) × (Frame → Frame)

def frame (s : Scratch) : Frame := ((), s.distance, s.scores, s.parents, s.origin, s.heap)

/-- Each of the four captures has its own backward write. The distance
    and source borrow are immutable. -/
def writes (s out : Scratch) :
    Updates :=
  (frame out,
    fun c => let (p, _, _, _, _, _) := c
             (p, s.distance, s.scores, s.parents, s.origin, s.heap),
    fun c => let (_, _, xs, _, _, _) := c
             ((), s.distance, xs, s.parents, s.origin, s.heap),
    fun c => let (_, _, _, ys, _, _) := c
             ((), s.distance, s.scores, ys, s.origin, s.heap),
    fun c => let (_, _, _, _, _, h) := c
             ((), s.distance, s.scores, s.parents, s.origin, h))

def changeAt (s : Scratch) (n : U32) (d : Usize) (heap : List MinScoredNode) : Scratch :=
  { s with
    scores := s.scores.set (index n) (some (d, 0#usize, d))
    parents := s.parents.set (index n) s.origin
    heap }

def improve (s : Scratch) (n : U32) (d : Usize) : Result Updates := do
  if n.val < s.parents.val.length then
    let heap ← RustShortest.alloc.collections.binary_heap.BinaryHeap.push (A := alloc.alloc.Global)
      CoreCmpOrd s.heap (candidate d n)
    ok (writes s (changeAt s n d heap))
  else fail .arrayOutOfBounds

/-- Exact control flow, including which vectors are accessed.
    A non-improving score does not require a parent entry. -/
theorem neighbor_exact (s : Scratch) (n : U32) :
    call_mut (frame s) n = (do
      let d ← s.distance + 1#usize
      match s.scores.val[n.val]? with
      | none => fail .arrayOutOfBounds
      | some none => improve s n d
      | some (some old) =>
        if old.2.2.val ≤ d.val then ok (writes s s) else improve s n d) := by
  simp only [call_mut, frame, FatTreeSearch.search.closure, SearchProbe.examine_neighbour, bind_ok, (index_word n).1,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
    alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq, (index_word n).2]
  apply congrArg (fun k : Usize → Result Updates => (s.distance + 1#usize : Result Usize) >>= k)
  funext d
  cases s.scores.val[n.val]? with
  | none => simp
  | some old =>
    by_cases haveParent : n.val < s.parents.val.length
    · rw [List.getElem?_eq_getElem haveParent]
      rcases old with _ | ⟨a,b,c⟩ <;>
        simp [bind_ok, SearchProbe.write_scratch_cells, improve, haveParent,
          ge_iff_le, UScalar.le_equiv, candidate, changeAt, writes, frame] <;> rfl
    · rw [List.getElem?_eq_none (by omega)]
      rcases old with _ | ⟨a,b,c⟩ <;>
        simp [bind_ok, improve, haveParent, ge_iff_le, UScalar.le_equiv, writes, frame] <;> rfl

end ShortestProof
