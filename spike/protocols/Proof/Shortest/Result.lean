import Proof.Shortest.Path

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private shortestPaths popNearest from LeanGuard.Days.EcmpEventLog

theorem recover (src dst : U32) (paths : Paths) (p : List Nat) (s : Scratch)
    (tree : Rooted src paths) (parents : Parents s paths)
    (machine : FatTreeSearch) (same : machine.came_from = s.parents)
    (present : paths[dst.val]? = some p) :
    ∃ out, machine.path_from_came_from src dst = ok out ∧
      out.val.map UScalar.val = p.reverse := by
  obtain ⟨tail, _, rfl, _⟩ := parents _ _ present
  have length := path_size tree parents _ _ present
  let initial : alloc.vec.Vec U32 := alloc.slice.Slice.into_vec
    (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [dst]))
  have init : initial.val = [dst] := rfl
  have start : paths[(index dst).val]? = some ((index dst).val :: tail) := by
    rw [(index_word dst).2, present]
  obtain ⟨buf, walk, values⟩ :=
    climb tree parents machine same (index dst) tail initial start (by
      rw [init, List.length_singleton, Nat.add_comm]; exact length)
  simp only [FatTreeSearch.path_from_came_from, (index_word src).1, (index_word dst).1,
    lift, bind_ok]
  rw [walk, bind_ok]
  simp only [alloc.vec.Vec.deref_mut]
  refine ⟨_, rfl, ?_⟩
  simp only [alloc.vec.Vec.val, core.slice.Slice.reverse, Slice.from_val, List.map_reverse]
  rw [alloc.vec.Vec.val] at values
  rw [values, init]
  rfl

/-- End-to-end for a queried destination given the remaining outer
    traversal obligations. The returned forward path is exactly the
    argument to materializeHops at EcmpEventLog.lean:1208–1210. -/
theorem queried_path (adj : Graph) (src dst : U32) (s post out : Scratch) (xs : List U32)
    (start : Start s src) (fuel : 0 < adj.size)
    (edges : adj.getD src.val [] = xs.map UScalar.val) (calls : Scan s xs post)
    (remaining : Traversal adj (adj.size - 1) post out)
    (machine : FatTreeSearch) (scores : machine.scores = out.scores)
    (parents : machine.came_from = out.parents)
    (bound : dst.val < machine.scores.val.length) :
    machine.scores.val[dst.val].isSome = (shortestPaths adj src.val).contains dst.val ∧
    ∀ p, (shortestPaths adj src.val)[dst.val]? = some p →
      ∃ v, machine.path_from_came_from src dst = ok v ∧ v.val.map UScalar.val = p.reverse := by
  obtain ⟨tracks, tree⟩ := shortest_paths adj src s post out xs start fuel edges calls remaining
  refine ⟨?_, fun p row => recover src dst _ p out tree tracks.2.1 machine parents row⟩
  exact (tracks.1 _ _ (by rw [← scores, List.getElem?_eq_getElem bound])).1.symm

end ShortestProof
