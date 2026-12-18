import Proof.Shortest.Chain

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private shortestPaths popNearest from LeanGuard.Days.EcmpEventLog

/-- Supplied outer-loop obligations at route.rs:499–518. They include
    pop order and its tie behavior, a current score, monotone distances
    and the remaining heap's one-hop bound. No path map occurs here. -/
structure Removal (s next : Scratch) : Prop where
  nonempty : s.view.isEmpty = false
  head : s.view[0]! = (next.distance.val, next.origin.val)
  tail : next.view = popNearest s.view
  scores : next.scores = s.scores
  parents : next.parents = s.parents
  current : next.scores.val[next.origin.val]? =
    some (some (next.distance, 0#usize, next.distance))
  monotone : s.distance.val ≤ next.distance.val
  bound : Frontier next.heap (next.distance.val + 1)

theorem after_removal {s next : Scratch} {paths : Paths}
    (pop : Removal s next) (tracks : Tracks s paths) : Tracks next paths := by
  obtain ⟨known, parents, _⟩ := tracks
  refine ⟨?_, ?_, pop.bound⟩
  · intro i old hit
    rw [pop.scores] at hit
    obtain ⟨mem, bound⟩ := known i old hit
    exact ⟨mem, fun q h => (bound q h).trans (Nat.add_le_add_right pop.monotone 1)⟩
  · unfold Parents
    rw [pop.scores, pop.parents]
    exact parents

/-- This relation supplies the parts of the traversal outside the
    extracted callback. The search must exhaust its heap within fuel. -/
inductive Traversal (adj : Graph) : Nat → Scratch → Scratch → Prop
  | done (s : Scratch) (fuel : Nat) (empty : s.heap = []) : Traversal adj fuel s s
  | expand {s next post out : Scratch} {xs : List U32} {fuel : Nat}
    (pop : Removal s next)
    (edges : adj.getD next.origin.val [] = xs.map UScalar.val)
    (calls : Scan next xs post)
    (tail : Traversal adj fuel post out) : Traversal adj (fuel + 1) s out

theorem traversal {adj : Graph} {fuel : Nat} {s out : Scratch} {paths : Paths}
    (recorded : Traversal adj fuel s out) (tracks : Tracks s paths) {src : U32}
    (root : Rooted src paths) :
    Tracks out (search adj fuel paths s.view) ∧ Rooted src (search adj fuel paths s.view) := by
  induction recorded generalizing paths with
  | done s fuel empty =>
    cases fuel with
    | zero => exact ⟨tracks, root⟩
    | succ fuel => simpa [search, Scratch.view, empty] using And.intro tracks root
  | @expand s next post out xs fuel pop edges calls _ ih =>
    have aligned := after_removal pop tracks
    obtain ⟨origin, len⟩ := origin_path next paths aligned pop.current
    obtain ⟨_, _, after, view⟩ := follows_scan _ aligned origin len calls
    have final := ih after (rooted_expand xs root aligned pop.current)
    rw [view] at final
    simp only [search, pop.nonempty, Bool.false_eq_true, ↓reduceIte, pop.head, ← pop.tail, edges]
    exact final

/-- Comparison against the private LeanGuard function for any complete
    traversal with the stated outer operations. Every neighbor expansion
    is a sequence of actual generated calls. No prior path values or
    acceptance of the checker are required. -/
theorem shortest_paths (adj : Graph) (src : U32) (s post out : Scratch) (xs : List U32)
    (start : Start s src) (fuel : 0 < adj.size)
    (edges : adj.getD src.val [] = xs.map UScalar.val) (calls : Scan s xs post)
    (remaining : Traversal adj (adj.size - 1) post out) :
    Tracks out (shortestPaths adj src.val) ∧ Rooted src (shortestPaths adj src.val) := by
  obtain ⟨tracks, score⟩ := start_tracks s src start
  obtain ⟨head, len⟩ := origin_path s (initial src) tracks score
  obtain ⟨_, _, after, view⟩ := follows_scan _ tracks head len calls
  have result := traversal remaining after (rooted_expand xs (rooted_initial src) tracks score)
  have empty : s.view = popNearest #[(0, src.val)] := by rw [Scratch.view, start.2.2.1]; rfl
  have dist : s.distance.val = 0 := by rw [start.1]; rfl
  have node : s.origin.val = src.val := by rw [start.2.1, (index_word src).2]
  rw [view, empty, dist, node, ← edges] at result
  rw [reference]
  generalize count : adj.size = k
  cases k with
  | zero => omega
  | succ k =>
    rw [count, Nat.succ_sub_one] at result
    exact result

end ShortestProof
