import Proof.Shortest.Reference

namespace ShortestProof

open Aeneas.Std RustShortest.topos.route
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private shortestPaths popNearest from LeanGuard.Days.EcmpEventLog

theorem origin_path (s : Scratch) (paths : Paths) (tracks : Tracks s paths)
    (score : s.scores.val[s.origin.val]? = some (some (s.distance, 0#usize, s.distance))) :
    paths[s.origin.val]!.head? = some s.origin.val ∧
      paths[s.origin.val]!.length = s.distance.val + 1 := by
  have known : paths.contains s.origin.val = true := (tracks.1 _ _ score).1
  rw [_root_.Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at known
  obtain ⟨p, row⟩ := known
  obtain ⟨rest, d, rfl, value, len, _⟩ := tracks.2.1 _ _ row
  rw [score] at value
  cases value
  rw [_root_.Std.HashMap.getElem!_eq_get!_getElem?, row]
  exact ⟨rfl, by simp [len]⟩

/-- The reference head and the heap remaining after pop are supplied.
    From that point the actual neighbor callbacks realize one complete
    iteration, for every order and multiplicity of adjacent nodes. -/
theorem search_step (adj : Graph) (paths : Paths) (h : Heap) (s : Scratch) (xs : List U32)
    (live : h.isEmpty = false) (first : h[0]! = (s.distance.val, s.origin.val))
    (popped : s.view = popNearest h)
    (score : s.scores.val[s.origin.val]? = some (some (s.distance, 0#usize, s.distance)))
    (neighbors : adj.getD s.origin.val [] = xs.map UScalar.val)
    (tracks : Tracks s paths) (valid : Addressed s paths xs)
    (fits : xs ≠ [] → s.distance.val < Usize.max)
    (room : (expand s.distance.val paths[s.origin.val]! paths s.view
      (xs.map UScalar.val)).2.size ≤ Usize.max) :
    ∃ out paths', Scan s xs out ∧ Tracks out paths' ∧
      (∀ i, step adj i (paths, h) = pure (.yield (paths', out.view))) ∧
      ∀ fuel, search adj (fuel + 1) paths h = search adj fuel paths' out.view := by
  obtain ⟨origin, len⟩ := origin_path s paths tracks score
  obtain ⟨out, calls, _, _, good, heap⟩ :=
    expansion paths[s.origin.val]! xs s paths tracks origin len valid fits room
  refine ⟨out, _, calls, good, ?_, ?_⟩
  · intro i
    rw [nonempty _ _ _ _ _ _ first live, ← popped, neighbors, heap]
  · intro fuel
    simp only [search, live, Bool.false_eq_true, ↓reduceIte, first, ← popped, neighbors, heap]

/-- The first expansion starts after initialization and the first pop
    at route.rs:484–507. Parent storage is read only after discovery. -/
def Start (s : Scratch) (src : U32) : Prop :=
  s.distance = 0#usize ∧ s.origin = index src ∧ s.heap = [] ∧
    src.val < s.scores.val.length ∧
    s.scores.val = (List.replicate s.scores.val.length none).set src.val
      (some (0#usize, 0#usize, 0#usize))

def initial (src : U32) : Paths := (∅ : Paths).insert src.val [src.val]

theorem start_tracks (s : Scratch) (src : U32) (start : Start s src) :
    Tracks s (initial src) ∧
      s.scores.val[s.origin.val]? = some (some (s.distance, 0#usize, s.distance)) := by
  obtain ⟨dist, origin, empty, bound, scores⟩ := start
  have atSource : s.scores.val[src.val]? = some (some (0#usize, 0#usize, 0#usize)) := by
    rw [scores, List.getElem?_set_self (by simpa)]
  refine ⟨⟨?_, ?_, by simp [Frontier, empty]⟩, by rw [dist, origin, (index_word src).2, atSource]⟩
  · intro i old row
    by_cases same : src.val = i
    · subst i
      rw [atSource] at row
      cases row
      simp [initial, dist]
    · rw [scores, List.getElem?_set_ne same, List.getElem?_replicate] at row
      split at row
      · cases row
        simp [initial, beq_eq_false_iff_ne.mpr same]
      · contradiction
  · intro i p row
    simp only [initial, _root_.Std.HashMap.getElem?_insert, beq_iff_eq,
      _root_.Std.HashMap.getElem?_empty] at row
    split at row
    · next same =>
        subst i
        cases row
        exact ⟨[], 0#usize, rfl, atSource, rfl, by simp⟩
    · contradiction

theorem expand_bound (d : Nat) (path : List Nat) (xs : List Nat) (paths : Paths) (h : Heap) :
    (expand d path paths h xs).2.size ≤ h.size + xs.length := by
  induction xs generalizing paths h with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    change (expand d path (visit d path paths h n).1 (visit d path paths h n).2 ns).2.size ≤ _
    apply Nat.le_trans (ih _ _)
    unfold visit
    split <;> simp
    omega

/-- Replacing the first full expansion by calls of the extracted
    closure preserves the private checker's result. No later Rust
    heap pop or topology classification is assumed to be verified. -/
theorem first_expansion (adj : Graph) (src : U32) (s : Scratch) (xs : List U32)
    (start : Start s src) (fuel : 0 < adj.size)
    (neighbors : adj.getD src.val [] = xs.map UScalar.val)
    (valid : Addressed s (initial src) xs) (fits : xs.length ≤ Usize.max) :
    ∃ out paths, Scan s xs out ∧ Tracks out paths ∧
      shortestPaths adj src.val = search adj (adj.size - 1) paths out.view := by
  obtain ⟨tracks, score⟩ := start_tracks s src start
  have empty : s.view = #[] := by simp [Scratch.view, start.2.2.1]
  have dist : s.distance.val = 0 := by rw [start.1]; rfl
  have origin : s.origin.val = src.val := by rw [start.2.1, (index_word src).2]
  have first : (#[(0, src.val)] : Heap)[0]! = (s.distance.val, s.origin.val) := by
    rw [dist, origin]
    rfl
  obtain ⟨out, paths, calls, good, _, same⟩ :=
    search_step adj _ _ _ xs rfl first (by rw [empty]; rfl) score (by rw [origin, neighbors])
      tracks valid (by intro _; rw [dist]; scalar_tac)
      ((expand_bound _ _ _ _ _).trans (by simpa [empty] using fits))
  refine ⟨out, paths, calls, good, ?_⟩
  rw [reference]
  have finish := same (adj.size - 1)
  rw [Nat.sub_add_cancel fuel] at finish
  exact finish

end ShortestProof
