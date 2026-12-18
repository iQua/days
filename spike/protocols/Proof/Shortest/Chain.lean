import Proof.Shortest.Trace

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private shortestPaths popNearest from LeanGuard.Days.EcmpEventLog

/-- Every reverse path is a chain of previously assigned paths.
    Each key has a petgraph index even though the checker uses Nat. -/
def Rooted (src : U32) (paths : Paths) : Prop :=
  paths[src.val]? = some [src.val] ∧
  ∀ i p, paths[i]? = some p →
    i ≤ U32.max ∧ (i = src.val ∨ ∃ k tail, p = i :: k :: tail ∧ paths[k]? = some (k :: tail))

theorem rooted_initial (src : U32) : Rooted src (initial src) := by
  refine ⟨by simp [initial], ?_⟩
  intro i p mem
  simp only [initial, _root_.Std.HashMap.getElem?_insert, beq_iff_eq,
    _root_.Std.HashMap.getElem?_empty] at mem
  split at mem
  · next h =>
      subst i
      exact ⟨by scalar_tac, Or.inl rfl⟩
  · contradiction

private theorem keep {paths : Paths} {i j : Nat} {p q : List Nat}
    (fresh : paths.contains i = false) (old : paths[j]? = some p) :
    (paths.insert i q)[j]? = some p := by
  have ne : i ≠ j := by
    rintro rfl
    rw [_root_.Std.HashMap.contains_eq_isSome_getElem?, old] at fresh
    contradiction
  simp [_root_.Std.HashMap.getElem?_insert, ne, old]

theorem rooted_visit {src : U32} {paths : Paths} {k : Nat} {ks : List Nat}
    (d : Nat) (h : Heap) (n : U32) (root : Rooted src paths)
    (present : paths[k]? = some (k :: ks)) :
    let updated := (visit d (k :: ks) paths h n.val).1
    Rooted src updated ∧ updated[k]? = some (k :: ks) := by
  unfold visit
  cases fresh : paths.contains n.val with
  | true => exact ⟨root, present⟩
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨⟨keep fresh root.1, ?_⟩, keep fresh present⟩
    intro i p mem
    simp only [_root_.Std.HashMap.getElem?_insert, beq_iff_eq] at mem
    split at mem
    · next eq =>
        subst i
        cases mem
        exact ⟨by scalar_tac, Or.inr ⟨k, ks, rfl, keep fresh present⟩⟩
    · obtain ⟨bound, same | ⟨j, js, row, tail⟩⟩ := root.2 i p mem
      · exact ⟨bound, Or.inl same⟩
      · exact ⟨bound, Or.inr ⟨j, js, row, keep fresh tail⟩⟩

theorem rooted_expand {src : U32} {paths : Paths} {s : Scratch} (xs : List U32)
    (root : Rooted src paths) (tracks : Tracks s paths)
    (score : s.scores.val[s.origin.val]? = some (some (s.distance, 0#usize, s.distance))) :
    Rooted src (expand s.distance.val paths[s.origin.val]! paths s.view (xs.map UScalar.val)).1 := by
  have known : paths.contains s.origin.val = true := (tracks.1 _ _ score).1
  rw [_root_.Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at known
  obtain ⟨p, row⟩ := known
  obtain ⟨rest, _, rfl, _⟩ := tracks.2.1 _ _ row
  rw [_root_.Std.HashMap.getElem!_eq_get!_getElem?, row]
  suffices ∀ (h : Heap) (m : Paths), Rooted src m →
      m[s.origin.val]? = some (s.origin.val :: rest) →
      Rooted src (expand s.distance.val (s.origin.val :: rest) m h (xs.map UScalar.val)).1 from
    this _ _ root row
  induction xs with
  | nil => exact fun _ _ hr _ => hr
  | cons n ns ih =>
    intro h m hr hp
    obtain ⟨hr', hp'⟩ := rooted_visit s.distance.val h n hr hp
    exact ih _ _ hr' hp'

end ShortestProof
