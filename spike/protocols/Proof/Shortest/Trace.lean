import Proof.Shortest.Initial

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private shortestPaths popNearest from LeanGuard.Days.EcmpEventLog

private theorem same_output {s t u : Scratch} {n : U32}
    (one : call_mut (frame s) n = ok (writes s t))
    (two : call_mut (frame s) n = ok (writes s u)) : t = u := by
  rw [one, Result.ok.injEq] at two
  have pair := congrArg Prod.fst two
  change frame t = frame u at pair
  cases t
  cases u
  simp [frame, Frame, FatTreeSearch.search.closure] at pair
  cases pair with
  | intro h rest => obtain ⟨rfl,rfl,rfl,rfl⟩ := rest; cases h; rfl

theorem fits_step {s t : Scratch} {n : U32}
    (run : call_mut (frame s) n = ok (writes s t)) :
    s.distance.val < Usize.max ∧ n.val < s.scores.val.length := by
  rw [neighbor_exact] at run
  have room : s.distance.val < Usize.max := by
    by_contra bad
    have actual : s.distance.val ≤ Usize.max := by scalar_tac
    have eq : s.distance.val = Usize.max := by omega
    have over : s.distance + 1#usize = fail .integerOverflow := by
      change UScalar.tryMk .Usize (s.distance.val + (1#usize).val) = _
      simp [UScalar.tryMk, UScalar.tryMkOpt, eq, Usize.max, Usize.numBits]
    rw [over, bind_fail] at run
    simp at run
  obtain ⟨d, add, _⟩ := Protocols.success (Usize.add_spec (x := s.distance) (y := 1#usize)
    (by rw [show (1#usize).val = 1 from rfl]; omega))
  refine ⟨room, ?_⟩
  by_contra bad
  rw [add, bind_ok, List.getElem?_eq_none (by omega)] at run
  simp at run

theorem follows_step {s t : Scratch} {paths : Paths} {n : U32}
    (path : List Nat) (tracks : Tracks s paths) (origin : path.head? = some s.origin.val)
    (len : path.length = s.distance.val + 1)
    (run : call_mut (frame s) n = ok (writes s t)) :
    let next := visit s.distance.val path paths s.view n.val
    t.distance = s.distance ∧ t.origin = s.origin ∧ Tracks t next.1 ∧ t.view = next.2 := by
  obtain ⟨seen, parents, front⟩ := tracks
  obtain ⟨fits, bound⟩ := fits_step run
  cases hit : s.scores.val[n.val] with
  | some q =>
    obtain ⟨mem, stay⟩ := known s paths n q seen (by rw [List.getElem?_eq_getElem bound, hit]) fits
    have same := same_output run stay
    subst t
    simp only [visit, mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, ⟨seen, parents, front⟩, trivial⟩
  | none =>
    have row : s.scores.val[n.val]? = some none := by rw [List.getElem?_eq_getElem bound, hit]
    have absent : paths.contains n.val = false := (seen _ _ row).1
    obtain ⟨d, add, eq⟩ := Protocols.success (Usize.add_spec (x := s.distance) (y := 1#usize)
      (by rw [show (1#usize).val = 1 from rfl]; omega))
    rw [show (1#usize).val = 1 from rfl] at eq
    have check := run
    rw [neighbor_exact, add, bind_ok, row] at check
    change improve s n d = _ at check
    unfold improve at check
    split at check
    next valid =>
      have space : s.heap.length < Usize.max := by
        by_contra bad
        rw [RustShortest.alloc.collections.binary_heap.BinaryHeap.push, ite_eq_right bad,
          bind_fail] at check
        simp at check
      have same := same_output run (discover _ _ _ row valid front space eq)
      subst t
      simp only [visit, absent, Bool.not_false, ↓reduceIte]
      refine ⟨rfl, rfl, ⟨seen_insert _ _ _ _ _ seen eq,
        parents_insert _ _ _ _ _ parents bound valid (eq.trans len.symm) origin, ?_⟩, ?_⟩
      · change Frontier _ (s.distance.val + 1)
        rw [← eq] at front ⊢
        exact front_append _ _ _ front
      · rw [view_append, eq]
    · simp at check

theorem follows_scan {s t : Scratch} {paths : Paths} {xs : List U32}
    (path : List Nat) (tracks : Tracks s paths) (origin : path.head? = some s.origin.val)
    (len : path.length = s.distance.val + 1) (run : Scan s xs t) :
    let result := expand s.distance.val path paths s.view (xs.map UScalar.val)
    t.distance = s.distance ∧ t.origin = s.origin ∧ Tracks t result.1 ∧ t.view = result.2 := by
  induction run generalizing paths with
  | nil => exact ⟨rfl, rfl, tracks, rfl⟩
  | @cons s mid t n ns one _ ih =>
    obtain ⟨dist, node, good, view⟩ := follows_step path tracks origin len one
    obtain ⟨dist', node', good', view'⟩ :=
      ih good (by rwa [node]) (by rwa [dist])
    rw [dist, view] at good' view'
    exact ⟨dist'.trans dist, node'.trans node, good', view'⟩

end ShortestProof
