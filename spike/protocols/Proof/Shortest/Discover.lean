import Proof.Shortest.Neighbor
import LeanGuard.Days.EcmpEventLog

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple

abbrev Paths := _root_.Std.HashMap Nat (List Nat)
abbrev Heap := _root_.Array (Nat × Nat)

def Scratch.view (s : Scratch) : Heap := (s.heap.map entry).toArray

/-- Known nodes may be one hop ahead of the source being expanded. -/
def Seen (s : Scratch) (paths : Paths) : Prop :=
  ∀ i old, s.scores.val[i]? = some old →
    paths.contains i = old.isSome ∧ ∀ q, old = some q → q.2.2.val ≤ s.distance.val + 1

/-- Known reversed paths agree with the distance and predecessor arrays. -/
def Parents (s : Scratch) (paths : Paths) : Prop :=
  ∀ i p, paths[i]? = some p →
    ∃ (rest : List Nat) (d : Usize), p = i :: rest ∧ s.scores.val[i]? = some (some (d, 0#usize, d)) ∧
      d.val = rest.length ∧
      ∀ k ks, rest = k :: ks → ∃ parent : Usize, s.parents.val[i]? = some parent ∧ parent.val = k

/-- The loop body at EcmpEventLog.lean:860–863. -/
def visit (d : Nat) (path : List Nat) (paths : Paths) (h : Heap) (v : Nat) : Paths × Heap :=
  if !paths.contains v then (paths.insert v (v :: path), h.push (d + 1, v)) else (paths, h)

theorem known (s : Scratch) (paths : Paths) (n : U32) (q : Score)
    (seen : Seen s paths) (hit : s.scores.val[n.val]? = some (some q))
    (fits : s.distance.val < Usize.max) :
    paths.contains n.val = true ∧ call_mut (frame s) n = ok (writes s s) := by
  obtain ⟨mem, bound⟩ := seen n.val _ hit
  obtain ⟨d, add, eq⟩ := Protocols.success (Usize.add_spec (x := s.distance) (y := 1#usize)
    (by rw [show (1#usize).val = 1 from rfl]; omega))
  rw [show (1#usize).val = 1 from rfl] at eq
  have le : q.2.2.val ≤ d.val := by rw [eq]; exact bound _ rfl
  exact ⟨mem, by simp only [neighbor_exact, add, bind_ok, hit, le, ↓reduceIte]⟩

def addVertex (s : Scratch) (n : U32) (d : Usize) :=
  changeAt s n d (s.heap ++ [candidate d n])

theorem discover (s : Scratch) (n : U32) (d : Usize)
    (hit : s.scores.val[n.val]? = some none) (valid : n.val < s.parents.val.length)
    (front : Frontier s.heap (s.distance.val + 1))
    (room : s.heap.length < Usize.max) (eq : d.val = s.distance.val + 1) :
    call_mut (frame s) n = ok (writes s (addVertex s n d)) := by
  have bound : d.val ≤ Usize.max := by scalar_tac
  obtain ⟨d', add, value⟩ := Protocols.success (Usize.add_spec (x := s.distance) (y := 1#usize)
    (by rw [show (1#usize).val = 1 from rfl]; omega))
  have same : d' = d := by rw [UScalar.eq_equiv, value, eq]; rfl
  subst d'
  rw [neighbor_exact, add, bind_ok, hit]
  have prior : Frontier s.heap d.val := by rw [eq]; exact front
  rw [improve, ite_eq_left valid, append_candidate s.heap d n prior room, bind_ok]
  rfl

theorem seen_insert (s : Scratch) (n : U32) (d : Usize) (paths : Paths) (path : List Nat)
    (seen : Seen s paths) (eq : d.val = s.distance.val + 1) :
    Seen (addVertex s n d) (paths.insert n.val (n.val :: path)) := by
  intro i old row
  simp only [addVertex, changeAt, alloc.vec.Vec.set_val_eq, (index_word n).2] at row ⊢
  by_cases same : n.val = i
  · subst i
    by_cases bound : n.val < s.scores.val.length
    · rw [List.getElem?_set_self bound] at row
      cases row
      simp [eq]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt bound)] at row
      contradiction
  · rw [List.getElem?_set_ne same] at row
    simpa [beq_eq_false_iff_ne.mpr same] using seen i old row

theorem parents_insert (s : Scratch) (n : U32) (d : Usize) (paths : Paths) (path : List Nat)
    (parents : Parents s paths) (score : n.val < s.scores.val.length)
    (valid : n.val < s.parents.val.length) (len : d.val = path.length)
    (origin : path.head? = some s.origin.val) :
    Parents (addVertex s n d) (paths.insert n.val (n.val :: path)) := by
  intro i p present
  simp only [_root_.Std.HashMap.getElem?_insert, beq_iff_eq] at present
  simp only [addVertex, changeAt, alloc.vec.Vec.set_val_eq, (index_word n).2]
  by_cases same : n.val = i
  · subst i
    rw [ite_eq_left rfl] at present
    cases present
    refine ⟨path, d, rfl, List.getElem?_set_self score, len, ?_⟩
    rintro k ks rfl
    exact ⟨s.origin, List.getElem?_set_self valid, (Option.some.inj origin).symm⟩
  · rw [ite_eq_right same] at present
    simp only [List.getElem?_set_ne same]
    exact parents i p present

end ShortestProof
