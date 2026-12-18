import Proof.Shortest.Discover

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple

/-- Whole calls, in traversal order. Their outputs include all four writebacks. -/
inductive Scan : Scratch → List U32 → Scratch → Prop
  | nil (s : Scratch) : Scan s [] s
  | cons {s mid out : Scratch} {n : U32} {ns : List U32}
    (step : call_mut (frame s) n = ok (writes s mid))
    (tail : Scan mid ns out) : Scan s (n :: ns) out

def expand (d : Nat) (path : List Nat) (paths : Paths) (h : Heap) (xs : List Nat) : Paths × Heap :=
  xs.foldl (fun a v => visit d path a.1 a.2 v) (paths, h)

theorem grows (d : Nat) (path : List Nat) (xs : List Nat) (paths : Paths) (h : Heap) :
    h.size ≤ (expand d path paths h xs).2.size := by
  induction xs generalizing paths h with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    change _ ≤ (expand d path (visit d path paths h n).1 (visit d path paths h n).2 ns).2.size
    apply Nat.le_trans _ (ih _ _)
    unfold visit
    split <;> simp

theorem view_append (s : Scratch) (n : U32) (d : Usize) :
    (addVertex s n d).view = s.view.push (d.val, n.val) := by
  simp [Scratch.view, addVertex, changeAt, entry, candidate]

theorem front_append (s : Scratch) (n : U32) (d : Usize) (front : Frontier s.heap d.val) :
    Frontier (addVertex s n d).heap d.val := by
  intro x mem
  rcases List.mem_append.mp mem with old | new
  · exact front _ old
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨rfl, Nat.le_refl _⟩

def Addressed (s : Scratch) (paths : Paths) (xs : List U32) : Prop :=
  ∀ n ∈ xs, n.val < s.scores.val.length ∧
    (paths.contains n.val = false → n.val < s.parents.val.length)

def Tracks (s : Scratch) (paths : Paths) : Prop :=
  Seen s paths ∧ Parents s paths ∧ Frontier s.heap (s.distance.val + 1)

/-- An entire adjacency list, including repeats. Space is needed only
    for the entries actually appended by the reference. -/
theorem expansion (path : List Nat) (xs : List U32) (s : Scratch) (paths : Paths)
    (tracks : Tracks s paths) (origin : path.head? = some s.origin.val)
    (len : path.length = s.distance.val + 1) (valid : Addressed s paths xs)
    (fits : xs ≠ [] → s.distance.val < Usize.max)
    (room : (expand s.distance.val path paths s.view (xs.map UScalar.val)).2.size ≤ Usize.max) :
    let result := expand s.distance.val path paths s.view (xs.map UScalar.val)
    ∃ out, Scan s xs out ∧ out.distance = s.distance ∧ out.origin = s.origin ∧
      Tracks out result.1 ∧ out.view = result.2 := by
  induction xs generalizing s paths with
  | nil => exact ⟨s, .nil _, rfl, rfl, tracks, rfl⟩
  | cons n ns ih =>
    obtain ⟨seen, parents, front⟩ := tracks
    have fit := fits (by simp)
    obtain ⟨score, addr⟩ := valid n List.mem_cons_self
    have tail : Addressed s paths ns := fun v hv => valid v (List.mem_cons_of_mem n hv)
    simp only [List.map_cons, expand, List.foldl_cons, visit] at room ⊢
    cases row : s.scores.val[n.val] with
    | some q =>
      obtain ⟨exists_, step⟩ := known s paths n q seen (by rw [List.getElem?_eq_getElem score, row]) fit
      simp only [exists_, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at room ⊢
      obtain ⟨out, steps, dist, source, good, heap⟩ :=
        ih s paths ⟨seen, parents, front⟩ origin len tail (fun _ => fit) room
      exact ⟨out, .cons step steps, dist, source, good, heap⟩
    | none =>
      have hit : s.scores.val[n.val]? = some none := by rw [List.getElem?_eq_getElem score, row]
      have absent : paths.contains n.val = false := (seen _ _ hit).1
      simp only [absent, Bool.not_false, ↓reduceIte] at room ⊢
      let paths' := paths.insert n.val (n.val :: path)
      let h' := s.view.push (s.distance.val + 1, n.val)
      have enough : h'.size ≤ Usize.max :=
        (grows s.distance.val path (ns.map UScalar.val) paths' h').trans room
      have space : s.heap.length < Usize.max := by
        simp only [h', Scratch.view, Array.size_push, List.size_toArray, List.length_map] at enough
        omega
      obtain ⟨d, _, eq⟩ := Protocols.success (Usize.add_spec (x := s.distance) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega))
      rw [show (1#usize).val = 1 from rfl] at eq
      let mid := addVertex s n d
      have step := discover s n d hit (addr absent) front space eq
      have good : Tracks mid paths' := by
        refine ⟨seen_insert _ _ _ _ _ seen eq,
          parents_insert _ _ _ _ _ parents score (addr absent) (eq.trans len.symm) origin, ?_⟩
        change Frontier mid.heap (s.distance.val + 1)
        rw [← eq] at front ⊢
        exact front_append _ _ _ front
      have rest : Addressed mid paths' ns := by
        intro v hv
        obtain ⟨bound, avail⟩ := tail v hv
        simp only [mid, addVertex, changeAt, alloc.vec.Vec.set_val_eq, List.length_set]
        refine ⟨bound, fun after => avail ?_⟩
        simp [paths'] at after
        simpa using after.2
      have budget : (expand mid.distance.val path paths' mid.view (ns.map UScalar.val)).2.size ≤
          Usize.max := by
        rw [show mid.view = h' by rw [show mid = addVertex s n d from rfl, view_append, eq]]
        exact room
      obtain ⟨out, steps, dist, source, tracked, heap⟩ :=
        ih mid paths' good origin len rest (fun _ => fit) budget
      rw [show mid.view = h' by rw [show mid = addVertex s n d from rfl, view_append, eq]] at tracked heap
      exact ⟨out, .cons step steps, dist, source, tracked, heap⟩

end ShortestProof
