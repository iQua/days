import Proof.Shortest.Traversal

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest RustShortest.topos.route
open RustShortest.topos.route.FatTreeSearch.search.closure.Insts.CoreOpsFunctionFnMutTupleNodeIndexU32Tuple
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private shortestPaths popNearest from LeanGuard.Days.EcmpEventLog

variable {s : Scratch} {paths : Paths} {src : U32}

theorem path_entries (tree : Rooted src paths) (parents : Parents s paths)
    (i : Nat) (p : List Nat) (row : paths[i]? = some p) :
    p.Nodup ∧ ∀ j ∈ p, j < s.scores.val.length ∧
      ∃ q, paths[j]? = some q ∧ q.length ≤ p.length := by
  induction p generalizing i with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨rest, d, same, value, _⟩ := parents i _ row
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    have inside := (List.getElem?_eq_some_iff.mp value).choose
    obtain ⟨_, source | ⟨k, tail, link, next⟩⟩ := tree.2 _ _ row
    · subst n
      rw [tree.1, Option.some.injEq] at row
      cases row
      exact ⟨by simp, fun j mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨inside, _, tree.1, Nat.le_refl _⟩⟩
    · have tailEq := (List.cons.inj link).2
      rw [← tailEq] at next
      obtain ⟨unique, bounded⟩ := ih _ next
      refine ⟨List.nodup_cons.mpr ⟨?_, unique⟩, ?_⟩
      · intro mem
        obtain ⟨_, q, hit, len⟩ := bounded _ mem
        rw [row] at hit
        cases hit
        simp at len
      · intro j mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨inside, _, row, Nat.le_refl _⟩
        · obtain ⟨hj, q, hit, len⟩ := bounded _ mem
          exact ⟨hj, q, hit, by simpa using Nat.le.step len⟩

theorem path_size (tree : Rooted src paths) (parents : Parents s paths)
    (i : Nat) (p : List Nat) (row : paths[i]? = some p) :
    p.length ≤ Usize.max := by
  obtain ⟨unique, bounded⟩ := path_entries tree parents i p row
  have sub : p ⊆ List.range s.scores.val.length :=
    fun j mem => List.mem_range.mpr (bounded j mem).1
  have len := unique.length_le_of_subset sub
  rw [List.length_range] at len
  exact len.trans s.scores.property

private theorem narrows (i : Usize) (small : i.val ≤ U32.max) :
    (UScalar.cast .U32 i).val = i.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  rw [U32.max_eq] at small
  omega

private theorem not_sentinel (parents : Parents s paths) (i : Usize) (p : List Nat)
    (found : paths[i.val]? = some p) : i ≠ core.num.Usize.MAX := by
  obtain ⟨_, _, _, score, _⟩ := parents _ _ found
  have bound := (List.getElem?_eq_some_iff.mp score).choose
  have size := s.scores.property
  have lt : i.val < Usize.max := bound.trans_le size
  intro h
  rw [h] at lt
  exact Nat.lt_irrefl Usize.max lt

theorem climb (tree : Rooted src paths) (parents : Parents s paths)
    (machine : FatTreeSearch) (same : machine.came_from = s.parents)
    (i : Usize) (tail : List Nat) (buf : alloc.vec.Vec U32)
    (row : paths[i.val]? = some (i.val :: tail))
    (room : buf.val.length + tail.length ≤ Usize.max) :
    ∃ out, machine.path_from_came_from_loop (index src) buf i = ok out ∧
      out.val.map UScalar.val = buf.val.map UScalar.val ++ tail := by
  induction tail generalizing i buf with
  | nil =>
    have root : i = index src := by
      rw [UScalar.eq_equiv, (index_word src).2]
      rcases (tree.2 _ _ row).2 with h | ⟨k, more, h, _⟩
      · exact h
      · simp at h
    subst i
    exact ⟨buf, by rw [FatTreeSearch.path_from_came_from_loop.eq_1]; simp, by simp⟩
  | cons k tail ih =>
    obtain ⟨different, next⟩ : i.val ≠ src.val ∧ paths[k]? = some (k :: tail) := by
      rcases (tree.2 _ _ row).2 with h | ⟨v, more, h, hit⟩
      · rw [h, tree.1] at row
        simp at row
      · cases h
        refine ⟨?_, hit⟩
        intro h
        rw [h, tree.1] at row
        simp at row
    have ne : i ≠ index src := by rwa [Ne, UScalar.eq_equiv, (index_word src).2]
    obtain ⟨rest, _, eq, _, _, read⟩ := parents _ _ row
    have eq' := (List.cons.inj eq).2
    obtain ⟨prev, stored, val⟩ := read k tail eq'.symm
    subst k
    have usable := not_sentinel parents prev _ next
    have lookup : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize)
        machine.came_from i = ok prev := by
      rw [same, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
        alloc.vec.Vec.getElem?_Nat_eq, stored]
    have small := narrows prev (tree.2 _ _ next).1
    have cast : RustShortest.petgraph.graph_impl.NodeIndex.new
        RustShortest.U32.Insts.PetgraphGraph_implIndexType prev = ok (UScalar.cast .U32 prev) := by
      simp [RustShortest.petgraph.graph_impl.NodeIndex.new,
        RustShortest.U32.Insts.PetgraphGraph_implIndexType.new]
    rw [List.length_cons] at room
    obtain ⟨mid, add, pushed⟩ := Protocols.success
      (alloc.vec.Vec.push_spec buf (UScalar.cast .U32 prev) (by omega))
    obtain ⟨out, run, content⟩ := ih prev mid next (by rw [pushed, List.length_append]; simp; omega)
    refine ⟨out, ?_, ?_⟩
    · rw [FatTreeSearch.path_from_came_from_loop.eq_1, ite_eq_left (bne_iff_ne.mpr ne),
        lookup, bind_ok, ite_eq_right usable, cast, bind_ok, add, bind_ok, run]
    · simp [content, pushed, small]

end ShortestProof
