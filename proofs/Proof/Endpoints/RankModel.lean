import Proof.Endpoints.RankTable
import Proof.Endpoints.SortModel

/-! A mathematical witness that the three standard-library contracts hold together. -/
namespace RankProof.Model

open Aeneas Aeneas.Std Result alloc.vec
open RustEndpoints.scenario.compile RustEndpoints.scenario.compile.roce_keys
open KeyProof (roceWords roce_cmp roce_eq list_before)
open scoped Classical

attribute [local instance 2000] List.instLE

private theorem native (a b : RoceTrafficKey) :
    NativeLE a b ↔ roceWords a ≤ roceWords b := by
  simp only [NativeLE, roce_cmp, ok.injEq, list_before, Std.compare_eq_iff_eq,
    List.le_iff_lt_or_eq]

private theorem sorted (xs : Slice RoceTrafficKey) :
    ∃ ys : Slice RoceTrafficKey, ys.val.Perm xs.val ∧ ys.val.Pairwise NativeLE := by
  apply SortModel.slice
  · intro a b c
    simp only [native]
    exact List.le_trans
  · intro a b
    simp only [native]
    exact List.le_total _ _

private theorem distinct (xs : Vec RoceTrafficKey) :
    ∃ ys : Vec RoceTrafficKey, ys.val.Sublist xs.val ∧
      ys.val.IsChain NativeNe ∧ xs.val ⊆ ys.val := by
  have sub := List.dedup_sublist xs.val
  refine ⟨Vec.from _ (Nat.le_trans sub.length_le xs.len_ineq), ?_⟩
  rw [Vec.from_val]
  refine ⟨sub, ?_, List.subset_dedup _⟩
  apply (List.nodup_iff_pairwise_ne.mp (List.nodup_dedup xs.val)).isChain.imp
  intro a b ne
  simp [NativeNe, roce_eq, ne]

private theorem position (xs : Slice RoceTrafficKey) (k : RoceTrafficKey) (mem : k ∈ xs.val) :
    ∃ j : Usize, xs.val[j.val]? = some k := by
  obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨Usize.ofNatCore i (by scalar_tac), List.getElem?_eq_some_iff.mpr ⟨lt, eq⟩⟩

noncomputable def ops : TableOps Unit where
  sort _ xs := ok (sorted xs).choose
  dedup _ xs := ok (distinct xs).choose
  search _ xs k := ok (if mem : k ∈ xs.val then some (position xs k mem).choose else none)

theorem valid : Library ops () where
  sort xs := ⟨_, rfl, (sorted xs).choose_spec⟩
  dedup xs _ := ⟨_, rfl, (distinct xs).choose_spec⟩
  search xs k _ mem := by
    refine ⟨(position xs k mem).choose, k, ?_, (position xs k mem).choose_spec, ?_⟩
    · simp [ops, mem]
    · simp [roce_cmp]

end RankProof.Model
