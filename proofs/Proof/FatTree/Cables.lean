import Proof.FatTree.Spec
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-! The cables of the k-ary fat tree as each switch's block of `k/2` consecutive uplinks, and the
counting argument: a cable list as long as the tree's that holds every cable of the tree is the
tree's cable set. -/

namespace FatTreeProof

open FatTreeSpec

/-- The first of switch `s`'s uplinks: its pod's first aggregation switch, or its core row. -/
def first (leaves width s : Nat) : Nat :=
  if s < leaves then leaves + s / width * width else 2 * leaves + (s - leaves) % width * width

/-- Each edge and aggregation switch with each of its uplinks, in switch order. -/
def blocks (leaves width : Nat) : List (Nat × Nat) :=
  (List.range (2 * leaves)).flatMap fun s => (List.range width).map fun i => (s, first leaves width s + i)

theorem range_mul_flatMap {α : Type} (a b : Nat) (f : Nat → List α) :
    (List.range (a * b)).flatMap f = (List.range a).flatMap fun p => (List.range b).flatMap fun i =>
      f (p * b + i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append]
    simp [List.flatMap_map, Nat.add_comm]

theorem cables_eq (t : Tree) (hw : 0 < t.width) :
    t.cables = blocks t.leaves t.width := by
  have hE : t.leaves = t.k * t.width := rfl
  unfold blocks Tree.cables
  rw [show 2 * t.leaves = t.leaves + t.leaves by omega, List.range_add, List.flatMap_append,
    List.flatMap_map]
  congr 1
  · rw [show List.range t.leaves = List.range (t.k * t.width) from rfl, range_mul_flatMap]
    apply List.flatMap_congr; intro p hp
    apply List.flatMap_congr; intro i hi
    simp only [List.mem_range] at hp hi
    have lt : p * t.width + i < t.leaves := by rw [hE]; nlinarith
    have pod : (p * t.width + i) / t.width = p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hi, Nat.zero_add]
    apply List.map_congr_left; intro g _
    simp only [first, lt, ↓reduceIte, pod, Tree.edge, Tree.agg]
  · rw [show List.range t.leaves = List.range (t.k * t.width) from rfl, range_mul_flatMap]
    apply List.flatMap_congr; intro p hp
    apply List.flatMap_congr; intro g hg
    simp only [List.mem_range] at hp hg
    have ge : ¬ t.leaves + (p * t.width + g) < t.leaves := by omega
    have row : (t.leaves + (p * t.width + g) - t.leaves) % t.width = g := by
      rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
    apply List.map_congr_left; intro c _
    simp only [first, ge, ↓reduceIte]
    rw [row]
    simp only [Tree.agg, Tree.core, Prod.mk.injEq, and_true]
    omega

theorem blocks_lt (leaves width : Nat) (c : Nat × Nat) (h : c ∈ blocks leaves width) :
    c.1 < c.2 := by
  simp only [blocks, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨s, hs, i, hi, rfl⟩ := h
  simp only [first]
  split <;> omega

theorem blocks_nodup (leaves width : Nat) : (blocks leaves width).Nodup := by
  unfold blocks
  rw [List.nodup_flatMap]
  constructor
  · intro s _
    apply List.Nodup.map _ (List.nodup_range)
    intro i j h
    simpa using h
  · apply List.Pairwise.imp _ (List.nodup_range)
    intro a b ne
    rw [Function.onFun, List.disjoint_left]
    intro x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact ne (congrArg Prod.fst h).symm

theorem undirected_of_lt (c : Nat × Nat) (h : c.1 < c.2) : undirected c = c := by
  obtain ⟨a, b⟩ := c
  simp only at h
  simp only [undirected, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]

/-- The counting argument. -/
theorem perm_of_cover (cables edges : List (Nat × Nat)) (nodup : cables.Nodup)
    (len : edges.length = cables.length) (cover : ∀ c ∈ cables, c ∈ edges.map undirected) :
    (edges.map undirected).Perm cables := by
  have sub : cables.Subperm (edges.map undirected) := nodup.subperm cover
  exact (sub.perm_of_length_le (by simp [len])).symm

theorem blocks_length (L W : Nat) : (blocks L W).length = 2 * L * W := by
  simp [blocks, List.length_flatMap]

theorem blocks_mem (L W : Nat) (c : Nat × Nat) :
    c ∈ blocks L W ↔ ∃ s < 2 * L, ∃ i < W, c = (s, first L W s + i) := by
  simp only [blocks, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨s, hs, i, hi, rfl⟩; exact ⟨s, hs, i, hi, rfl⟩
  · rintro ⟨s, hs, i, hi, rfl⟩; exact ⟨s, hs, i, hi, rfl⟩

end FatTreeProof
