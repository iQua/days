import Proof.Adaptive.Invariant

/-! # Independent local choices still follow a canonical path -/

namespace AdaptiveProof

open AdaptiveSpec SpraySpec

/-- A completed switch path, listing the switches after the current one.
The choices at different switches need not share a hash, load or memory. -/
def Walk (f : Fabric) (d : Nat) : Nat → List Nat → Prop
  | s, [] => s = d
  | s, n :: rest => n ∈ nextHops f s d ∧ Walk f d n rest

private theorem terminal (f : Fabric) (d : Nat) : nextHops f d d = [] := by
  cases f <;> simp [nextHops]

private theorem done {f : Fabric} {d : Nat} {xs : List Nat} (h : Walk f d d xs) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons n rest => simp [Walk, terminal] at h

private theorem advance {f : Fabric} {s d : Nat} {xs : List Nat} (ne : s ≠ d)
    (h : Walk f d s xs) :
    ∃ n rest, xs = n :: rest ∧ n ∈ nextHops f s d ∧ Walk f d n rest := by
  cases xs with
  | nil => exact (ne h).elim
  | cons n rest => exact ⟨n, rest, rfl, h⟩

private theorem forced {f : Fabric} {s d n : Nat} {xs : List Nat}
    (one : nextHops f s d = [n]) (h : Walk f d s xs) :
    ∃ rest, xs = n :: rest ∧ Walk f d n rest := by
  have ne : s ≠ d := by rintro rfl; simp [terminal] at one
  obtain ⟨x, rest, rfl, mem, tail⟩ := advance ne h
  rw [one, List.mem_singleton] at mem
  subst x
  exact ⟨rest, rfl, tail⟩

private theorem block {p i b k : Nat} (hp : p < k) (hi : i < b) :
    p * b + i < k * b := by
  have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at h
  omega

private theorem aggregation (t : FatTreeSpec.Tree) (s d g : Nat)
    (hs : s < t.leaves) (hd : d < t.leaves) (hg : g < t.width) :
    nextHops (.fatTree t) (t.agg (t.pod s) g) d =
      if t.pod s = t.pod d then [d] else (List.range t.width).map (t.core g) := by
  have pos : 0 < t.width := by omega
  have pod : t.pod s < t.k := (Nat.div_lt_iff_lt_mul pos).mpr hs
  have row : t.pod s * t.width + g < t.leaves := block pod hg
  have lower : t.leaves ≤ t.agg (t.pod s) g := by unfold FatTreeSpec.Tree.agg; omega
  have upper : t.agg (t.pod s) g < 2 * t.leaves := by unfold FatTreeSpec.Tree.agg; omega
  have good : ¬ (t.leaves ≤ d ∨ t.nodes ≤ t.agg (t.pod s) g ∨ t.agg (t.pod s) g = d) := by
    unfold FatTreeSpec.Tree.nodes
    omega
  have offset : t.agg (t.pod s) g - t.leaves = g + t.pod s * t.width := by
    unfold FatTreeSpec.Tree.agg
    omega
  have group : t.pod (t.agg (t.pod s) g - t.leaves) = t.pod s := by
    rw [offset, FatTreeSpec.Tree.pod, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hg,
      Nat.zero_add]
  simp only [nextHops, good, Nat.not_lt.mpr lower, upper, group, ↓reduceIte,
    FatTreeSpec.Tree.uplinks]
  simp only [offset, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]

private theorem core_down (t : FatTreeSpec.Tree) (d g c : Nat)
    (hd : d < t.leaves) (hg : g < t.width) (hc : c < t.width) :
    nextHops (.fatTree t) (t.core g c) d = [t.agg (t.pod d) g] := by
  have pos : 0 < t.width := by omega
  have row : g * t.width + c < t.cores := block hg hc
  have lower : 2 * t.leaves ≤ t.core g c := by unfold FatTreeSpec.Tree.core; omega
  have good : ¬ (t.leaves ≤ d ∨ t.nodes ≤ t.core g c ∨ t.core g c = d) := by
    unfold FatTreeSpec.Tree.nodes FatTreeSpec.Tree.core
    omega
  have offset : t.core g c - 2 * t.leaves = c + g * t.width := by
    unfold FatTreeSpec.Tree.core
    omega
  simp only [nextHops, good, show ¬ t.core g c < t.leaves by omega, Nat.not_lt.mpr lower,
    ↓reduceIte, FatTreeSpec.Tree.down, offset, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hc,
    Nat.zero_add]

/-- A source and destination can be supplied in either order. In a cross-pod
walk the two independent choices give one rank `g * width + c`. -/
theorem walk_rank (f : Fabric) (s d : Nat) (xs : List Nat)
    (hs : s < leaves f) (hd : d < leaves f) (walk : Walk f d s xs) :
    ∃ r, r < f.candidateCount s d ∧ f.switchPath s d r = some (s :: xs) := by
  by_cases ne : s = d
  · subst s
    rw [done walk]
    refine ⟨0, ?_⟩
    cases f <;> simp only [leaves] at hd <;>
      simp [Fabric.candidateCount, Fabric.switchPath, hd]
  obtain ⟨n, rest, rfl, mem, tail⟩ := advance ne walk
  cases f with
  | rail a b =>
    simp only [leaves] at hs hd
    have good : ¬ (a ≤ d ∨ a + b ≤ s ∨ s = d) := by omega
    simp only [nextHops, good, hs, ↓reduceIte, uplinks, List.mem_map, List.mem_range] at mem
    obtain ⟨p, hp, rfl⟩ := mem
    have spine : nextHops (.rail a b) (a + p) d = [d] := by
      simp only [nextHops, show ¬ (a ≤ d ∨ a + b ≤ a + p ∨ a + p = d) by omega,
        show ¬ a + p < a by omega, ↓reduceIte]
    obtain ⟨last, rfl, endWalk⟩ := forced spine tail
    rw [done endWalk]
    exact ⟨p, by simp [Fabric.candidateCount, Fabric.switchPath, hs, hd, ne, hp]⟩
  | fatTree t =>
    simp only [leaves] at hs hd
    have good : ¬ (t.leaves ≤ d ∨ t.nodes ≤ s ∨ s = d) := by
      unfold FatTreeSpec.Tree.nodes
      omega
    simp only [nextHops, good, hs, ↓reduceIte, FatTreeSpec.Tree.uplinks, List.mem_map,
      List.mem_range] at mem
    obtain ⟨g, hg, rfl⟩ := mem
    have agg := aggregation t s d g hs hd hg
    by_cases same : t.pod s = t.pod d
    · rw [ite_eq_left same] at agg
      obtain ⟨last, rfl, endWalk⟩ := forced agg tail
      rw [done endWalk]
      exact ⟨g, by simp [Fabric.candidateCount, Fabric.switchPath, hs, hd, ne, same, hg]⟩
    simp only [same, ↓reduceIte] at agg
    have diff : t.agg (t.pod s) g ≠ d := by unfold FatTreeSpec.Tree.agg; omega
    obtain ⟨k, rest, rfl, mem, fromCore⟩ := advance diff tail
    rw [agg, List.mem_map] at mem
    obtain ⟨c, hc, rfl⟩ := mem
    rw [List.mem_range] at hc
    obtain ⟨rest, rfl, down⟩ := forced (core_down t d g c hd hg hc) fromCore
    have finalHop := aggregation t d d g hd hd hg
    simp only [↓reduceIte] at finalHop
    obtain ⟨last, rfl, endWalk⟩ := forced finalHop down
    rw [done endWalk]
    have pos : 0 < t.width := by omega
    have small := block hg hc
    have div : (g * t.width + c) / t.width = g := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hc, Nat.zero_add]
    have rem : (g * t.width + c) % t.width = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    exact ⟨g * t.width + c, by simp [Fabric.candidateCount, Fabric.switchPath, hs, hd, ne, same, small, div, rem]⟩

/-- Conversely, each rank accepted by the decoder takes a permitted
    next hop at every switch, including the downward part of a fat-tree. -/
theorem rank_walk {f : Fabric} {s d r : Nat} {path : List Nat}
    (route : f.switchPath s d r = some path) :
    ∃ xs, path = s :: xs ∧ Walk f d s xs := by
  by_cases ne : s = d
  · subst s
    refine ⟨[], ?_, rfl⟩
    cases f <;> simp only [Fabric.switchPath] at route <;> split_ifs at route <;> cases route <;> rfl
  cases f with
  | rail a b =>
    simp only [Fabric.switchPath, ne, ↓reduceIte] at route
    split at route
    · rename_i ends
      split at route
      · rename_i small
        cases route
        have src : ¬ (a ≤ d ∨ a + b ≤ s ∨ s = d) := by omega
        have spine : ¬ (a ≤ d ∨ a + b ≤ a + r ∨ a + r = d) := by omega
        refine ⟨_, rfl, ?_, ?_, rfl⟩
        · simp only [nextHops, src, ends.1, ↓reduceIte, uplinks]
          exact List.mem_map.mpr ⟨_, List.mem_range.mpr small, rfl⟩
        · simp only [nextHops, spine, show ¬ a + r < a by omega, ↓reduceIte, List.mem_singleton]
      · cases route
    · cases route
  | fatTree t =>
    simp only [Fabric.switchPath, ne, ↓reduceIte] at route
    split at route
    · rename_i ends
      have pos : 0 < t.width := by
        by_contra! zero
        have := ends.1
        simp [FatTreeSpec.Tree.leaves, Nat.eq_zero_of_le_zero zero] at this
      have good : ¬ (t.leaves ≤ d ∨ t.nodes ≤ s ∨ s = d) := by
        unfold FatTreeSpec.Tree.nodes
        omega
      have first (g : Nat) (hg : g < t.width) : t.agg (t.pod s) g ∈ nextHops (.fatTree t) s d := by
        simp only [nextHops, good, ends.1, ↓reduceIte, FatTreeSpec.Tree.uplinks]
        exact List.mem_map.mpr ⟨_, List.mem_range.mpr hg, rfl⟩
      split at route
      · rename_i same
        split at route
        · rename_i small
          cases route
          refine ⟨_, rfl, first _ small, ?_, rfl⟩
          rw [aggregation t s d r ends.1 ends.2 small, ite_eq_left same]; exact List.mem_singleton_self _
        · cases route
      · rename_i diff
        split at route
        · rename_i small
          cases route
          have hg := (Nat.div_lt_iff_lt_mul pos).mpr small
          have hc := Nat.mod_lt r pos
          refine ⟨_, rfl, first _ hg, ?_, ?_, ?_, rfl⟩
          · rw [aggregation t s d _ ends.1 ends.2 hg, ite_eq_right diff]
            exact List.mem_map.mpr ⟨_, List.mem_range.mpr hc, rfl⟩
          · rw [core_down t d _ _ ends.2 hg hc]; exact List.mem_singleton_self _
          · simp only [aggregation t d d _ ends.2 ends.2 hg, ↓reduceIte, List.mem_singleton]
        · cases route
    · cases route

end AdaptiveProof
