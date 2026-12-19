import Proof.Shortest.Network
import Proof.Shortest.PodLabels

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest.topos.route.shortest ShortestSpec

private theorem tier_refines (e w a b : Usize) (width : 0 < w.val) :
    ∃ pass, tier_edge e w a b = ok pass ∧
      (pass = true → tierEdge e.val w.val a.val b.val) := by
  obtain ⟨lo, hi, order, lower, upper, sorted⟩ :
      ∃ lo hi : Usize, (if a < b then ok (a, b) else ok (b, a)) = ok (lo, hi) ∧
        lo.val = min a.val b.val ∧ hi.val = max a.val b.val ∧ lo.val ≤ hi.val := by
    simp only [UScalar.lt_equiv]
    split
    · rename_i h
      exact ⟨a, b, rfl, (Nat.min_eq_left h.le).symm, (Nat.max_eq_right h.le).symm, h.le⟩
    · rename_i h
      have le := Nat.le_of_not_lt h
      exact ⟨b, a, rfl, (Nat.min_eq_right le).symm, (Nat.max_eq_left le).symm, le⟩
  simp only [tier_edge, order, bind_ok, uncurry, tierEdge, ← lower, ← upper]
  simp only [UScalar.lt_equiv, UScalar.le_equiv]
  split
  · rename_i leaf
    split
    · rename_i agg
      obtain ⟨offset, sub, value, _⟩ := Protocols.success (Usize.sub_spec agg)
      simp only [sub, bind_ok, value]
      split
      · rename_i within
        obtain ⟨x, divL, xl⟩ := Protocols.success (Usize.div_spec lo (Nat.ne_of_gt width))
        obtain ⟨y, divH, yh⟩ := Protocols.success (Usize.div_spec offset (Nat.ne_of_gt width))
        simp only [divL, divH, bind_ok]
        refine ⟨_, rfl, fun pass => .inl ⟨leaf, agg, within, ?_⟩⟩
        simpa only [decide_eq_true_eq, UScalar.eq_equiv, xl, yh, value] using pass
      · exact ⟨false, rfl, by simp⟩
    · exact ⟨false, rfl, by simp⟩
  · rename_i other
    have agg := Nat.le_of_not_lt other
    obtain ⟨_, sub, value, _⟩ := Protocols.success (Usize.sub_spec agg)
    simp only [sub, bind_ok, value]
    split
    · rename_i within
      have core := Nat.le_trans agg sorted
      obtain ⟨_, subH, high, _⟩ := Protocols.success (Usize.sub_spec core)
      simp only [subH, bind_ok]
      refine ⟨_, rfl, fun pass => .inr ⟨agg, within, core, ?_⟩⟩
      simpa only [decide_eq_true_eq, UScalar.le_equiv, high] using pass
    · exact ⟨false, rfl, by simp⟩

variable {T : Type} {ops : Network T} {net : T} {g : Graph}

private theorem layout_from (lib : Library ops net g) (e w count i : Usize)
    (width : 0 < w.val) (size : count.val = g.links.length) :
    ∃ pass, layout_loop ops net e w count i = ok pass ∧
      (pass = true → ∀ j a c, i.val ≤ j → g.links[j]? = some (a, c) →
        tierEdge e.val w.val a c) := by
  rw [layout_loop.eq_def]
  simp only [UScalar.lt_equiv]
  split
  · rename_i more
    obtain ⟨a, b, read, found, _, _⟩ := lib.edge i (more.trans_eq size)
    obtain ⟨pass, test, link⟩ := tier_refines e w a b width
    simp only [read, bind_ok, uncurry, test]
    cases pass
    · exact ⟨false, rfl, by simp⟩
    obtain ⟨next, inc, pos⟩ := advance i count more
    obtain ⟨done, run, rest⟩ := layout_from lib e w count next width size
    refine ⟨done, by simp only [↓reduceIte, inc, bind_ok, run], ?_⟩
    intro accepted j x y lo entry
    rcases Nat.eq_or_lt_of_le lo with eq | after
    · subst j
      rw [found, Option.some.injEq, Prod.mk.injEq] at entry
      obtain ⟨rfl, rfl⟩ := entry
      exact link rfl
    · exact rest accepted j x y (by rw [pos]; exact after) entry
  · rename_i stop
    refine ⟨true, rfl, ?_⟩
    intro _ j x y lo entry
    rw [List.getElem?_eq_none (by omega)] at entry
    contradiction
termination_by count.val - i.val
decreasing_by omega

theorem layout_refines (lib : Library ops net g) (e w : Usize) :
    ∃ b, layout ops net e w = ok b ∧
      (b = true → 0 < w.val ∧ ∀ a c, (a, c) ∈ g.links → tierEdge e.val w.val a c) := by
  simp only [layout, UScalar.eq_equiv, show (0#usize).val = 0 from rfl]
  split
  · exact ⟨false, rfl, by simp⟩
  · rename_i nonzero
    have width := Nat.pos_of_ne_zero nonzero
    obtain ⟨count, links, size⟩ := lib.links
    obtain ⟨b, run, valid⟩ := layout_from lib e w count 0#usize width size
    refine ⟨b, by simp only [links, bind_ok, run], fun accepted => ⟨width, ?_⟩⟩
    intro a c entry
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp entry
    exact valid accepted j a c (Nat.zero_le _) found

theorem pod_label_refines (e w s v : Usize) (width : 0 < w.val) :
    ∃ n, pod_label e w s v = ok n ∧ n.val = podLabel e.val w.val s.val v.val := by
  obtain ⟨_, ds, ps⟩ := Protocols.success (Usize.div_spec s (Nat.ne_of_gt width))
  by_cases leaf : v.val < e.val
  · obtain ⟨_, dv, pv⟩ := Protocols.success (Usize.div_spec v (Nat.ne_of_gt width))
    simp only [pod_label, podLabel, UScalar.lt_equiv, leaf, ↓reduceIte, dv, ds, bind_ok,
      UScalar.eq_equiv, pv, ps]
    split
    · exact ⟨_, rfl, rfl⟩
    · split <;> exact ⟨_, rfl, rfl⟩
  · obtain ⟨i, sub, vi, _⟩ := Protocols.success (Usize.sub_spec (Nat.le_of_not_lt leaf))
    obtain ⟨_, di, pi⟩ := Protocols.success (Usize.div_spec i (Nat.ne_of_gt width))
    simp only [pod_label, podLabel, UScalar.lt_equiv, leaf, ↓reduceIte, sub, di, ds, bind_ok,
      UScalar.eq_equiv, pi, ps, vi]
    split
    · split <;> exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩

end ShortestProof
