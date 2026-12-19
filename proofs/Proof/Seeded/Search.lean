import Proof.Seeded.Model

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

/-- The branchless loop keeps `size` candidates from `base` and narrows them to one. -/
private theorem search_loop (cum : Slice U64) (p : U64)
    (mono : ∀ i j, i ≤ j → j < cum.length → cum.val[i]!.val ≤ cum.val[j]!.val)
    (size base : Usize) (hs : 1 ≤ size.val) (hb : base.val + size.val ≤ cum.length)
    (below : ∀ e, e < base.val → cum.val[e]!.val ≤ p.val)
    (above : ∀ e, base.val + size.val ≤ e → e < cum.length → p.val < cum.val[e]!.val) :
    ∃ x, seeded_matrix.expert_at_loop cum p size base = ok x ∧ x.val < cum.length ∧
      (∀ e, e < x.val → cum.val[e]!.val ≤ p.val) ∧
      (∀ e, x.val + 1 ≤ e → e < cum.length → p.val < cum.val[e]!.val) := by
  rw [seeded_matrix.expert_at_loop.eq_def]
  by_cases h : 1 < size.val
  · have gt : size > 1#usize := by scalar_tac
    obtain ⟨half, hhalf, halfv⟩ := success (Usize.div_spec size (y := 2#usize) (by decide))
    change half.val = size.val / 2 at halfv
    obtain ⟨mid, hmid, midv⟩ := success (Usize.add_spec (x := base) (y := half) (by scalar_tac))
    have midlt : mid.val < cum.length := by omega
    obtain ⟨c, hc, cv⟩ := success (Slice.index_usize_spec cum mid midlt)
    have cget : c.val = cum.val[mid.val]!.val := by
      rw [cv, getElem!_pos cum.val mid.val midlt]
    obtain ⟨s1, hs1, s1v⟩ := success (Usize.sub_spec (x := size) (y := half) (by omega))
    have s1v' : s1.val = size.val - half.val := s1v.1
    by_cases hle : c.val ≤ p.val
    · have le : c ≤ p := (UScalar.le_equiv _ _).mpr hle
      obtain ⟨x, run, hx⟩ := search_loop cum p mono s1 mid (by omega) (by omega)
        (fun e he => Nat.le_trans (mono e mid.val (by omega) midlt) (by rw [← cget]; exact hle))
        (fun e he hlen => above e (by omega) hlen)
      refine ⟨x, ?_, hx⟩
      simp only [gt, ↓reduceIte, hhalf, bind_ok, hmid, hc, le, hs1, run]
    · have nle : ¬ c ≤ p := fun l => hle ((UScalar.le_equiv _ _).mp l)
      obtain ⟨x, run, hx⟩ := search_loop cum p mono s1 base (by omega) (by omega) below
        (fun e he hlen => by
          by_cases top : base.val + size.val ≤ e
          · exact above e top hlen
          · have : p.val < c.val := by omega
            exact Nat.lt_of_lt_of_le this (by rw [cget]; exact mono mid.val e (by omega) hlen))
      refine ⟨x, ?_, hx⟩
      simp only [gt, ↓reduceIte, hhalf, bind_ok, hmid, hc, nle, hs1, run]
  · have ng : ¬ size > 1#usize := by scalar_tac
    have one : size.val = 1 := by omega
    refine ⟨base, by simp only [ng, ↓reduceIte], by omega, below,
      fun e he hlen => above e (by omega) hlen⟩
termination_by size.val
decreasing_by all_goals omega

/-- `expert_at` is the first index whose cumulative weight exceeds the point. -/
theorem expert_at_refines (cum : Slice U64) (p : U64)
    (mono : ∀ i j, i ≤ j → j < cum.length → cum.val[i]!.val ≤ cum.val[j]!.val) :
    ∃ x, seeded_matrix.expert_at cum p = ok x ∧ x.val ≤ cum.length ∧
      (∀ e, e < x.val → cum.val[e]!.val ≤ p.val) ∧
      (∀ e, x.val ≤ e → e < cum.length → p.val < cum.val[e]!.val) := by
  have lenv : (Slice.len cum).val = cum.length := by simp [Slice.length]
  by_cases hz : cum.length = 0
  · have z : Slice.len cum = 0#usize := by scalar_tac
    refine ⟨0#usize, by simp only [seeded_matrix.expert_at, z, ↓reduceIte], by simp, ?_, ?_⟩
    · intro e he; simp at he
    · intro e _ hlen; omega
  · have nz : ¬ Slice.len cum = 0#usize := by scalar_tac
    obtain ⟨b, run, blt, below, above⟩ := search_loop cum p mono (Slice.len cum) 0#usize
      (by omega) (by simp [Slice.length]) (fun e he => by simp at he)
      (fun e he hlen => by simp at he; unfold Slice.length at hlen; omega)
    obtain ⟨c, hc, cv⟩ := success (Slice.index_usize_spec cum b blt)
    have cget : c.val = cum.val[b.val]!.val := by
      rw [cv, getElem!_pos cum.val b.val blt]
    by_cases hle : c.val ≤ p.val
    · have le : c ≤ p := (UScalar.le_equiv _ _).mpr hle
      obtain ⟨b1, hb1, b1v⟩ := success (Usize.add_spec (x := b) (y := 1#usize) (by scalar_tac))
      change b1.val = b.val + 1 at b1v
      refine ⟨b1, ?_, by omega, ?_, ?_⟩
      · simp only [seeded_matrix.expert_at, nz, ↓reduceIte, run, bind_ok, hc, le, hb1]
      · intro e he
        by_cases eq : e = b.val
        · rw [eq, ← cget]; exact hle
        · exact below e (by omega)
      · intro e he hlen; exact above e (by omega) hlen
    · have nle : ¬ c ≤ p := fun l => hle ((UScalar.le_equiv _ _).mp l)
      refine ⟨b, ?_, by omega, below, ?_⟩
      · simp only [seeded_matrix.expert_at, nz, ↓reduceIte, run, bind_ok, hc, nle]
      · intro e he hlen
        by_cases eq : e = b.val
        · rw [eq, ← cget]; omega
        · exact above e (by omega) hlen

end SeededProof
