import Proof.Adaptive.Spec
import Proof.Spray.Permute

/-! # Two draws without replacement and the load comparison -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime

theorem tag_first_val : adaptive.TAG_FIRST.val = AdaptiveSpec.tagFirst := by
  simp [adaptive.TAG_FIRST, AdaptiveSpec.tagFirst]

theorem tag_second_val : adaptive.TAG_SECOND.val = AdaptiveSpec.tagSecond := by
  simp [adaptive.TAG_SECOND, AdaptiveSpec.tagSecond]

theorem samples_none (seed : U64) (s : U32) (n : U64) (m : U32) (hm : m.val < 2) :
    adaptive.samples seed s n m = ok none := by
  have small : m < 2#u32 := by scalar_tac
  simp only [adaptive.samples, small, ↓reduceIte]

/-- Both positions, including the skip over the first one, for every legal fanout. -/
theorem samples_refines (seed : U64) (s : U32) (n : U64) (m : U32) (hm : 2 ≤ m.val) :
    ∃ i j, adaptive.samples seed s n m = ok (some (i, j)) ∧
      (i.val, j.val) = AdaptiveSpec.samples seed.val s.val n.val m.val := by
  have large : ¬ m < 2#u32 := by scalar_tac
  have bound : m.val < 2 ^ 32 := by scalar_tac
  obtain ⟨k, sub, vk, _⟩ := success (U32.sub_spec (x := m) (y := 1#u32) (by scalar_tac))
  simp at vk
  obtain ⟨a, ha, va⟩ := SprayProof.hash2_refines seed adaptive.TAG_FIRST (UScalar.cast .U64 s) n
  obtain ⟨b, hb, vb⟩ := SprayProof.hash2_refines seed adaptive.TAG_SECOND (UScalar.cast .U64 s) n
  obtain ⟨i, hi, vi⟩ := success (U64.rem_spec a (y := UScalar.cast .U64 m)
    (by rw [SprayProof.u32_to_u64_val]; omega))
  obtain ⟨j, hj, vj⟩ := success (U64.rem_spec b (y := UScalar.cast .U64 k)
    (by rw [SprayProof.u32_to_u64_val]; omega))
  rw [SprayProof.u32_to_u64_val] at vi vj
  have ilt : i.val < m.val := vi ▸ Nat.mod_lt _ (by omega)
  have jlt : j.val < k.val := vj ▸ Nat.mod_lt _ (by omega)
  have icast := SprayProof.u64_to_u32_val (x := i) (by omega)
  rw [va, tag_first_val, SprayProof.u32_to_u64_val] at vi
  rw [vb, tag_second_val, SprayProof.u32_to_u64_val, vk] at vj
  unfold adaptive.samples AdaptiveSpec.samples
  simp only [large, ↓reduceIte, lift, bind_ok, ha, hi, hb, sub, hj, ← vi, ← vj]
  by_cases less : j.val < i.val
  · have jcast := SprayProof.u64_to_u32_val (x := j) (by omega)
    refine ⟨UScalar.cast .U32 i, UScalar.cast .U32 j, ?_, ?_⟩
    · simp only [UScalar.lt_equiv, less, ↓reduceIte]
    · simp only [less, ↓reduceIte, icast, jcast]
  · obtain ⟨r, inc, vr⟩ := success (U64.add_spec (x := j) (y := 1#u64) (by scalar_tac))
    simp at vr
    have rcast := SprayProof.u64_to_u32_val (x := r) (by omega)
    refine ⟨UScalar.cast .U32 i, UScalar.cast .U32 r, ?_, ?_⟩
    · simp only [UScalar.lt_equiv, less, ↓reduceIte, inc, bind_ok]
    · simp only [less, ↓reduceIte, icast, rcast, vr]

theorem full_iff (n : U64) : n = core.num.U64.MAX ↔ n.val + 1 ≥ SeededSpec.word := by
  have bound : n.val < 2 ^ 64 := by scalar_tac
  rw [UScalar.eq_equiv, show core.num.U64.MAX.val = 2 ^ 64 - 1 by rfl, SeededSpec.word]
  omega

theorem choose_exhausted (st : adaptive.AdaptiveState) (a b : U32) (x y z : U64)
    (full : st.decisions.val + 1 ≥ SeededSpec.word) :
    adaptive.choose st a b x y z = ok none := by
  simp only [adaptive.choose, full_iff, full, ↓reduceIte]

/-- The caller supplies the three current loads. With empty memory the last
argument is unconstrained. The returned port also becomes the entire memory. -/
theorem choose_refines (st : adaptive.AdaptiveState) (a b : U32) (x y z : U64)
    (load : Nat → Nat) (ha : load a.val = x.val) (hb : load b.val = y.val)
    (hr : ∀ p ∈ st.memory, load p.val = z.val)
    (room : st.decisions.val + 1 < SeededSpec.word) :
    ∃ p next, adaptive.choose st a b x y z = ok (some (p, next)) ∧
      p.val = AdaptiveSpec.choose load a.val b.val (st.memory.map (·.val)) ∧
      next.memory = some p ∧ next.decisions.val = st.decisions.val + 1 := by
  have ne : st.decisions ≠ core.num.U64.MAX := mt (full_iff _).mp (Nat.not_le.mpr room)
  obtain ⟨n, inc, vn⟩ := success (U64.add_spec (x := st.decisions) (y := 1#u64) (by
    unfold SeededSpec.word at room
    scalar_tac))
  simp at vn
  unfold adaptive.choose AdaptiveSpec.choose AdaptiveSpec.lighter
  cases mem : st.memory with
  | none =>
    by_cases second : y.val < x.val <;>
      simp [ne, UScalar.lt_equiv, second, inc, vn, ha, hb]
  | some r =>
    have vz := hr r mem
    by_cases second : y.val < x.val
    · by_cases remembered : z.val < y.val <;>
        simp [ne, UScalar.lt_equiv, second, remembered, inc, vn, ha, hb, vz]
    · by_cases remembered : z.val < x.val <;>
        simp [ne, UScalar.lt_equiv, second, remembered, inc, vn, ha, hb, vz]

end AdaptiveProof
