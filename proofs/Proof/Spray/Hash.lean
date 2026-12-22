import Proof.Spray.SpecLaws
import Proof.Time.Funs
import Proof.Words

/-!
# Seeded SplitMix64 hash refinements (`hash_words`, `hash2`, `hash4`, `flow_key`)

Proves that the extracted `days_executor::spray` hashing functions in `RustTime`
compute `SpraySpec.hashWords` and `SpraySpec.flowKey` exactly.
-/

namespace SprayProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.spray SpraySpec

theorem size64 : UScalar.size .U64 = SeededSpec.word := by
  rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
  rfl

private theorem finish_val (a s b t c u : U64)
    (hsn : s.val = a.val >>> 30)
    (hb : b = core.num.U64.wrapping_mul (a ^^^ s) 13787848793156543929#u64)
    (htn : t.val = b.val >>> 27)
    (hc : c = core.num.U64.wrapping_mul (b ^^^ t) 10723151780598845931#u64)
    (hun : u.val = c.val >>> 31) :
    (c ^^^ u).val = SeededSpec.finalize a.val := by
  have hmid : b.val = (a.val ^^^ (a.val >>> 30)) * 0xbf58476d1ce4e5b9 % SeededSpec.word := by
    rw [hb, core.num.U64.wrapping_mul_val_eq, size64, UScalar.val_xor, hsn]
    rfl
  have hend : c.val = (b.val ^^^ (b.val >>> 27)) * 0x94d049bb133111eb % SeededSpec.word := by
    rw [hc, core.num.U64.wrapping_mul_val_eq, size64, UScalar.val_xor, htn]
    rfl
  rw [UScalar.val_xor, hun, hend, hmid]
  rfl

private theorem advance_u64 (s : U64) :
    (core.num.U64.wrapping_add s 11400714819323198485#u64).val =
      (s.val + SeededSpec.gamma) % SeededSpec.word := by
  rw [core.num.U64.wrapping_add_val_eq, size64]
  rfl

/-- `RustTime.splitmix.mix` refines `SeededSpec.mix`. -/
theorem mix_refines (x : U64) :
    ∃ r, RustTime.splitmix.mix x = ok r ∧ r.val = SeededSpec.mix x.val := by
  let a := core.num.U64.wrapping_add x 11400714819323198485#u64
  obtain ⟨s, hs, hsn, _⟩ := success (U64.ShiftRight_IScalar_spec a 30#i32 (by decide) (by decide))
  let b := core.num.U64.wrapping_mul (a ^^^ s) 13787848793156543929#u64
  obtain ⟨t, ht, htn, _⟩ := success (U64.ShiftRight_IScalar_spec b 27#i32 (by decide) (by decide))
  let c := core.num.U64.wrapping_mul (b ^^^ t) 10723151780598845931#u64
  obtain ⟨u, hu, hun, _⟩ := success (U64.ShiftRight_IScalar_spec c 31#i32 (by decide) (by decide))
  refine ⟨c ^^^ u, ?_, ?_⟩
  · dsimp only [c, b, a] at hs ht hu ⊢
    simp only [RustTime.splitmix.mix, lift, bind_ok, hs, ht, hu]
  · rw [finish_val a s b t c u hsn rfl htn rfl hun, SeededSpec.mix, SeededSpec.output,
      Nat.one_mul, ← advance_u64]

theorem u64_mod_word (x : U64) : x.val % SeededSpec.word = x.val :=
  Nat.mod_eq_of_lt (by have := x.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; exact this)

private theorem hash_words_loop_spec (words : Slice U64) (x : U64) (i : Usize)
    (_hi : i.val ≤ words.length) :
    ∃ r, spray.hash_words_loop words x i = ok r ∧
      r.val = ((words.val.map (·.val)).drop i.val).foldl
        (fun acc w => SeededSpec.mix (acc ^^^ (w % SeededSpec.word))) x.val := by
  rw [spray.hash_words_loop.eq_def]
  by_cases hlt : i.val < words.length
  · have hlt' : i < Slice.len words := by simp [Slice.length] at hlt ⊢; scalar_tac
    obtain ⟨w, hw, wv⟩ := success (Slice.index_usize_spec words i (by simpa [Slice.length] using hlt))
    obtain ⟨x1, hx1, vx1⟩ := mix_refines (x ^^^ w)
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have := words.property; simp [Slice.length] at hlt this ⊢; scalar_tac))
    obtain ⟨r, hrun, hr⟩ := hash_words_loop_spec words x1 i1 (by simp at i1v; omega)
    refine ⟨r, ?_, ?_⟩
    · simp only [hlt', ↓reduceIte, hw, lift, bind_ok, hx1, hi1, hrun]
    · rw [hr]
      have hdrop : (words.val.map (·.val)).drop i.val =
          w.val :: (words.val.map (·.val)).drop i1.val := by
        simp at i1v
        rw [i1v, List.drop_eq_getElem_cons (by simp [Slice.length] at hlt ⊢; omega)]
        simp [wv]
      rw [hdrop, List.foldl_cons, vx1, UScalar.val_xor, u64_mod_word]
  · have hge : ¬ i < Slice.len words := by simp [Slice.length] at hlt ⊢; scalar_tac
    refine ⟨x, by simp only [hge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp [Slice.length] at hlt _hi ⊢; omega)]
    rfl
termination_by words.length - i.val
decreasing_by simp at i1v; simp [Slice.length] at hlt ⊢; omega

/-- `spray::hash_words` refines `SpraySpec.hashWords`. -/
theorem hash_words_refines (seed tag : U64) (words : Slice U64) :
    ∃ r, spray.hash_words seed tag words = ok r ∧
      r.val = hashWords seed.val tag.val (words.val.map (·.val)) := by
  obtain ⟨x0, hx0, vx0⟩ := mix_refines (seed ^^^ tag)
  obtain ⟨r, hrun, hr⟩ := hash_words_loop_spec words x0 0#usize (by simp)
  refine ⟨r, ?_, ?_⟩
  · simp only [spray.hash_words, lift, bind_ok, hx0, hrun]
  · rw [hr, show (0#usize).val = 0 by simp, List.drop_zero, vx0, UScalar.val_xor]
    unfold hashWords
    rw [u64_mod_word seed, u64_mod_word tag]

/-- `spray::hash2` refines `SpraySpec.hashWords` on 2 words. -/
theorem hash2_refines (seed tag w0 w1 : U64) :
    ∃ r, spray.hash2 seed tag w0 w1 = ok r ∧
      r.val = hashWords seed.val tag.val [w0.val, w1.val] := by
  obtain ⟨x0, hx0, vx0⟩ := mix_refines (seed ^^^ tag)
  obtain ⟨x1, hx1, vx1⟩ := mix_refines (x0 ^^^ w0)
  obtain ⟨x2, hx2, vx2⟩ := mix_refines (x1 ^^^ w1)
  refine ⟨x2, ?_, ?_⟩
  · simp only [spray.hash2, lift, bind_ok, hx0, hx1, hx2]
  · unfold hashWords
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil,
      vx2, UScalar.val_xor, vx1, UScalar.val_xor, vx0, UScalar.val_xor,
      u64_mod_word seed, u64_mod_word tag, u64_mod_word w0, u64_mod_word w1]

/-- `spray::hash4` refines `SpraySpec.hashWords` on 4 words. -/
theorem hash4_refines (seed tag w0 w1 w2 w3 : U64) :
    ∃ r, spray.hash4 seed tag w0 w1 w2 w3 = ok r ∧
      r.val = hashWords seed.val tag.val [w0.val, w1.val, w2.val, w3.val] := by
  obtain ⟨x0, hx0, vx0⟩ := mix_refines (seed ^^^ tag)
  obtain ⟨x1, hx1, vx1⟩ := mix_refines (x0 ^^^ w0)
  obtain ⟨x2, hx2, vx2⟩ := mix_refines (x1 ^^^ w1)
  obtain ⟨x3, hx3, vx3⟩ := mix_refines (x2 ^^^ w2)
  obtain ⟨x4, hx4, vx4⟩ := mix_refines (x3 ^^^ w3)
  refine ⟨x4, ?_, ?_⟩
  · simp only [spray.hash4, lift, bind_ok, hx0, hx1, hx2, hx3, hx4]
  · unfold hashWords
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      vx4, UScalar.val_xor, vx3, UScalar.val_xor, vx2, UScalar.val_xor,
      vx1, UScalar.val_xor, vx0, UScalar.val_xor,
      u64_mod_word seed, u64_mod_word tag, u64_mod_word w0, u64_mod_word w1,
      u64_mod_word w2, u64_mod_word w3]

theorem tag_flow_key_val : TAG_FLOW_KEY.val = tagFlowKey := by unfold TAG_FLOW_KEY tagFlowKey; simp
theorem tag_random_val : TAG_RANDOM.val = tagRandom := by unfold TAG_RANDOM tagRandom; simp
theorem tag_offset_val : TAG_OFFSET.val = tagOffset := by unfold TAG_OFFSET tagOffset; simp
theorem tag_stride_val : TAG_STRIDE.val = tagStride := by unfold TAG_STRIDE tagStride; simp
theorem tag_hop_val : TAG_HOP.val = tagHop := by unfold TAG_HOP tagHop; simp

/-- `spray::flow_key` refines `SpraySpec.flowKey`. -/
theorem flow_key_refines (seed semantic_seed direction src_host dst_host : U64) :
    ∃ r, spray.flow_key seed semantic_seed direction src_host dst_host = ok r ∧
      r.val = flowKey seed.val semantic_seed.val direction.val src_host.val dst_host.val := by
  obtain ⟨r, hr, hv⟩ := hash4_refines seed TAG_FLOW_KEY semantic_seed direction src_host dst_host
  refine ⟨r, hr, ?_⟩
  rw [hv, tag_flow_key_val]
  rfl

end SprayProof
