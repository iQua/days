import Proof.Spray.SpecLaws
import Proof.Time.Funs
import Proof.Words

/-!
# The random numbers

`spray::hash2` is `SpraySpec.hashWords` for two words. The proof is that of `Proof.Spray.Hash`, for the text of `Proof.Bbr.Funs`.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result Protocols RustTime SpraySpec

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
theorem hash2_spec (seed tag first second : U64) :
    spray.hash2 seed tag first second ⦃ r => r.val = hashWords seed.val tag.val [first.val, second.val] ⦄ := by
  obtain ⟨x, e1, v1⟩ := mix_refines (seed ^^^ tag)
  obtain ⟨y, e2, v2⟩ := mix_refines (x ^^^ first)
  obtain ⟨z, e3, v3⟩ := mix_refines (y ^^^ second)
  unfold spray.hash2
  simp only [lift, bind_ok, e1, e2, e3, WP.spec_ok]
  unfold hashWords
  rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, v3, UScalar.val_xor, v2, UScalar.val_xor, v1, UScalar.val_xor,
    u64_mod_word seed, u64_mod_word tag, u64_mod_word first, u64_mod_word second]

end BbrProof
