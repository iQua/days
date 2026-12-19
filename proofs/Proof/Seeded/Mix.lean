import Proof.Seeded.Funs
import Proof.Seeded.Spec
import Proof.Words

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

theorem size64 : UScalar.size .U64 = word := by
  rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
  rfl

/-- The finalizer's words: three constant shifts, two XORs and two wrapping products. -/
private theorem finish_val (a s b t c u : U64)
    (hsn : s.val = a.val >>> 30)
    (hb : b = core.num.U64.wrapping_mul (a ^^^ s) 13787848793156543929#u64)
    (htn : t.val = b.val >>> 27)
    (hc : c = core.num.U64.wrapping_mul (b ^^^ t) 10723151780598845931#u64)
    (hun : u.val = c.val >>> 31) :
    (c ^^^ u).val = finalize a.val := by
  have hmid : b.val = (a.val ^^^ (a.val >>> 30)) * 0xbf58476d1ce4e5b9 % word := by
    rw [hb, core.num.U64.wrapping_mul_val_eq, size64, UScalar.val_xor, hsn]
    rfl
  have hend : c.val = (b.val ^^^ (b.val >>> 27)) * 0x94d049bb133111eb % word := by
    rw [hc, core.num.U64.wrapping_mul_val_eq, size64, UScalar.val_xor, htn]
    rfl
  rw [UScalar.val_xor, hun, hend, hmid]
  rfl

private theorem advance (s : U64) :
    (core.num.U64.wrapping_add s 11400714819323198485#u64).val = (s.val + gamma) % word := by
  rw [core.num.U64.wrapping_add_val_eq, size64]
  rfl

/-- `splitmix::mix` is the first output of a generator started at its input. -/
theorem mix_refines (x : U64) : ∃ r, splitmix.mix x = ok r ∧ r.val = mix x.val := by
  let a := core.num.U64.wrapping_add x 11400714819323198485#u64
  obtain ⟨s, hs, hsn, _⟩ := success (U64.ShiftRight_IScalar_spec a 30#i32 (by decide) (by decide))
  let b := core.num.U64.wrapping_mul (a ^^^ s) 13787848793156543929#u64
  obtain ⟨t, ht, htn, _⟩ := success (U64.ShiftRight_IScalar_spec b 27#i32 (by decide) (by decide))
  let c := core.num.U64.wrapping_mul (b ^^^ t) 10723151780598845931#u64
  obtain ⟨u, hu, hun, _⟩ := success (U64.ShiftRight_IScalar_spec c 31#i32 (by decide) (by decide))
  refine ⟨c ^^^ u, ?_, ?_⟩
  · dsimp only [c, b, a] at hs ht hu ⊢
    simp only [splitmix.mix, lift, bind_ok, hs, ht, hu]
  · rw [finish_val a s b t c u hsn rfl htn rfl hun, mix, output, Nat.one_mul, ← advance]

/-- One step of the stream: the state advances by the gamma and the output is
its finalizer. -/
theorem next_refines (x : U64) :
    ∃ out, seeded_matrix.SplitMix64.next x =
      ok (out, core.num.U64.wrapping_add x 11400714819323198485#u64) ∧
      out.val = finalize ((x.val + gamma) % word) := by
  let a := core.num.U64.wrapping_add x 11400714819323198485#u64
  obtain ⟨s, hs, hsn, _⟩ := success (U64.ShiftRight_IScalar_spec a 30#i32 (by decide) (by decide))
  let b := core.num.U64.wrapping_mul (a ^^^ s) 13787848793156543929#u64
  obtain ⟨t, ht, htn, _⟩ := success (U64.ShiftRight_IScalar_spec b 27#i32 (by decide) (by decide))
  let c := core.num.U64.wrapping_mul (b ^^^ t) 10723151780598845931#u64
  obtain ⟨u, hu, hun, _⟩ := success (U64.ShiftRight_IScalar_spec c 31#i32 (by decide) (by decide))
  refine ⟨c ^^^ u, ?_, ?_⟩
  · dsimp only [c, b, a] at hs ht hu ⊢
    simp only [seeded_matrix.SplitMix64.next, lift, bind_ok, hs, ht, hu]
  · rw [finish_val a s b t c u hsn rfl htn rfl hun, ← advance]

/-- A stream positioned after `i` outputs of a generator started at `seed`. -/
def At (seed i : Nat) (x : U64) : Prop := x.val = (seed + i * gamma) % word

/-- The next output of a positioned stream is output `i + 1`. -/
theorem next_at {seed i : Nat} {x : U64} (h : At seed i x) :
    ∃ out y, seeded_matrix.SplitMix64.next x = ok (out, y) ∧
      out.val = output seed (i + 1) ∧ At seed (i + 1) y := by
  obtain ⟨out, run, val⟩ := next_refines x
  have hy : (x.val + gamma) % word = (seed + (i + 1) * gamma) % word := by
    rw [h, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  refine ⟨out, _, run, ?_, ?_⟩
  · rw [val, hy]
    rfl
  · unfold At
    rw [advance, hy]

/-- A positive bound draws output `i + 1` modulo the bound. -/
theorem below_at {seed i : Nat} {x : U64} (h : At seed i x) (bound : U64) (pos : 0 < bound.val) :
    ∃ out y, seeded_matrix.SplitMix64.below x bound = ok (out, y) ∧
      out.val = draw seed (i + 1) bound.val ∧ At seed (i + 1) y := by
  obtain ⟨out, y, run, val, at'⟩ := next_at h
  obtain ⟨r, hr, rv⟩ := success (U64.rem_spec out (y := bound) (by omega))
  refine ⟨r, y, ?_, ?_, at'⟩
  · simp [seeded_matrix.SplitMix64.below, run, hr]
  · rw [rv, val]
    rfl

/-- A generator started at `v` is positioned after zero outputs. -/
theorem at_start (v : U64) : At v.val 0 v := by
  unfold At
  rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (by unfold word; scalar_tac)]

end SeededProof
