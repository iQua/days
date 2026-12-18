import Proof.FlowRng.Zero

namespace FlowRngProof
open Aeneas Aeneas.Std Result RustFlowRng
open RustFlowRng.rngs.small
open RustFlowRng.rngs.xoshiro256plusplus.Xoshiro256PlusPlus.Insts.Rand_coreSeedable_rngSeedableRngArrayU832
open LeanGuard.Days LeanGuard.Days.MechanismEventLog.EcmpLog
open private Xoshiro256 Xoshiro256.mk Xoshiro256.s0 Xoshiro256.s1 Xoshiro256.s2
  Xoshiro256.s3 Xoshiro256.seedFromU64 from LeanGuard.Days.EcmpEventLog


private abbrev Iter := core.slice.iter.IterMut U64
private def zeros := Aeneas.Std.Array.repeat 4#usize 0#u64
private def iter (i : Nat) : Iter := ⟨zeros.to_slice, i⟩
private def put (i : Nat) (v : U64) (r : Iter) : Iter := {r with slice := r.slice.setAtNat i v}

private theorem turnover (i : Nat) (lt : i < 4) (back : Iter → Iter) (x : U64) :
    seed_from_u64_loop (iter i) back x =
      seed_from_u64_loop (iter (i+1)) (fun it => back (put i (EcmpProof.word x) it)) (advance x) := by
  have sh30 (a : U64) : (a >>> 30#i32 : Result U64) = ok ⟨a.bv >>> 30⟩ := rfl
  have sh27 (a : U64) : (a >>> 27#i32 : Result U64) = ok ⟨a.bv >>> 27⟩ := rfl
  have sh31 (a : U64) : (a >>> 31#i32 : Result U64) = ok ⟨a.bv >>> 31⟩ := rfl
  have mix := EcmpProof.run_mix x
  simp [RustEcmp.scenario.compile.mix_seed, lift, sh30, sh27, sh31] at mix
  rw [seed_from_u64_loop.eq_1]
  have len : zeros.to_slice.len.val = 4 := by simp [zeros, Aeneas.Std.Array.to_slice, Slice.len]
  simp [core.slice.iter.IteratorIterMut.next, iter, lift, len, lt, put, advance,
    rngs.xoshiro256plusplus.SeedableRngXoshiro256PlusPlusArrayU832.seed_from_u64.PHI, sh30, sh27, sh31, mix]

private theorem finish (back : Iter → Iter) (x : U64) :
    seed_from_u64_loop (iter 4) back x = ok (back (iter 4)) := by
  rw [seed_from_u64_loop.eq_1]
  have len : zeros.to_slice.len.val = 4 := by simp [zeros, Aeneas.Std.Array.to_slice, Slice.len]
  simp [core.slice.iter.IteratorIterMut.next, iter, len]


private theorem write (a b c d : U64) :
    zeros.from_slice (put 0 a (put 1 b (put 2 c (put 3 d (iter 4))))).slice = (pack a b c d).s := by
  apply Aeneas.Std.Array.ext
  simp [put, iter, zeros, Aeneas.Std.Array.from_slice, Slice.setAtNat, pack, Aeneas.Std.Array.to_slice]

private theorem nonzero (a b c d : U64) (ok' : a ≠ 0#u64 ∨ b ≠ 0#u64) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 (pack a b c d).s zeros =
      ok false := by
  simp [core.array.equality.PartialEqArray.eq, pack, zeros, List.allM]
  simp [UScalar.eq_equiv] at ok'
  split
  · have bne : b.val ≠ 0 := by tauto
    simp [bne]
    rfl
  · rfl

private theorem assembly (x : U64) :
    let a := advance x
    let b := advance a
    let c := advance b
    seed_from_u64 x = ok (pack (EcmpProof.word x) (EcmpProof.word a)
      (EcmpProof.word b) (EcmpProof.word c)) := by
  simp only [seed_from_u64, lift, Aeneas.Std.Array.to_slice_mut, core.slice.Slice.iter_mut,
    bind_ok]
  change (do
    let b ← seed_from_u64_loop (iter 0) (fun v => v) x
    let a := zeros.from_slice b.slice
    let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a zeros
    massert (¬eq)
    ok (⟨a⟩ : SmallRng)) = _
  rw [turnover 0 (by decide), turnover 1 (by decide), turnover 2 (by decide),
    turnover 3 (by decide), finish]
  simp [write, nonzero _ _ _ _ (adjacent x), massert]


private theorem toWord (a : U64) : a = word (UInt64.ofNat a.val) := by
  apply UScalar.eq_imp
  change a.val = a.val % 2 ^ 64
  exact (Nat.mod_eq_of_lt a.bv.isLt).symm

private theorem converted (x : U64) :
    EcmpProof.word x = word (UInt64.ofNat (SplitMix.finish (advance x).val)) := by
  rw [advance_val, ← show SplitMix.mix x.val = SplitMix.finish (SplitMix.wrap (x.val + SplitMix.golden)) from rfl,
    ← EcmpProof.word_val x]
  exact toWord _

/-- Seeding by a u64, including the debug check on the four-word state. -/
theorem seeded (x : U64) :
    seed_from_u64 x = ok (encode (Xoshiro256.seedFromU64 x.val)) := by
  rw [assembly]
  simp only [converted, advance_val, encode, Xoshiro256.seedFromU64]

end FlowRngProof
