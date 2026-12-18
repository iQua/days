import Proof.FlowRange.Result

namespace FlowRangeProof
open Aeneas Aeneas.Std Result Protocols RustFlowRange FlowRngProof
open RustFlowRng.rngs.small
open RustFlowRange.distr.uniform.int.UniformIntU32.Insts.RandDistrUniformUniformSamplerU32
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private Xoshiro256 Xoshiro256.seedFromU64 randomRangeU32 sampleCanonicalFlowPairs
  from LeanGuard.Days.EcmpEventLog
open RustFlowRng.rngs.small.SmallRng.Insts.Rand_coreSeedable_rngSeedableRngArrayU832

/-- Bridge from a natural count to the extracted inclusive range. -/
def below (s : SmallRng) (b : Nat) : Result (Nat × SmallRng) :=
  if b = 0 then fail .panic
  else if h : b - 1 < 2 ^ UScalarTy.U32.numBits then do
    let (y, t) ← sample_single_inclusive generator borrow borrow 0#u32 (U32.ofNatCore (b-1) h) s
    match y with
    | .Ok x => ok (x.val, t)
    | .Err _ => fail .panic
  else fail .integerOverflow

theorem below_eq (r : Xoshiro256) (b : Nat) (lo : 0 < b) (limit : b ≤ 2 ^ 32) :
    below (encode r) b = ok ((randomRangeU32 r b).1, encode (randomRangeU32 r b).2) := by
  have fit : b - 1 < 2 ^ UScalarTy.U32.numBits := by rw [UScalarTy.U32_numBits_eq]; omega
  obtain ⟨u, y, size, run, val, _⟩ := FlowRangeProof.range r b lo limit
  have eq : U32.ofNatCore (b-1) fit = u := by rw [UScalar.eq_equiv]; simp; omega
  simp only [below, lo.ne', ite_false, dite_eq_left fit, eq, run, bind_ok, Aeneas.Std.uncurry, val]

abbrev Pairs := _root_.Array (Nat × Nat)

/-- Compose the two inclusive draws of Floyd's two-element case.
    The loop, collision replacement and array operations are by hand. -/
def pairs (ids : _root_.Array Nat) (s : SmallRng) (acc : Pairs) :
    List Nat → Result (Pairs × SmallRng)
  | [] => ok (acc, s)
  | _ :: is => do
    let (a, s) ← below s (ids.size - 1)
    let (b, s) ← below s ids.size
    let src := if a == b then ids.size - 1 else a
    pairs ids s (acc.push (ids[src]!, ids[b]!)) is

def pairStep (ids : _root_.Array Nat) (_ : Nat) (st : Xoshiro256 × Pairs) :
    Except String (ForInStep (Xoshiro256 × Pairs)) :=
  let (a, r) := randomRangeU32 st.1 (ids.size - 1)
  let (b, r) := randomRangeU32 r ids.size
  let src := if a == b then ids.size - 1 else a
  pure (.yield (r, st.2.push (ids[src]!, ids[b]!)))

theorem valid_indices (r : Xoshiro256) (len : Nat) (lo : 2 ≤ len) (hi : len < 2 ^ 32) :
    let (a, t) := randomRangeU32 r (len - 1)
    let (b, _) := randomRangeU32 t len
    let src := if a == b then len - 1 else a
    src < len ∧ b < len ∧ src ≠ b := by
  have ha := in_range r (len - 1) (by omega) (by omega)
  have hb := in_range (randomRangeU32 r (len - 1)).2 len (by omega) hi.le
  simp only [beq_iff_eq]
  split <;> omega

theorem loop_pairs (ids : _root_.Array Nat) (r : Xoshiro256) (acc : Pairs) (is : List Nat)
    (lo : 2 ≤ ids.size) (hi : ids.size < 2 ^ 32) :
    ∃ out t, pairs ids (encode r) acc is = ok (out, encode t) ∧
      forIn is (r, acc) (pairStep ids) = .ok (t, out) ∧
      out.size = acc.size + is.length := by
  induction is generalizing r acc with
  | nil => exact ⟨acc, r, rfl, rfl, rfl⟩
  | cons i is ih =>
    let a := randomRangeU32 r (ids.size - 1)
    let b := randomRangeU32 a.2 ids.size
    let src := if a.1 == b.1 then ids.size - 1 else a.1
    let next := acc.push (ids[src]!, ids[b.1]!)
    obtain ⟨out, t, run, ref, len⟩ := ih b.2 next
    refine ⟨out, t, ?_, ?_, ?_⟩
    · simp only [pairs, below_eq r (ids.size - 1) (by omega) (by omega), bind_ok, Aeneas.Std.uncurry,
        below_eq (randomRangeU32 r (ids.size - 1)).2 ids.size (by omega) hi.le]
      exact run
    · rw [List.forIn_cons]
      exact ref
    · simp [next] at len
      simp only [List.length_cons]
      omega

/-- For a fixed host order the hand-composed sampler agrees with the
    actual non-distinct-source checker for every count and initial state. -/
theorem repeated_pairs (ids : _root_.Array Nat) (r : Xoshiro256) (count : Nat)
    (lo : 2 ≤ ids.size) (hi : ids.size < 2 ^ 32) :
    ∃ out t, pairs ids (encode r) #[] (List.range count) = ok (out, encode t) ∧
      sampleCanonicalFlowPairs ids false r count = .ok (out, t) ∧ out.size = count := by
  obtain ⟨out, t, run, ref, len⟩ := loop_pairs ids r #[] (List.range count) lo hi
  refine ⟨out, t, run, ?_, by simpa using len⟩
  have split : sampleCanonicalFlowPairs ids false r count = (do
      let (last, ps) ← forIn [:count] (r, #[]) (pairStep ids)
      pure (ps, last)) := by
    simp only [sampleCanonicalFlowPairs, Nat.not_lt.mpr lo, Nat.not_le.mpr hi,
      Bool.not_false, ↓reduceIte]
    rfl
  rw [split]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', ref]
  rfl

theorem seeded_pairs (ids : _root_.Array Nat) (seed : U64) (count : Nat)
    (lo : 2 ≤ ids.size) (hi : ids.size < 2 ^ 32) :
    ∃ out t, (seed_from_u64 seed >>= fun s => pairs ids s #[] (List.range count)) =
        ok (out, encode t) ∧
      sampleCanonicalFlowPairs ids false (Xoshiro256.seedFromU64 seed.val) count = .ok (out, t) ∧
      out.size = count := by
  obtain ⟨out, t, run, ref, len⟩ :=
    repeated_pairs ids (Xoshiro256.seedFromU64 seed.val) count lo hi
  exact ⟨out, t, by simp [small_seed, run], ref, len⟩

end FlowRangeProof
