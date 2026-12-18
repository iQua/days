import Proof.Pairing.Member

namespace PairingProof

open Aeneas Aeneas.Std Result
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private sampleCanonicalFlowPairs Xoshiro256 calcBoundU32 randomRangeU32 from LeanGuard.Days.EcmpEventLog

abbrev Shuffle := Xoshiro256 × Nats × Nat × Nat × Nat

/-- Name the prefix of LeanGuard's distinct-source loop for use as the
    explicit boundary with the unsigned Rust callback. -/
def shuffleStep (i : Nat) (st : Shuffle) : Except String (ForInStep Shuffle) := do
  let mut r := st.1
  let mut sources := st.2.1
  let mut n := st.2.2.1
  let mut chunk := st.2.2.2.1
  let mut rem := st.2.2.2.2
  let nextN := n + 1
  if rem == 0 then
    let (bound, cnt) := calcBoundU32 nextN
    let (c, r') := randomRangeU32 r bound
    r := r'
    chunk := c
    rem := cnt - 1
  else
    rem := rem - 1
  let idx := if rem == 0 then chunk else chunk % nextN
  if rem != 0 then chunk := chunk / nextN
  n := nextN
  let tmp := sources[i]!
  sources := sources.set! i sources[idx]!
  sources := sources.set! idx tmp
  return .yield (r, sources, n, chunk, rem)

def shufflePrefix (ids : Nats) (rng : Xoshiro256) : Except String Shuffle :=
  forIn [:ids.size] (rng, ids, 0, 0, 1) shuffleStep

def pushPair (v : Nats) (len offset i : Nat) (ps : Pairs) : Except String (ForInStep Pairs) :=
  pure (.yield (ps.push (v[i]!, v[(i + offset) % len]!)))

theorem sampler_split (ids : Nats) (rng : Xoshiro256) (count : Nat)
    (enough : 2 ≤ ids.size) (bounded : ids.size < 2^32) (valid : count ≤ ids.size) :
    sampleCanonicalFlowPairs ids true rng count = (do
      let st ← shufflePrefix ids rng
      let ps ← forIn [:count] #[] (pushPair st.2.1 ids.size (ids.size / 2))
      pure (ps, st.1)) := by
  simp only [sampleCanonicalFlowPairs, Nat.not_lt.mpr enough, Nat.not_le.mpr bounded,
    Nat.not_lt.mpr valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Hand application of the post-shuffle Rust callback at a natural
    member index, checking that the index can be represented. -/
def sampleAt (v : Rack) (off : Usize) (i : Nat) : Result (Nat × Nat) :=
  if h : i < 2 ^ UScalarTy.Usize.numBits then do
    let (p, _) ← sample (v, off) (Usize.ofNatCore i h)
    ok (pair p)
  else fail .integerOverflow

theorem sample_at (v : Rack) (off : Usize) (i : Nat)
    (valid : i < v.val.length) (safe : i + off.val ≤ Usize.max) :
    sampleAt v off i = ok ((hosts v)[i]!, (hosts v)[(i + off.val) % (hosts v).size]!) := by
  have lim : i < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  let j := Usize.ofNatCore i lim
  have eq : j.val = i := by simp [j]
  obtain ⟨a, b, run, value⟩ := shuffled v off j (by rw [eq]; exact valid) (by rw [eq]; exact safe)
  rw [eq] at value
  rw [sampleAt, dite_eq_left lim]
  change (do let (p, _) ← sample (v, off) j; ok (pair p)) = _
  rw [run, ← value]
  erw [bind_tc_ok]
  rfl

theorem sample_fold (v : Rack) (off : Usize) (is : List Nat) (acc : Pairs)
    (good : ∀ i ∈ is, i < v.val.length ∧ i + off.val ≤ Usize.max) :
    ∃ out, is.mapM (sampleAt v off) = ok out ∧
      forIn is acc (pushPair (hosts v) (hosts v).size off.val) = .ok (acc ++ out.toArray) := by
  induction is generalizing acc with
  | nil => exact ⟨[], rfl, by simp; rfl⟩
  | cons i rest ih =>
    obtain ⟨hi, safe⟩ := good i List.mem_cons_self
    let x := ((hosts v)[i]!, (hosts v)[(i + off.val) % (hosts v).size]!)
    obtain ⟨tail, run, ref⟩ := ih (acc.push x) (fun j hj => good j (List.mem_cons_of_mem i hj))
    refine ⟨x :: tail, ?_, ?_⟩
    · rw [List.mapM_cons, sample_at v off i hi safe, run]
      simp only [bind_tc_ok]
      rfl
    · rw [List.forIn_cons]
      change forIn rest (acc.push x) (pushPair (hosts v) (hosts v).size off.val) = _
      rw [ref]
      simp

private theorem shuffle_step (i : Nat) (st : Shuffle) :
    ∃ next, shuffleStep i st = .ok (.yield next) ∧ next.2.1.size = st.2.1.size := by
  simp only [shuffleStep]
  split_ifs <;> exact ⟨_, rfl, by simp⟩

private theorem shuffle_size (is : List Nat) (st : Shuffle) :
    ∃ next, forIn is st shuffleStep = .ok next ∧ next.2.1.size = st.2.1.size := by
  induction is generalizing st with
  | nil => exact ⟨st, rfl, rfl⟩
  | cons i is ih =>
    obtain ⟨mid, step, size⟩ := shuffle_step i st
    obtain ⟨next, rest, same⟩ := ih mid
    refine ⟨next, ?_, same.trans size⟩
    rw [List.forIn_cons, step]
    exact rest

theorem shuffle_total (ids : Nats) (rng : Xoshiro256) :
    ∃ next, shufflePrefix ids rng = .ok next ∧ next.2.1.size = ids.size := by
  rw [shufflePrefix, Std.Legacy.Range.forIn_eq_forIn_range']
  exact shuffle_size _ _

/-- For an arbitrary LeanGuard random stream, use the actual shuffled
    array as input. The Rust RNG and shuffle are outside this theorem. -/
theorem sample_refines (ids : Nats) (rng : Xoshiro256) (count : Nat) (v : Rack) (off : Usize)
    (enough : 2 ≤ ids.size) (bounded : ids.size < 2^32) (valid : count ≤ ids.size)
    (half : off.val = ids.size / 2) (safe : count + off.val ≤ Usize.max + 1)
    (aligned : ∀ st, shufflePrefix ids rng = .ok st → st.2.1 = hosts v) :
    ∃ out st, shufflePrefix ids rng = .ok st ∧ (List.range count).mapM (sampleAt v off) = ok out ∧
      sampleCanonicalFlowPairs ids true rng count = .ok (out.toArray, st.1) := by
  obtain ⟨st, run, size⟩ := shuffle_total ids rng
  have shuffledHosts := aligned st run
  rw [shuffledHosts] at size
  have len : v.val.length = ids.size := by simpa [hosts] using size
  have good (i : Nat) (mem : i ∈ List.range count) :
      i < v.val.length ∧ i + off.val ≤ Usize.max := by
    rw [List.mem_range] at mem
    omega
  obtain ⟨out, pairs, replay⟩ := sample_fold v off (List.range count) #[] good
  refine ⟨out, st, run, pairs, ?_⟩
  rw [sampler_split ids rng count enough bounded valid, run]
  simp only [Bind.bind, Except.bind, shuffledHosts, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  rw [size, half] at replay
  rw [replay]
  simp
  rfl

/-- On a 64-bit target the checker's u32 bound makes addition safe for
    every requested member. The division immediately before the callback
    at build.rs:274 is hand-composed from Aeneas's usize primitive. -/
theorem sample_wide (ids : Nats) (rng : Xoshiro256) (count : Nat) (v : Rack)
    (wide : 2^33 ≤ Usize.max + 1)
    (enough : 2 ≤ ids.size) (bounded : ids.size < 2^32) (valid : count ≤ ids.size)
    (aligned : ∀ st, shufflePrefix ids rng = .ok st → st.2.1 = hosts v) :
    ∃ off out st, v.len / 2#usize = ok off ∧ shufflePrefix ids rng = .ok st ∧
      (List.range count).mapM (sampleAt v off) = ok out ∧
      sampleCanonicalFlowPairs ids true rng count = .ok (out.toArray, st.1) := by
  obtain ⟨st, run, size⟩ := shuffle_total ids rng
  rw [aligned st run] at size
  have len : v.len.val = ids.size := by simpa [hosts] using size
  obtain ⟨off, div, half⟩ := Protocols.success (Usize.div_spec v.len (y := 2#usize) (by decide))
  rw [len, show (2#usize).val = 2 from rfl] at half
  obtain ⟨out, next, proof⟩ :=
    sample_refines ids rng count v off enough bounded valid half (by omega) aligned
  exact ⟨off, out, next, div, proof⟩

end PairingProof
