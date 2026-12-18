import Proof.FlowRng.Seed

namespace FlowRngProof

open Aeneas Aeneas.Std Result RustFlowRng
open RustFlowRng.rngs.small
open RustFlowRng.rngs.small.SmallRng.Insts.Rand_coreTryRngNever
open RustFlowRng.rngs.small.SmallRng.Insts.Rand_coreSeedable_rngSeedableRngArrayU832
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private Xoshiro256 Xoshiro256.mk Xoshiro256.seedFromU64 Xoshiro256.nextU64
  Xoshiro256.nextU32 from LeanGuard.Days.EcmpEventLog

/-- All four-word machine states are covered, including the all-zero state. -/
theorem all_states (s : SmallRng) : ∃ r, encode r = s := by
  have len : s.s.val.length = 4 := by simp
  have eq := List.eq_getElem_of_length_eq_four s.s.val len
  let q (i : Nat) (h : i < 4) := UInt64.ofBitVec (s.s.val[i]'(by rwa [len])).bv
  refine ⟨Xoshiro256.mk (q 0 (by decide)) (q 1 (by decide)) (q 2 (by decide)) (q 3 (by decide)), ?_⟩
  cases s with
  | mk a =>
    apply congrArg rngs.xoshiro256plusplus.Xoshiro256PlusPlus.mk
    apply Aeneas.Std.Array.ext
    rw [Aeneas.Std.Array.make_val]
    exact eq.symm

theorem small_seed (x : U64) :
    seed_from_u64 x = ok (encode (Xoshiro256.seedFromU64 x.val)) := by
  simp [seed_from_u64, seeded]

theorem small_u64 (r : Xoshiro256) :
    try_next_u64 (encode r) =
      ok (.Ok (word (Xoshiro256.nextU64 r).1), encode (Xoshiro256.nextU64 r).2) := by
  simp [try_next_u64, next_u64]

theorem small_u32 (r : Xoshiro256) :
    ∃ v, try_next_u32 (encode r) =
      ok (.Ok v, encode (Xoshiro256.nextU32 r).2) ∧ v.val = (Xoshiro256.nextU32 r).1 := by
  obtain ⟨v, run, prop⟩ := next_u32 r
  exact ⟨v, by simp [try_next_u32, run], prop⟩

/-- The caller supplies the widths. The extracted RNG is stepped once at each request. -/
inductive Width where
  | u32
  | u64

def draw (s : SmallRng) : Width → Result (Nat × SmallRng)
  | .u32 => do
    let (v, t) ← try_next_u32 s
    match v with
    | .Ok x => ok (x.val, t)
    | .Err impossible => nomatch impossible
  | .u64 => do
    let (v, t) ← try_next_u64 s
    match v with
    | .Ok x => ok (x.val, t)
    | .Err impossible => nomatch impossible

def expect (r : Xoshiro256) : Width → Nat × Xoshiro256
  | .u32 => Xoshiro256.nextU32 r
  | .u64 => let (v, t) := Xoshiro256.nextU64 r; (v.toNat, t)

def draws (s : SmallRng) : List Width → Result (List Nat × SmallRng)
  | [] => ok ([], s)
  | w :: ws => do
    let (v, t) ← draw s w
    let (vs, z) ← draws t ws
    ok (v :: vs, z)

def expected (r : Xoshiro256) : List Width → List Nat × Xoshiro256
  | [] => ([], r)
  | w :: ws =>
    let (v, t) := expect r w
    let (vs, z) := expected t ws
    (v :: vs, z)

theorem draw_refines (r : Xoshiro256) (w : Width) :
    draw (encode r) w = ok ((expect r w).1, encode (expect r w).2) := by
  cases w with
  | u32 =>
    obtain ⟨_, run, prop⟩ := small_u32 r
    simp [draw, expect, run, prop]
  | u64 =>
    simp [draw, expect, small_u64]
    rfl

theorem draws_refine (r : Xoshiro256) (ws : List Width) :
    draws (encode r) ws = ok ((expected r ws).1, encode (expected r ws).2) := by
  induction ws generalizing r with
  | nil => rfl
  | cons w ws ih => simp [draws, expected, draw_refines, ih]

theorem seeded_draws (x : U64) (ws : List Width) :
    let out := expected (Xoshiro256.seedFromU64 x.val) ws
    (seed_from_u64 x >>= fun s => draws s ws) = ok (out.1, encode out.2) := by
  simp [small_seed, draws_refine]

end FlowRngProof
