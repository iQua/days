import Proof.Seeded.Lowering

/-! CI lowers `tests/fixtures/seeded_witness.toml`, a fresh Zipf(1) all-to-all with three
distinct choices among eight experts on four ranks, and compares the image's matrix,
receipts and stages with this instance. The theorems apply to these inputs. -/

namespace SeededWitness

open Aeneas Aeneas.Std Result SeededSpec SeededProof RustSeeded

structure Capture where
  seed : Nat
  matrix : Nat
  group : Nat
  transpose : Bool
  experts : Nat
  topk : Nat
  tokens : Nat
  bytesPerCopy : Nat
  zipf : Bool
  ranks : Nat
  bytes : List Nat
  received : List Nat
  stages : List (List Nat)
  deriving Repr, DecidableEq

def captured : Capture where
  seed := 11
  matrix := 3
  group := 1
  transpose := false
  experts := 8
  topk := 3
  tokens := 2
  bytesPerCopy := 2
  zipf := true
  ranks := 4
  bytes := [0, 6, 0, 2, 6, 0, 4, 0, 2, 6, 0, 0, 4, 4, 2, 0]
  received := [8, 9, 5, 2]
  stages := [[0, 1, 1, 6], [0, 3, 3, 2], [1, 1, 2, 4], [1, 3, 0, 6], [2, 2, 0, 2], [2, 3, 1, 6],
    [3, 1, 0, 4], [3, 2, 1, 4], [3, 3, 2, 2]]

/-- The shipped parameters of the captured collective. -/
def shipped : seeded_matrix.SeededAllToAll where
  seed := 11#u64
  matrix := 3#u64
  group := 1#u64
  transpose := false
  experts := 8#u64
  topk := 3#u64
  tokens := 2#u64
  bytes_per_copy := 2#u64
  skew := .Zipf1

/-- The dimensions decide the platform limit's effect, so a small matrix is the same on every
platform. -/
theorem dispatch_index (p : Params) (n i j : Nat) (hi : n ≤ i ∧ p.experts ≤ i ∧ n * n ≤ i)
    (hj : n ≤ j ∧ p.experts ≤ j ∧ n * n ≤ j) : dispatch i p n = dispatch j p n := by
  unfold dispatch
  simp [Nat.not_lt.mpr hi.1, Nat.not_lt.mpr hi.2.1, Nat.not_lt.mpr hi.2.2, Nat.not_lt.mpr hj.1,
    Nat.not_lt.mpr hj.2.1, Nat.not_lt.mpr hj.2.2]

theorem usize_ge : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]

theorem small (p : Params) (hp : p = params shipped) :
    dispatch Usize.max p 4 = dispatch (2 ^ 64 - 1) p 4 := by
  subst hp
  have := usize_ge
  have e : (params shipped).experts = 8 := rfl
  exact dispatch_index _ 4 _ _ ⟨by omega, by rw [e]; omega, by omega⟩
    ⟨by omega, by rw [e]; omega, by omega⟩

/-- A reservation model in which every reservation succeeds. -/
def heap : seeded_matrix.Reserve Unit where
  words := fun _ _ => ok (.Ok (alloc.vec.Vec.new U64))
  intervals := fun _ _ => ok (.Ok (alloc.vec.Vec.new (U64 × U64)))

theorem heap_unbounded : Unbounded heap () :=
  ⟨fun _ => ⟨_, rfl, by simp⟩, fun _ => ⟨_, rfl, by simp⟩⟩

/-- Everything the row's theorems say about the captured collective: the shipped admission,
both projections with every reservation succeeding, and the compiler's stages over the shipped
matrix. -/
def Realized (c : Capture) : Prop :=
  params shipped = ⟨c.seed, c.matrix, c.group, c.transpose, c.experts, c.topk, c.tokens,
    c.bytesPerCopy, if c.zipf then .zipf1 else .uniform⟩ ∧ c.ranks = 4 ∧
  seeded_matrix.SeededAllToAll.admission shipped 4#u64 12#u64 = ok (.Ok ()) ∧
  c.tokens * c.topk * c.bytesPerCopy = 12 ∧
  bytes Usize.max (params shipped) c.ranks = some c.bytes ∧
  received Usize.max (params shipped) c.ranks = some c.received ∧
  c.stages = ((List.range c.ranks).flatMap fun r => sends c.bytes c.ranks r).map
    (fun (a, s, t, b) => [a, s, t, b]) ∧
  (∃ w, seeded_matrix.SeededAllToAll.received_copies_in heap shipped 4#u64 () = ok (.Ok w) ∧
    vals w.val = c.received) ∧
  ∃ v, seeded_matrix.SeededAllToAll.bytes_in heap shipped 4#u64 () = ok (.Ok v) ∧
    vals v.val = c.bytes ∧
    (∃ k, RustEndpoints.scenario.compile.all_to_all.count v.slice 4#u32 = ok k ∧
      k.val = c.stages.length) ∧
    ∀ {S E : Type} (St : RustEndpoints.scenario.compile.all_to_all.Stages S E) (rank : U32),
      rank.val < 4 →
      ∃ xs, AllToAllProof.proj xs = sends c.bytes 4 rank.val ∧
        ∀ s, RustEndpoints.scenario.compile.all_to_all.sends St v.slice 4#u32 rank s =
          (do let p ← AllToAllProof.run St s xs; ok (AllToAllProof.flag (!xs.isEmpty) p))

set_option maxRecDepth 100000 in
theorem spec_bytes : bytes (2 ^ 64 - 1) (params shipped) 4 = some captured.bytes := by decide

set_option maxRecDepth 100000 in
theorem spec_received : received (2 ^ 64 - 1) (params shipped) 4 = some captured.received := by
  decide

theorem applies : Realized captured := by
  have hb : bytes Usize.max (params shipped) 4 = some captured.bytes := by
    rw [bytes, small _ rfl]; exact spec_bytes
  have hr : received Usize.max (params shipped) 4 = some captured.received := by
    rw [received_eq, small _ rfl]; exact spec_received
  have four : (4#u64 : U64).val = 4 := rfl
  -- Admission.
  obtain ⟨adm, hadm, hadmv⟩ := admission_refines shipped 4#u64 12#u64
  have hadm' : adm = .Ok () := by
    rw [show SeededSpec.admission (params shipped) (4#u64 : U64).val (12#u64 : U64).val = none by
      decide] at hadmv
    cases adm with
    | Ok u => cases u; rfl
    | Err e => cases e <;> simp [refusal] at hadmv
  -- Receipts.
  obtain ⟨wres, wrun, -, wexact⟩ := received_refines heap () heap_unbounded.reserves shipped 4#u64
  have we := wexact heap_unbounded
  rw [four, hr] at we
  obtain ⟨w, rfl, hw⟩ : ∃ w, wres = .Ok w ∧ vals w.val = captured.received := by
    cases wres with
    | Ok w => exact ⟨w, rfl, we⟩
    | Err _ => exact absurd we (by simp [Exact])
  -- Wire bytes and the compiler's stages over them.
  obtain ⟨bres, brun, -, bexact⟩ := bytes_refines heap () heap_unbounded.reserves shipped 4#u64
  have be := bexact heap_unbounded
  rw [four, hb] at be
  obtain ⟨v, rfl, hv⟩ : ∃ v, bres = .Ok v ∧ vals v.val = captured.bytes := by
    cases bres with
    | Ok v => exact ⟨v, rfl, be⟩
    | Err _ => exact absurd be (by simp [Exact])
  refine ⟨rfl, rfl, by rw [hadm, hadm'], rfl, hb, hr, by decide, ⟨w, wrun, hw⟩, v, brun, hv, ?_⟩
  obtain ⟨P, hP, hvP, ⟨k, hk, hkv⟩, walk⟩ :=
    lowered_stages (S := Unit) (E := Unit) heap () heap_unbounded.reserves shipped 4#u64 v brun
      4#u32 rfl (by decide)
  rw [four, hb, Option.some.injEq] at hP
  subst hP
  refine ⟨⟨k, hk, by rw [hkv]; decide⟩, ?_⟩
  intro S E St rank hrank
  obtain ⟨P', hP', hvP', -, walk'⟩ :=
    lowered_stages (S := S) (E := E) heap () heap_unbounded.reserves shipped 4#u64 v brun
      4#u32 rfl (by decide)
  rw [four, hb, Option.some.injEq] at hP'
  subst hP'
  exact walk' St rank hrank

end SeededWitness
