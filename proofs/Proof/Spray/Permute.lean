import Proof.Spray.Hash

/-!
# Seeded affine permutation, epoch cache, and oblivious spraying refinements

Proves `epoch_params`, `permute_in_epoch`, `permute`, `cached_epoch_params`,
`cached_permute`, `select_random`, `select_permute`, and `select_ecmp` in
`RustTime.spray` refine `SpraySpec`, and that the runtime epoch cache preserves
stateless equivalence across calls.
-/

namespace SprayProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.spray SpraySpec

theorem u32_to_u64_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := x.hBounds
  simp only [UScalarTy.U32_numBits_eq, UScalarTy.U64_numBits_eq] at hx ⊢
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_to_u32_val {x : U64} (hx : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt hx

/-- `spray::epoch_params` refines `SpraySpec.epochParams`. -/
theorem epoch_params_refines (seed key : U64) (domain : U32) (epoch : U64) :
    ∃ b desc, spray.epoch_params seed key domain epoch = ok (b, desc) ∧
      (b.val, desc) = epochParams seed.val key.val domain.val epoch.val ∧
      (1 ≤ domain.val → b.val < domain.val) := by
  unfold spray.epoch_params epochParams
  by_cases hd : domain.val ≤ 1
  · have hle : domain <= 1#u32 := by scalar_tac
    simp only [hle, hd, ↓reduceIte]
    exact ⟨0#u32, false, rfl, rfl, fun h => by simp; omega⟩
  · have hgt : ¬ domain <= 1#u32 := by scalar_tac
    simp only [hgt, hd, ↓reduceIte]
    obtain ⟨h1, hh1, hv1⟩ := hash2_refines seed TAG_OFFSET key epoch
    obtain ⟨h2, hh2, hv2⟩ := hash2_refines seed TAG_STRIDE key epoch
    have hd_ne : (UScalar.cast .U64 domain).val ≠ 0 := by rw [u32_to_u64_val]; omega
    obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec h1 (y := UScalar.cast .U64 domain) hd_ne)
    have hrem_lt : rem.val < domain.val := by
      rw [vrem, u32_to_u64_val]; exact Nat.mod_lt _ (by omega)
    have hrem_u32 : rem.val < 2 ^ 32 := by
      have := domain.hBounds; simp only [UScalarTy.U32_numBits_eq] at this; omega
    let b := UScalar.cast .U32 rem
    let desc := (h2 &&& 1#u64) != 0#u64
    refine ⟨b, desc, ?_, ?_, fun _ => by rw [show b.val = rem.val from u64_to_u32_val hrem_u32]; exact hrem_lt⟩
    · simp only [lift, bind_ok, hh1, hrem, hh2, b, desc]
    · have hb : b.val = hashWords seed.val tagOffset [key.val, epoch.val] % domain.val := by
        rw [show b.val = rem.val from u64_to_u32_val hrem_u32, vrem, u32_to_u64_val, hv1,
          tag_offset_val]
      have hdesc : desc = decide ((hashWords seed.val tagStride [key.val, epoch.val] &&& 1) ≠ 0) := by
        dsimp only [desc]
        have hand : (h2 &&& 1#u64).val = h2.val &&& 1 := by
          rw [UScalar.val_and]; rfl
        have hne : ((h2 &&& 1#u64) != 0#u64) = decide ((h2 &&& 1#u64).val ≠ 0) := by
          cases heq : (h2 &&& 1#u64 == 0#u64)
          · simp only [bne, heq, Bool.not_false]
            symm; rw [decide_eq_true_eq]
            intro hz
            have h0 : (h2 &&& 1#u64) = 0#u64 := (UScalar.eq_equiv _ _).mpr hz
            simp [h0] at heq
          · simp only [bne, heq, Bool.not_true]
            have h0 : (h2 &&& 1#u64) = 0#u64 := beq_iff_eq.mp heq
            simp [h0]
        rw [hne, hand, hv2, tag_stride_val]
      rw [hb, hdesc]

/-- `spray::permute_in_epoch` refines `SpraySpec.permuteInEpoch`. -/
theorem permute_in_epoch_refines (domain offset : U32) (desc : Bool) (i : U32)
    (hd : 1 ≤ domain.val) (hb : offset.val < domain.val) (hi : i.val < domain.val) :
    ∃ r, spray.permute_in_epoch domain offset desc i = ok r ∧
      r.val = permuteInEpoch domain.val offset.val desc i.val := by
  rw [permuteInEpoch_branch_eq hd hb hi]
  unfold spray.permute_in_epoch
  by_cases hd1 : domain.val ≤ 1
  · have hle : domain <= 1#u32 := by scalar_tac
    simp only [hle, hd1, ↓reduceIte]
    exact ⟨0#u32, rfl, rfl⟩
  · have hgt : ¬ domain <= 1#u32 := by scalar_tac
    simp only [hgt, hd1, ↓reduceIte]
    cases desc
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      obtain ⟨gap, hgap, vgap, _⟩ := success (U32.sub_spec (x := domain) (y := i) (by scalar_tac))
      simp only [hgap, bind_ok]
      by_cases hlt : offset.val < domain.val - i.val
      · have hlt' : offset < gap := by scalar_tac
        obtain ⟨sum, hsum, vsum⟩ := success (U32.add_spec (x := offset) (y := i) (by
          have := domain.hBounds; simp only [UScalarTy.U32_numBits_eq] at this; rw [U32.max_eq]; omega))
        refine ⟨sum, ?_, ?_⟩
        · simp only [hlt', ↓reduceIte, hsum]
        · simp only [hlt, ↓reduceIte]; exact vsum
      · have hge' : ¬ offset < gap := by scalar_tac
        obtain ⟨diff, hdiff, vdiff, _⟩ := success (U32.sub_spec (x := offset) (y := gap) (by scalar_tac))
        refine ⟨diff, ?_, ?_⟩
        · simp only [hge', ↓reduceIte, hdiff]
        · simp only [hlt, ↓reduceIte]; rw [vdiff, vgap]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : i.val ≤ offset.val
      · have hle' : i <= offset := by scalar_tac
        obtain ⟨d1, hd1', vd1, _⟩ := success (U32.sub_spec (x := offset) (y := i) (by scalar_tac))
        refine ⟨d1, ?_, ?_⟩
        · simp only [hle', ↓reduceIte, hd1']
        · simp only [hle, ↓reduceIte]; exact vd1
      · have hgt' : ¬ i <= offset := by scalar_tac
        obtain ⟨d1, hd1', vd1, _⟩ := success (U32.sub_spec (x := i) (y := offset) (by scalar_tac))
        obtain ⟨d2, hd2', vd2, _⟩ := success (U32.sub_spec (x := domain) (y := d1) (by scalar_tac))
        refine ⟨d2, ?_, ?_⟩
        · simp only [hgt', ↓reduceIte, hd1', bind_ok, hd2']
        · simp only [hle, ↓reduceIte]; rw [vd2, vd1]

/-- `spray::permute` refines `SpraySpec.permute`. -/
theorem permute_refines (seed key : U64) (domain : U32) (j : U64) (hd : 1 ≤ domain.val) :
    ∃ r, spray.permute seed key domain j = ok r ∧
      r.val = SpraySpec.permute seed.val key.val domain.val j.val := by
  unfold spray.permute SpraySpec.permute
  by_cases hd1 : domain.val ≤ 1
  · have hle : domain <= 1#u32 := by scalar_tac
    simp only [hle, hd1, ↓reduceIte]
    exact ⟨0#u32, rfl, rfl⟩
  · have hgt : ¬ domain <= 1#u32 := by scalar_tac
    simp only [hgt, hd1, ↓reduceIte]
    have hd_ne : (UScalar.cast .U64 domain).val ≠ 0 := by rw [u32_to_u64_val]; omega
    obtain ⟨ep, hep, vep⟩ := success (U64.div_spec j (y := UScalar.cast .U64 domain) hd_ne)
    obtain ⟨im, him, vim⟩ := success (U64.rem_spec j (y := UScalar.cast .U64 domain) hd_ne)
    have him_lt : im.val < domain.val := by
      rw [vim, u32_to_u64_val]; exact Nat.mod_lt _ (by omega)
    have him_u32 : im.val < 2 ^ 32 := by
      have := domain.hBounds; simp only [UScalarTy.U32_numBits_eq] at this; omega
    obtain ⟨b, desc, hparams, hpeq, hblt⟩ := epoch_params_refines seed key domain ep
    obtain ⟨r, hr, vr⟩ := permute_in_epoch_refines domain b desc (UScalar.cast .U32 im)
      hd (hblt hd) (by rw [u64_to_u32_val him_u32]; exact him_lt)
    refine ⟨r, ?_, ?_⟩
    · simp only [lift, bind_ok, hep, him, hparams]; exact hr
    · rw [vr, u64_to_u32_val him_u32, vim, u32_to_u64_val]
      rw [vep, u32_to_u64_val] at hpeq
      have hb' : b.val = (epochParams seed.val key.val domain.val (j.val / domain.val)).1 :=
        congrArg Prod.fst hpeq
      have hdesc' : desc = (epochParams seed.val key.val domain.val (j.val / domain.val)).2 :=
        congrArg Prod.snd hpeq
      rw [hb', hdesc']

/-- Runtime epoch cache invariant: whenever `cache.valid = true`, its cached `(offset, desc)`
equals `SpraySpec.epochParams` for `cache.epoch` and `offset < domain`. -/
def CacheValid (seed key domain : Nat) (cache : SprayEpochCache) : Prop :=
  cache.valid = true →
    (cache.offset.val, cache.desc) = epochParams seed key domain cache.epoch.val ∧
    (1 ≤ domain → cache.offset.val < domain)

theorem cacheValid_init (seed key domain : Nat) :
    CacheValid seed key domain { epoch := 0#u64, offset := 0#u32, desc := false, valid := false } := by
  intro h; simp at h

/-- `spray::cached_epoch_params` returns exact `SpraySpec.epochParams` and preserves `CacheValid`. -/
theorem cached_epoch_params_refines (seed key : U64) (domain : U32) (epoch : U64)
    (cache : SprayEpochCache) (hcv : CacheValid seed.val key.val domain.val cache) :
    ∃ b desc cache',
      spray.cached_epoch_params seed key domain epoch cache = ok ((b, desc), cache') ∧
      (b.val, desc) = epochParams seed.val key.val domain.val epoch.val ∧
      (1 ≤ domain.val → b.val < domain.val) ∧
      CacheValid seed.val key.val domain.val cache' := by
  unfold spray.cached_epoch_params
  by_cases hd1 : domain.val ≤ 1
  · have hle : domain <= 1#u32 := by scalar_tac
    simp only [hle, ↓reduceIte]
    exact ⟨0#u32, false, cache, rfl, by unfold epochParams; simp [hd1], fun h => by simp; omega, hcv⟩
  · have hgt : ¬ domain <= 1#u32 := by scalar_tac
    simp only [hgt, ↓reduceIte]
    cases hv : cache.valid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b, desc, hp, hpeq, hblt⟩ := epoch_params_refines seed key domain epoch
      refine ⟨b, desc, { epoch := epoch, offset := b, desc := desc, valid := true },
        by simp only [hp, bind_ok]; rfl, hpeq, hblt, ?_⟩
      intro _; exact ⟨hpeq, hblt⟩
    · simp only [↓reduceIte]
      by_cases heq : cache.epoch = epoch
      · simp only [heq, ↓reduceIte]
        obtain ⟨hpeq, hblt⟩ := hcv hv
        rw [heq] at hpeq
        exact ⟨cache.offset, cache.desc, cache, rfl, hpeq, hblt, hcv⟩
      · simp only [heq, ↓reduceIte]
        obtain ⟨b, desc, hp, hpeq, hblt⟩ := epoch_params_refines seed key domain epoch
        refine ⟨b, desc, { epoch := epoch, offset := b, desc := desc, valid := true },
          by simp only [hp, bind_ok]; rfl, hpeq, hblt, ?_⟩
        intro _; exact ⟨hpeq, hblt⟩

/-- `spray::cached_permute` matches stateless `SpraySpec.permute` and preserves `CacheValid`. -/
theorem cached_permute_refines (seed key : U64) (domain : U32) (j : U64)
    (cache : SprayEpochCache) (hd : 1 ≤ domain.val)
    (hcv : CacheValid seed.val key.val domain.val cache) :
    ∃ r cache',
      spray.cached_permute seed key domain j cache = ok (r, cache') ∧
      r.val = SpraySpec.permute seed.val key.val domain.val j.val ∧
      CacheValid seed.val key.val domain.val cache' := by
  unfold spray.cached_permute SpraySpec.permute
  by_cases hd1 : domain.val ≤ 1
  · have hle : domain <= 1#u32 := by scalar_tac
    simp only [hle, hd1, ↓reduceIte]
    exact ⟨0#u32, cache, rfl, rfl, hcv⟩
  · have hgt : ¬ domain <= 1#u32 := by scalar_tac
    simp only [hgt, hd1, ↓reduceIte]
    have hd_ne : (UScalar.cast .U64 domain).val ≠ 0 := by rw [u32_to_u64_val]; omega
    obtain ⟨ep, hep, vep⟩ := success (U64.div_spec j (y := UScalar.cast .U64 domain) hd_ne)
    obtain ⟨im, him, vim⟩ := success (U64.rem_spec j (y := UScalar.cast .U64 domain) hd_ne)
    have him_lt : im.val < domain.val := by
      rw [vim, u32_to_u64_val]; exact Nat.mod_lt _ (by omega)
    have him_u32 : im.val < 2 ^ 32 := by
      have := domain.hBounds; simp only [UScalarTy.U32_numBits_eq] at this; omega
    obtain ⟨b, desc, cache', hcp, hpeq, hblt, hcv'⟩ :=
      cached_epoch_params_refines seed key domain ep cache hcv
    obtain ⟨r, hr, vr⟩ := permute_in_epoch_refines domain b desc (UScalar.cast .U32 im)
      hd (hblt hd) (by rw [u64_to_u32_val him_u32]; exact him_lt)
    refine ⟨r, cache', ?_, ?_, hcv'⟩
    · simp only [lift, bind_ok, hep, him, hcp]
      change (do let i2 ← permute_in_epoch domain b desc (UScalar.cast .U32 im); ok (i2, cache')) = ok (r, cache')
      simp only [hr, bind_ok]
    · rw [vr, u64_to_u32_val him_u32, vim, u32_to_u64_val]
      rw [vep, u32_to_u64_val] at hpeq
      have hb' : b.val = (epochParams seed.val key.val domain.val (j.val / domain.val)).1 :=
        congrArg Prod.fst hpeq
      have hdesc' : desc = (epochParams seed.val key.val domain.val (j.val / domain.val)).2 :=
        congrArg Prod.snd hpeq
      rw [hb', hdesc']

theorem checked_add_u64_spec (x y : U64) :
    (x.val + y.val < SeededSpec.word →
      ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val) ∧
    (SeededSpec.word ≤ x.val + y.val → U64.checked_add x y = none) := by
  have hmax : U64.max + 1 = SeededSpec.word := by rw [U64.max_eq]; rfl
  have hspec := U64.checked_add_bv_spec x y
  constructor
  · intro hlt
    cases hca : U64.checked_add x y with
    | none => simp only [hca] at hspec; omega
    | some z =>
      simp only [hca] at hspec
      exact ⟨z, rfl, hspec.2.1⟩
  · intro hge
    cases hca : U64.checked_add x y with
    | none => rfl
    | some z => simp only [hca] at hspec; omega

/-- `spray::select_random` refines `SpraySpec.selectRandom`. -/
theorem select_random_refines (seed key : U64) (m : U32) (j : U64) :
    ∃ res, spray.select_random seed key m j = ok res ∧
      res.map (fun p => (p.1.val, p.2.val)) = selectRandom seed.val key.val m.val j.val := by
  unfold spray.select_random selectRandom
  by_cases hm0 : m.val = 0
  · have hm0' : m = 0#u32 := (UScalar.eq_equiv _ _).mpr hm0
    subst hm0'
    simp only [↓reduceIte]
    exact ⟨none, rfl, rfl⟩
  · have hm0' : m ≠ 0#u32 := fun h => hm0 (congrArg UScalar.val h)
    simp only [hm0', ↓reduceIte]
    by_cases hovf : SeededSpec.word ≤ j.val + 1
    · have hnone := (checked_add_u64_spec j 1#u64).2 hovf
      have hbad : (decide (m.val = 0) || decide (j.val + 1 ≥ SeededSpec.word)) = true := by
        simp [hovf]
      simp only [lift, bind_ok, hnone, hbad, ↓reduceIte]
      exact ⟨none, rfl, rfl⟩
    · have hlt : j.val + 1 < SeededSpec.word := by omega
      obtain ⟨nj, hnj, vnj⟩ := (checked_add_u64_spec j 1#u64).1 hlt
      have hgood : (decide (m.val = 0) || decide (j.val + 1 ≥ SeededSpec.word)) = false := by
        simp [hm0, Nat.not_le.mpr hlt]
      simp only [lift, bind_ok, hnj, hgood, Bool.false_eq_true, ↓reduceIte]
      by_cases hm1 : m.val = 1
      · have hm1' : m = 1#u32 := (UScalar.eq_equiv _ _).mpr hm1
        subst hm1'
        simp only [↓reduceIte]
        exact ⟨some (0#u32, nj), rfl, by simp [vnj]⟩
      · have hm1' : m ≠ 1#u32 := fun h => hm1 (congrArg UScalar.val h)
        simp only [hm1, hm1', ↓reduceIte]
        obtain ⟨h, hh, vh⟩ := hash2_refines seed TAG_RANDOM key j
        have hm_ne : (UScalar.cast .U64 m).val ≠ 0 := by rw [u32_to_u64_val]; omega
        obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec h (y := UScalar.cast .U64 m) hm_ne)
        have hrem_u32 : rem.val < 2 ^ 32 := by
          have := Nat.mod_lt h.val (show 0 < m.val by omega)
          have hb := m.hBounds; simp only [UScalarTy.U32_numBits_eq] at hb
          rw [vrem, u32_to_u64_val]; omega
        refine ⟨some (UScalar.cast .U32 rem, nj), by simp only [hh, hrem, bind_ok], ?_⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        refine ⟨?_, vnj⟩
        rw [u64_to_u32_val hrem_u32, vrem, u32_to_u64_val, vh, tag_random_val]

/-- `spray::select_permute` refines `SpraySpec.selectPermute` and preserves `CacheValid`. -/
theorem select_permute_refines (seed key : U64) (m : U32) (j : U64) (cache : SprayEpochCache)
    (hcv : CacheValid seed.val key.val m.val cache) :
    ∃ res cache',
      spray.select_permute seed key m j cache = ok (res, cache') ∧
      res.map (fun p => (p.1.val, p.2.val)) = selectPermute seed.val key.val m.val j.val ∧
      CacheValid seed.val key.val m.val cache' := by
  unfold spray.select_permute selectPermute
  by_cases hm0 : m.val = 0
  · have hm0' : m = 0#u32 := (UScalar.eq_equiv _ _).mpr hm0
    subst hm0'
    simp only [↓reduceIte]
    exact ⟨none, cache, rfl, rfl, hcv⟩
  · have hm0' : m ≠ 0#u32 := fun h => hm0 (congrArg UScalar.val h)
    simp only [hm0', ↓reduceIte]
    by_cases hovf : SeededSpec.word ≤ j.val + 1
    · have hnone := (checked_add_u64_spec j 1#u64).2 hovf
      have hbad : (decide (m.val = 0) || decide (j.val + 1 ≥ SeededSpec.word)) = true := by
        simp [hovf]
      simp only [lift, bind_ok, hnone, hbad, ↓reduceIte]
      exact ⟨none, cache, rfl, rfl, hcv⟩
    · have hlt : j.val + 1 < SeededSpec.word := by omega
      obtain ⟨nj, hnj, vnj⟩ := (checked_add_u64_spec j 1#u64).1 hlt
      have hgood : (decide (m.val = 0) || decide (j.val + 1 ≥ SeededSpec.word)) = false := by
        simp [hm0, Nat.not_le.mpr hlt]
      obtain ⟨rank, cache', hcp, vrank, hcv'⟩ :=
        cached_permute_refines seed key m j cache (by omega) hcv
      refine ⟨some (rank, nj), cache', ?_, ?_, hcv'⟩
      · simp only [lift, bind_ok, hnj, hcp]; rfl
      · simp only [hgood, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
          Prod.mk.injEq]
        exact ⟨vrank, vnj⟩

/-- `spray::select_ecmp` refines `SpraySpec.selectEcmp` and preserves `CacheValid`. -/
theorem select_ecmp_refines (seed key : U64) (E : U32) (j : U64) (cache : SprayEpochCache)
    (hcv : CacheValid seed.val key.val E.val cache) :
    ∃ res cache',
      spray.select_ecmp seed key E j cache = ok (res, cache') ∧
      res.map (fun p => (p.1.val, p.2.val)) = selectEcmp seed.val key.val E.val j.val ∧
      CacheValid seed.val key.val E.val cache' := by
  unfold spray.select_ecmp selectEcmp
  by_cases hE0 : E.val = 0
  · have hE0' : E = 0#u32 := (UScalar.eq_equiv _ _).mpr hE0
    subst hE0'
    simp only [↓reduceIte]
    exact ⟨none, cache, rfl, rfl, hcv⟩
  · have hE0' : E ≠ 0#u32 := fun h => hE0 (congrArg UScalar.val h)
    simp only [hE0', ↓reduceIte]
    by_cases hovf : SeededSpec.word ≤ j.val + 1
    · have hnone := (checked_add_u64_spec j 1#u64).2 hovf
      have hbad : (decide (E.val = 0) || decide (j.val + 1 ≥ SeededSpec.word)) = true := by
        simp [hovf]
      simp only [lift, bind_ok, hnone, hbad, ↓reduceIte]
      exact ⟨none, cache, rfl, rfl, hcv⟩
    · have hlt : j.val + 1 < SeededSpec.word := by omega
      obtain ⟨nj, hnj, vnj⟩ := (checked_add_u64_spec j 1#u64).1 hlt
      have hgood : (decide (E.val = 0) || decide (j.val + 1 ≥ SeededSpec.word)) = false := by
        simp [hE0, Nat.not_le.mpr hlt]
      obtain ⟨ev, cache', hcp, vev, hcv'⟩ :=
        cached_permute_refines seed key E j cache (by omega) hcv
      refine ⟨some (ev, nj), cache', ?_, ?_, hcv'⟩
      · simp only [lift, bind_ok, hnj, hcp]; rfl
      · simp only [hgood, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
          Prod.mk.injEq]
        exact ⟨vev, vnj⟩

end SprayProof
