import Proof.FatTree.Key
import Proof.Words

/-! The compiler's mixer is SplitMix64's output function, and its word and byte loops absorb
their input in order. -/

namespace FatTreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints FatTreeSpec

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

private theorem advance (s : U64) :
    (core.num.U64.wrapping_add s 11400714819323198485#u64).val =
      (s.val + SeededSpec.gamma) % SeededSpec.word := by
  rw [core.num.U64.wrapping_add_val_eq, size64]
  rfl

theorem mix_seed_val (x : U64) :
    ∃ r, scenario.compile.mix_seed x = ok r ∧ r.val = SeededSpec.mix x.val := by
  let a := core.num.U64.wrapping_add x 11400714819323198485#u64
  obtain ⟨s, hs, hsn, _⟩ := success (U64.ShiftRight_IScalar_spec a 30#i32 (by decide) (by decide))
  let b := core.num.U64.wrapping_mul (a ^^^ s) 13787848793156543929#u64
  obtain ⟨t, ht, htn, _⟩ := success (U64.ShiftRight_IScalar_spec b 27#i32 (by decide) (by decide))
  let c := core.num.U64.wrapping_mul (b ^^^ t) 10723151780598845931#u64
  obtain ⟨u, hu, hun, _⟩ := success (U64.ShiftRight_IScalar_spec c 31#i32 (by decide) (by decide))
  refine ⟨c ^^^ u, ?_, ?_⟩
  · dsimp only [c, b, a] at hs ht hu ⊢
    simp only [scenario.compile.mix_seed, lift, bind_ok, hs, ht, hu]
  · rw [finish_val a s b t c u hsn rfl htn rfl hun, SeededSpec.mix, SeededSpec.output, Nat.one_mul,
      ← advance]

/-- The mixer's output as a word. -/
def mixW (x : U64) : U64 :=
  UScalar.ofNatCore (SeededSpec.mix x.val) (by
    obtain ⟨r, _, rv⟩ := mix_seed_val x
    rw [← rv]
    exact r.hBounds)

@[simp] theorem mixW_val (x : U64) : (mixW x).val = SeededSpec.mix x.val :=
  UScalar.ofNatCore_val_eq _

theorem mix_seed_eq (x : U64) : scenario.compile.mix_seed x = ok (mixW x) := by
  obtain ⟨r, hr, rv⟩ := mix_seed_val x
  rw [hr]
  congr 1
  exact UScalar.eq_equiv _ _ |>.mpr (by rw [rv, mixW_val])

/-- `absorb` one word at a time. -/
theorem absorb_cons (s w : Nat) (ws : List Nat) :
    absorb s (w :: ws) = absorb (SeededSpec.mix (s ^^^ w)) ws := by
  simp only [absorb, List.foldl_cons]

theorem absorb_nil (s : Nat) : absorb s [] = s := by
  simp only [absorb, List.foldl_nil]

theorem absorb_append (s : Nat) (a b : List Nat) : absorb s (a ++ b) = absorb (absorb s a) b := by
  simp [absorb, List.foldl_append]

theorem words_loop (state : U64) (words : Slice U64) (i : Usize) (_hi : i.val ≤ words.length) :
    ∃ r, scenario.compile.mix_words_loop state words i = ok r ∧
      r.val = absorb state.val ((words.val.map (·.val)).drop i.val) := by
  rw [scenario.compile.mix_words_loop.eq_def]
  by_cases lt : i.val < words.length
  · have lt' : i < Slice.len words := by simp [Slice.length] at lt ⊢; scalar_tac
    obtain ⟨w, hw, wv⟩ := success (Slice.index_usize_spec words i (by simpa [Slice.length] using lt))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have := words.property; simp [Slice.length] at lt this ⊢; scalar_tac))
    obtain ⟨r, run, rv⟩ := words_loop (mixW (state ^^^ w)) words i1 (by simp at i1v; omega)
    refine ⟨r, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hw, lift, bind_ok, mix_seed_eq, hi1, run]
    · rw [rv]
      have drop : (words.val.map (·.val)).drop i.val =
          w.val :: (words.val.map (·.val)).drop i1.val := by
        simp at i1v
        rw [i1v, List.drop_eq_getElem_cons (by simp [Slice.length] at lt ⊢; omega)]
        simp [wv]
      rw [drop, absorb_cons, mixW_val, UScalar.val_xor]
  · have ge : ¬ i < Slice.len words := by simp [Slice.length] at lt ⊢; scalar_tac
    refine ⟨state, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp [Slice.length] at lt _hi ⊢; omega)]
    rfl
termination_by words.length - i.val
decreasing_by simp at i1v; simp [Slice.length] at lt ⊢; omega

/-- `mix_words` absorbs its words in order. -/
theorem mix_words_val (state : U64) (words : Slice U64) :
    ∃ r, scenario.compile.mix_words state words = ok r ∧
      r.val = absorb state.val (words.val.map (·.val)) := by
  simpa using words_loop state words 0#usize (by simp)

theorem bytes_loop (state : U64) (bytes : Slice U8) (i : Usize) (_hi : i.val ≤ bytes.length) :
    ∃ r, scenario.compile.mix_bytes_loop state bytes i = ok r ∧
      r.val = absorb state.val ((bytes.val.map (·.val)).drop i.val) := by
  rw [scenario.compile.mix_bytes_loop.eq_def]
  by_cases lt : i.val < bytes.length
  · have lt' : i < Slice.len bytes := by simp [Slice.length] at lt ⊢; scalar_tac
    obtain ⟨w, hw, wv⟩ := success (Slice.index_usize_spec bytes i (by simpa [Slice.length] using lt))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have := bytes.property; simp [Slice.length] at lt this ⊢; scalar_tac))
    obtain ⟨r, run, rv⟩ := bytes_loop (mixW (state ^^^ core.convert.num.FromU64U8.from w)) bytes i1
      (by simp at i1v; omega)
    refine ⟨r, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hw, lift, bind_ok, mix_seed_eq, hi1, run]
    · rw [rv]
      have drop : (bytes.val.map (·.val)).drop i.val =
          w.val :: (bytes.val.map (·.val)).drop i1.val := by
        simp at i1v
        rw [i1v, List.drop_eq_getElem_cons (by simp [Slice.length] at lt ⊢; omega)]
        simp [wv]
      rw [drop, absorb_cons, mixW_val, UScalar.val_xor, core.convert.num.FromU64U8.from_val_eq]
  · have ge : ¬ i < Slice.len bytes := by simp [Slice.length] at lt ⊢; scalar_tac
    refine ⟨state, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp [Slice.length] at lt _hi ⊢; omega)]
    rfl
termination_by bytes.length - i.val
decreasing_by simp at i1v; simp [Slice.length] at lt ⊢; omega

/-- `mix_bytes` absorbs each byte as a word, in order. -/
theorem mix_bytes_val (state : U64) (bytes : Slice U8) :
    ∃ r, scenario.compile.mix_bytes state bytes = ok r ∧
      r.val = absorb state.val (bytes.val.map (·.val)) := by
  simpa using bytes_loop state bytes 0#usize (by simp)

end FatTreeProof

namespace FatTreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints FatTreeSpec

/-- The absorbed state as a word. -/
def wordsW (state : U64) (words : Slice U64) : U64 :=
  UScalar.ofNatCore (absorb state.val (words.val.map (·.val))) (by
    obtain ⟨r, _, rv⟩ := mix_words_val state words
    rw [← rv]
    exact r.hBounds)

@[simp] theorem wordsW_val (state : U64) (words : Slice U64) :
    (wordsW state words).val = absorb state.val (words.val.map (·.val)) :=
  UScalar.ofNatCore_val_eq _

theorem mix_words_eq (state : U64) (words : Slice U64) :
    scenario.compile.mix_words state words = ok (wordsW state words) := by
  obtain ⟨r, hr, rv⟩ := mix_words_val state words
  rw [hr]
  congr 1
  exact UScalar.eq_equiv _ _ |>.mpr (by rw [rv, wordsW_val])

/-- An ordinal inside its table reads its entry. -/
theorem entry_some {T : Type} (table : Slice T) (o : U64) (x : T)
    (h : table.val[o.val]? = some x) : scenario.compile.entry table o = ok x := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have len : (Slice.len table).val = table.val.length := by simp
  have bound := table.property
  have c1 : (UScalar.cast .U64 (Slice.len table)).val = table.val.length := by
    rw [UScalar.cast_val_eq, len, Nat.mod_eq_of_lt]
    have : Usize.max ≤ U64.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, U64.max, Usize.numBits, U64.numBits, h]
    simp at bound
    scalar_tac
  have c2 : (UScalar.cast .Usize o).val = o.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    simp at bound
    scalar_tac
  have lt' : o < UScalar.cast .U64 (Slice.len table) := by scalar_tac
  obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec table (UScalar.cast .Usize o)
    (by rw [c2]; simpa [Slice.length] using lt))
  simp only [scenario.compile.entry, lift, bind_ok, massert, lt', ↓reduceIte, hy]
  rw [yv]
  simp [c2]

/-- An ordinal outside its table panics. -/
theorem entry_none {T : Type} (table : Slice T) (o : U64) (h : table.val[o.val]? = none) :
    ∀ x, scenario.compile.entry table o ≠ ok x := by
  intro x
  have ge := List.getElem?_eq_none_iff.mp h
  have len : (Slice.len table).val = table.val.length := by simp
  have bound := table.property
  have c1 : (UScalar.cast .U64 (Slice.len table)).val = table.val.length := by
    rw [UScalar.cast_val_eq, len, Nat.mod_eq_of_lt]
    have : Usize.max ≤ U64.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, U64.max, Usize.numBits, U64.numBits, h]
    simp at bound
    scalar_tac
  have ge' : ¬ o.val < table.val.length := by omega
  simp [scenario.compile.entry, lift, bind_ok, massert, ge']

end FatTreeProof
