import Proof.Round.Code.Run

/-! # The coordinator counts batches

`count_batches` adds one to the count of each owner in a set. `count_word` finds the owners in a word: the lowest bit, then the rest without it. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime RoundProof RoundCode
open DispatchProof.Completion (bound same)

theorem list_is {α : Type} {l : List α} {s : Slice α} (run : sliceOf l = ok s) : s.val = l := by
  unfold sliceOf at run
  split at run
  · cases same run; exact Slice.from_val ..
  · simp at run

/-- `x & (x - 1)` is `x` without its lowest bit. -/
theorem lowest {x : BitVec 64} (some' : x ≠ 0#64) (i : Nat) : (x &&& (x - 1#64)).getLsbD i = (x.getLsbD i && decide (i ≠ x.ctz.toNat)) := by
  have on := BitVec.getLsbD_true_ctz_of_ne_zero some'
  have off (j : Nat) (lt : j < x.ctz.toNat) := BitVec.getLsbD_false_of_lt_ctz lt
  generalize x.ctz.toNat = k at on off ⊢
  have less : k < 64 := by
    by_contra no
    rw [BitVec.getLsbD_of_ge x k (by omega)] at on; cases on
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun h => some' (BitVec.eq_of_toNat_eq h)
  have minus : (x - 1#64).toNat = x.toNat - 1 := by
    have := x.isLt
    rw [BitVec.toNat_sub]; simp; omega
  simp only [BitVec.getLsbD] at on off
  rw [BitVec.getLsbD_and]
  simp only [BitVec.getLsbD, minus]
  -- the value is `2 ^ (k + 1) * q + 2 ^ k`
  have low : x.toNat % 2 ^ k = 0 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases lt : j < k
    · rw [off j lt]; simp
    · simp [lt]
  have bit : x.toNat / 2 ^ k % 2 = 1 := by
    have := on
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at this
    simpa [Nat.and_comm, Nat.and_one_is_mod] using this
  have split : x.toNat = 2 ^ (k + 1) * (x.toNat / 2 ^ k / 2) + 2 ^ k := by
    have one := Nat.div_add_mod x.toNat (2 ^ k)
    have two := Nat.div_add_mod (x.toNat / 2 ^ k) 2
    rw [low, Nat.add_zero] at one
    rw [bit] at two
    rw [Nat.pow_succ, Nat.mul_assoc, show 2 ^ k * (2 * (x.toNat / 2 ^ k / 2)) + 2 ^ k = 2 ^ k * (2 * (x.toNat / 2 ^ k / 2) + 1) by ring, two, one]
  generalize x.toNat / 2 ^ k / 2 = q at split
  have small : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_succ (by omega)
  have fall : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [split, show 2 ^ (k + 1) * q + 2 ^ k - 1 = 2 ^ (k + 1) * q + (2 ^ k - 1) by omega,
    Nat.testBit_two_pow_mul_add _ small, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ k - 1 < 2 ^ (k + 1))]
  by_cases lt : i < k + 1
  · simp only [lt, ite_true, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases eq : i = k
    · subst eq; simp
    · simp [eq, Ne.symm eq]
  · have ne : i ≠ k := by omega
    simp [lt, ne]

open Classical in
/-- The counts `w` are the counts `v` with one more for each owner in `P`. All these owners have a count. -/
def Adds (v w : List U64) (P : Nat → Prop) : Prop :=
  w.length = v.length ∧ (∀ o, P o → o < v.length) ∧ ∀ o a, v[o]? = some a → ∃ b, w[o]? = some b ∧ b.val = a.val + if P o then 1 else 0

theorem Adds.none (v : List U64) : Adds v v fun _ => False := ⟨rfl, by simp, fun o a at' => ⟨a, at', by simp⟩⟩

theorem Adds.trans {a b c : List U64} {P Q : Nat → Prop} (one : Adds a b P) (two : Adds b c Q) (apart : ∀ o, P o → ¬Q o) : Adds a c fun o => P o ∨ Q o := by
  obtain ⟨len, inside, adds⟩ := one
  obtain ⟨len', inside', adds'⟩ := two
  refine ⟨len'.trans len, fun o h => h.elim (inside o) fun h => len ▸ inside' o h, fun o x at' => ?_⟩
  obtain ⟨y, at₁, is⟩ := adds o x at'
  obtain ⟨z, at₂, is'⟩ := adds' o y at₁
  refine ⟨z, at₂, ?_⟩
  rw [is', is]
  by_cases p : P o
  · simp [p, apart o p]
  · by_cases q : Q o <;> simp [p, q]

theorem Adds.congr {a b : List U64} {P Q : Nat → Prop} (one : Adds a b P) (eq : ∀ o, P o ↔ Q o) : Adds a b Q := by
  have : P = Q := funext fun o => propext (eq o)
  exact this ▸ one

/-- `count_word` adds one for each bit. -/
theorem counted_word {first : Usize} : ∀ {rest : U64} {v w : Slice U64}, cpu.rounds.count_word_loop v first rest = ok w →
    Adds v.val w.val fun o => ∃ i, o = first.val + i ∧ rest.bv.getLsbD i = true := by
  intro rest
  generalize size : rest.val = n
  induction n using Nat.strongRecOn generalizing rest with
  | ind n ih =>
  intro v w run
  rw [cpu.rounds.count_word_loop.eq_def] at run
  by_cases zero : rest = 0#u64
  · subst zero
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at run
    cases same run
    refine (Adds.none _).congr fun o => ⟨False.elim, ?_⟩
    rintro ⟨i, _, h⟩
    change (0#64).getLsbD i = true at h
    simp at h
  · rw [ite_eq_left (by simpa using zero)] at run
    have some' : rest.bv ≠ 0#64 := fun h => zero (UScalar.eq_of_val_eq (congrArg BitVec.toNat h))
    have on := BitVec.getLsbD_true_ctz_of_ne_zero some'
    have less : rest.bv.ctz.toNat < 64 := by
      by_contra no
      rw [BitVec.getLsbD_of_ge rest.bv _ (by omega)] at on; cases on
    obtain ⟨z, zeros, run⟩ := bound run
    cases same zeros
    obtain ⟨z', cast, run⟩ := bound run
    have low : z'.val = rest.bv.ctz.toNat := by
      rw [← same cast, UScalar.cast_val_eq]
      change (rest.bv.ctz.setWidth 32).toNat % 2 ^ UScalarTy.Usize.numBits = _
      have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := rest.bv.ctz.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨at', add, run⟩ := bound run
    have add : at'.val = first.val + rest.bv.ctz.toNat := by
      have := UScalar.add_equiv first z'
      rw [add] at this; rw [← low]; exact this.2.1
    obtain ⟨old, read, run⟩ := bound run
    have read := slice_is read
    obtain ⟨new, inc, run⟩ := bound run
    have inc : new.val = old.val + 1 := by
      have := UScalar.add_equiv old 1#u64
      rw [inc] at this; simpa using this.2.1
    obtain ⟨v₁, write, run⟩ := bound run
    have inside := (List.getElem?_eq_some_iff.mp read).1
    have write : v₁.val = v.val.set at'.val new := by
      unfold Slice.update at write
      split at write
      · simp at write
      · cases same write; simp
    obtain ⟨less', sub, run⟩ := bound run
    obtain ⟨rest', and', run⟩ := bound run
    have sub : less'.bv = rest.bv - 1#64 := by
      have := UScalar.sub_equiv rest 1#u64
      rw [sub] at this
      refine BitVec.eq_of_toNat_eq ?_
      have one : rest.val = less'.val + 1 := by simpa using this.2.1
      have := rest.bv.isLt
      rw [BitVec.toNat_sub]
      change less'.val = _
      change rest.val < _ at this
      change _ = (2 ^ 64 - 1 + rest.val) % 2 ^ 64
      omega
    have bits (i : Nat) : rest'.bv.getLsbD i = (rest.bv.getLsbD i && decide (i ≠ rest.bv.ctz.toNat)) := by
      rw [← same and']
      rw [show (rest &&& less').bv = rest.bv &&& (rest.bv - 1#64) from congrArg (rest.bv &&& ·) sub]; exact lowest some' i
    have smaller : rest'.val < n := by
      rw [← size, ← same and']
      change (rest &&& less').bv.toNat < rest.bv.toNat
      rw [show (rest &&& less').bv = rest.bv &&& (rest.bv - 1#64) from congrArg (rest.bv &&& ·) sub, BitVec.toNat_and]
      refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
      rw [BitVec.toNat_sub]
      have pos : 0 < rest.bv.toNat := Nat.pos_of_ne_zero fun h => some' (BitVec.eq_of_toNat_eq h)
      have := rest.bv.isLt
      change (2 ^ 64 - 1 + rest.bv.toNat) % 2 ^ 64 < _
      omega
    have one : Adds v.val v₁.val fun o => o = at'.val := by
      rw [write]
      refine ⟨List.length_set, by rintro o rfl; exact inside, fun o a here => ?_⟩
      by_cases eq : o = at'.val
      · subst eq
        rw [read] at here; cases here
        exact ⟨new, List.getElem?_set_self inside, by simp [inc]⟩
      · exact ⟨a, by rw [List.getElem?_set_ne (Ne.symm eq)]; exact here, by simp [eq]⟩
    refine (one.trans (ih _ smaller rfl run) ?_).congr fun o => ?_
    · rintro o rfl ⟨i, eq, h⟩
      rw [bits] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · constructor
      · rintro (rfl | ⟨i, eq, h⟩)
        · exact ⟨_, add, on⟩
        · rw [bits] at h; simp only [Bool.and_eq_true] at h; exact ⟨i, eq, h.1⟩
      · rintro ⟨i, rfl, h⟩
        by_cases eq : i = rest.bv.ctz.toNat
        · left; rw [add, eq]
        · right; exact ⟨i, rfl, by rw [bits, h]; simp [eq]⟩

/-- The words of a set from `index` on. -/
theorem counted_words {words : Slice U64} : ∀ {index : Usize} {v w : Slice U64}, cpu.rounds.count_batches_loop v words index = ok w →
    Adds v.val w.val fun o => index.val ≤ o / 64 ∧ ∃ x, words.val[o / 64]? = some x ∧ x.bv.getLsbD (o % 64) = true := by
  intro index
  generalize size : words.val.length - index.val = k
  induction k generalizing index with
  | zero =>
    intro v w run
    rw [cpu.rounds.count_batches_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    cases same run
    refine (Adds.none _).congr fun o => ⟨False.elim, ?_⟩
    rintro ⟨le, x, get, _⟩
    have := (List.getElem?_eq_some_iff.mp get).1
    omega
  | succ k ih =>
    intro v w run
    rw [cpu.rounds.count_batches_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨first, mul, run⟩ := bound run
    have mul : first.val = index.val * 64 := by
      have := UScalar.mul_equiv index 64#usize
      rw [show UScalar.mul index 64#usize = ok first from mul] at this; simpa using this.2.1
    obtain ⟨x, read, run⟩ := bound run
    have read := slice_is read
    obtain ⟨v₁, one, run⟩ := bound run
    obtain ⟨next, inc, run⟩ := bound run
    have inc := step_is inc
    refine ((counted_word one).trans (ih (by omega) run) ?_).congr fun o => ?_
    · rintro o ⟨i, eq, h⟩ ⟨le, _⟩
      have : i < 64 := by
        by_contra no
        rw [BitVec.getLsbD_of_ge x.bv i (by omega)] at h; cases h
      omega
    · constructor
      · rintro (⟨i, eq, h⟩ | ⟨le, rest⟩)
        · have : i < 64 := by
            by_contra no
            rw [BitVec.getLsbD_of_ge x.bv i (by omega)] at h; cases h
          rw [show o / 64 = index.val by omega, show o % 64 = i by omega]
          exact ⟨le_rfl, x, read, h⟩
        · exact ⟨by omega, rest⟩
      · rintro ⟨le, y, get, h⟩
        by_cases eq : o / 64 = index.val
        · rw [eq, read] at get; cases get
          exact .inl ⟨o % 64, by omega, h⟩
        · exact .inr ⟨by omega, y, get, h⟩

/-- **`count_batches` adds one batch for each owner in the set.** -/
theorem counted {v w : Slice U64} {s : cpu.OwnerSet} (run : cpu.rounds.count_batches v s = ok w) : Adds v.val w.val (Has s) := by
  obtain ⟨words, which, run⟩ := bound run
  refine (counted_words run).congr fun o => ?_
  simp only [show (0#usize).val = 0 from rfl, Nat.zero_le, true_and]
  cases s with
  | Wide v =>
    cases same which
    unfold Has
    rw [show v.deref.val = v.val from Slice.from_val ..]
  | Inline bits =>
    have which : words.val = [bits] := list_is which
    rw [which]
    simp only [Has]
    constructor
    · rintro ⟨x, get, h⟩
      have : o / 64 = 0 := by have := (List.getElem?_eq_some_iff.mp get).1; simpa using this
      rw [this] at get; cases get
      rwa [Nat.mod_eq_of_lt (by omega)] at h
    · intro h
      have : o < 64 := by
        by_contra no
        rw [BitVec.getLsbD_of_ge bits.bv o (by omega)] at h; cases h
      exact ⟨bits, by rw [Nat.div_eq_of_lt this]; rfl, by rwa [Nat.mod_eq_of_lt this]⟩

end ThreadCode
