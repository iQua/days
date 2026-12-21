import Proof.Fel.Buckets

/-! # Occupancy word and cached minima

The occurrence list `Entries` indexes all 64 vectors. A cache stores only a
bit and the minimum timestamp per vector. Its read is justified independently
of any order of the entries inside a bin.
-/

namespace FelProof

open DaysExecutor

structure Cache where
  mask : BitVec 64
  minimum : Nat → Nat

structure Cached (c : Cache) (xs : Entries) : Prop where
  present : ∀ i, c.mask.getLsbD i = true ↔ i ∈ xs.map Prod.fst
  minimum : ∀ i, c.minimum i = cachedMin xs i

def vacant : Cache := ⟨0, fun _ => 2^64 - 1⟩

def Cache.push (c : Cache) (b : Nat) (e : Event) : Cache :=
  ⟨c.mask ||| (1#64 <<< b), fun i =>
    if i = b ∧ e.key.timeNs < c.minimum b then e.key.timeNs else c.minimum i⟩

def Cache.clear (c : Cache) (b : Nat) : Cache :=
  ⟨c.mask &&& ~~~(1#64 <<< b), fun i => if i = b then 2^64 - 1 else c.minimum i⟩

def Cache.read (c : Cache) : Option (Nat × Nat) :=
  if c.mask = 0 then none else
    let b := c.mask.ctz.toNat
    some (b, c.minimum b)

variable {c : Cache} {xs : Entries} {b : Nat}

theorem cached_empty : Cached vacant [] := by
  constructor <;> simp [vacant, cachedMin, times, bin]

private theorem shift_one (hb : b < 64) (i : Nat) :
    (1#64 <<< b).getLsbD i = true ↔ i = b := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem Cached.push (h : Cached c xs) (hb : b < 64) (e : Event) (fit : e.key.timeNs < 2^64) :
    Cached (c.push b e) ((b,e) :: xs) := by
  constructor
  · intro i
    simp only [Cache.push, BitVec.getLsbD_or, Bool.or_eq_true, h.present,
      shift_one hb, List.map_cons, List.mem_cons, or_comm]
  · intro i
    by_cases eq : i = b
    · subst i
      have added : times ((b,e) :: xs) b = e.key.timeNs :: times xs b := by
        simp [times, bin]
      simp only [Cache.push, true_and, h.minimum, cachedMin, added, List.min?_cons,
        Option.getD_some]
      cases (times xs b).min? <;> simp <;> first | omega | split <;> omega
    · have same : times ((b,e) :: xs) i = times xs i := by
        simp [times, bin, Ne.symm eq]
      simp [Cache.push, eq, h.minimum, cachedMin, same]

private theorem bin_clear (xs : Entries) (b i : Nat) :
    bin (otherBins xs b) i = if i = b then [] else bin xs i := by
  simp only [bin, otherBins, List.filter_filter]
  by_cases eq : i = b
  · subst i
    simp
  · rw [ite_eq_right eq]
    have pred : (fun x : Nat × Event => (x.1 == i) && !(x.1 == b)) =
        (fun x => x.1 == i) := by
      funext x
      by_cases same : x.1 = i
      · simp [same, eq]
      · simp [same]
    rw [pred]

theorem Cached.clear (h : Cached c xs) (hb : b < 64) :
    Cached (c.clear b) (otherBins xs b) := by
  constructor
  · intro i
    have bounded : i ∈ xs.map Prod.fst → i < 64 := by
      intro mem
      have yes := (h.present i).mpr mem
      by_contra! ge
      simp [ge] at yes
    have mem : i ∈ (otherBins xs b).map Prod.fst ↔ i ∈ xs.map Prod.fst ∧ i ≠ b := by
      simp only [List.mem_map, mem_other]
      constructor
      · rintro ⟨x, ⟨hx, ne⟩, rfl⟩
        exact ⟨⟨x,hx,rfl⟩, ne⟩
      · rintro ⟨⟨x,hx,rfl⟩, ne⟩
        exact ⟨x, ⟨hx, ne⟩, rfl⟩
    simp only [Cache.clear, BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true,
      h.present, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      shift_one hb, mem]
    exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1,bounded a.1,a.2⟩⟩
  · intro i
    by_cases eq : i = b <;> simp [Cache.clear, h.minimum, cachedMin, times, bin_clear, eq]

/-- `trailing_zeros` selects the minimum set bit, including bit 63. -/
theorem ctz_first (word : BitVec 64) (nz : word ≠ 0) :
    word.getLsbD word.ctz.toNat = true ∧
      ∀ i, word.getLsbD i = true → word.ctz.toNat ≤ i := by
  have lt : word.ctz.toNat < 64 := by
    have h := BitVec.ctz_lt_iff_ne_zero.mpr nz
    exact h
  rw [BitVec.ctz_eq_reverse_clz] at lt ⊢
  constructor
  · have bit := BitVec.getLsbD_true_clz_of_ne_zero (by decide : 0 < 64)
      (mt BitVec.reverse_eq_zero_iff.mp nz)
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD,
      show 64 - 1 - (64 - 1 - word.reverse.clz.toNat) = word.reverse.clz.toNat by omega] at bit
    exact (Bool.and_eq_true_iff.mp bit).2
  · intro i bit
    apply Nat.le_of_not_gt
    intro small
    have upper := BitVec.toNat_lt_two_pow_sub_clz (x := word.reverse)
    have no : word.reverse.getLsbD (64 - 1 - i) = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow (upper.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD,
      show 64 - 1 - (64 - 1 - i) = i by omega, bit] at no
    simp [show 64 - 1 - i < 64 by omega] at no

theorem Cached.read (h : Cached c xs) : c.read = lowest xs := by
  unfold Cache.read
  split
  next zero =>
    symm
    rw [lowest_none]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have yes := (h.present x.1).mpr (List.mem_map_of_mem hx)
    simp [zero] at yes
  next nz =>
    obtain ⟨yes, first⟩ := ctz_first c.mask nz
    have idx : (xs.map Prod.fst).min? = some c.mask.ctz.toNat :=
      List.min?_eq_some_iff.mpr ⟨(h.present _).mp yes, fun i hi => first i ((h.present _).mpr hi)⟩
    simp [lowest, idx, h.minimum]

end FelProof
