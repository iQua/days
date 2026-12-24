import Proof.Selective.Spec

/-!
# Canonical ordinal-set algebra, circular-bitmap wrap safety, and frontier credit-once laws

Pure Lean 4 foundation used by `Ring.lean`, `Receiver.lean`, `Sender.lean`, and `Admit.lean`.
-/

namespace SelectiveProof

open SelectiveSpec
open LeanGuard.Days.Roce (DataArrival)

/-! ## Canonical strictly ascending lists (`isSortedNodup`) -/

theorem mem_iff_in (x : Nat) (s : List Nat) : mem x s = true ↔ x ∈ s := by
  unfold mem
  simp [List.any_eq_true]

private theorem mem_nil (x : Nat) : mem x [] = false := rfl

private theorem mem_cons (x a : Nat) (s : List Nat) :
    mem x (a :: s) = (decide (a = x) || mem x s) := by
  unfold mem
  simp only [List.any_cons]
  congr 1

theorem isSortedNodup_iff_pairwise (s : List Nat) :
    isSortedNodup s = true ↔ s.Pairwise (· < ·) := by
  induction s with
  | nil => simp [isSortedNodup]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isSortedNodup]
    | cons b tail =>
      simp only [isSortedNodup, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons,
        List.mem_cons]
      constructor
      · rintro ⟨hab, hb, htail⟩
        refine ⟨?_, hb, htail⟩
        intro y hy
        rcases hy with rfl | hy
        · exact hab
        · exact Nat.lt_trans hab (hb y hy)
      · rintro ⟨ha, hb, htail⟩
        exact ⟨ha b (Or.inl rfl), hb, htail⟩

theorem sortedNodup_tail {a : Nat} {s : List Nat} (h : isSortedNodup (a :: s) = true) :
    isSortedNodup s = true := by
  rw [isSortedNodup_iff_pairwise] at h ⊢
  exact (List.pairwise_cons.mp h).2

theorem sortedNodup_lt_all {a : Nat} {s : List Nat} (h : isSortedNodup (a :: s) = true) :
    ∀ x ∈ s, a < x := by
  rw [isSortedNodup_iff_pairwise] at h
  exact (List.pairwise_cons.mp h).1

/-- Two strictly ascending lists with identical membership are identical. -/
theorem sortedNodup_ext {a b : List Nat}
    (ha : isSortedNodup a = true) (hb : isSortedNodup b = true)
    (heq : ∀ x, mem x a = mem x b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have h := heq y
      simp [mem_nil, mem_cons] at h
  | cons x xs ih =>
    cases b with
    | nil =>
      have h := heq x
      simp [mem_nil, mem_cons] at h
    | cons y ys =>
      have hx : x ∈ y :: ys := (mem_iff_in x _).mp (by rw [← heq x]; simp [mem_cons])
      have hy : y ∈ x :: xs := (mem_iff_in y _).mp (by rw [heq y]; simp [mem_cons])
      have hxs := sortedNodup_lt_all ha
      have hys := sortedNodup_lt_all hb
      have hxy : x = y := by
        rcases List.mem_cons.mp hx with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hy with h2 | h2
          · exact h2.symm
          · have := hxs y h2
            have := hys x h1
            omega
      subst hxy
      congr 1
      apply ih (sortedNodup_tail ha) (sortedNodup_tail hb)
      intro z
      by_cases hz : z = x
      · subst hz
        have h1 : z ∉ xs := fun hm => Nat.lt_irrefl z (hxs z hm)
        have h2 : z ∉ ys := fun hm => Nat.lt_irrefl z (hys z hm)
        cases hm1 : mem z xs <;> cases hm2 : mem z ys
        · rfl
        · exact absurd ((mem_iff_in z ys).mp hm2) h2
        · exact absurd ((mem_iff_in z xs).mp hm1) h1
        · rfl
      · have h := heq z
        rw [mem_cons, mem_cons] at h
        simp [Ne.symm hz] at h
        exact h

/-! ## `insertOrd`, `eraseOrd`, `unionOrd`, `diffOrd`, `filterGe`, `rangeOrd` -/

theorem mem_insertOrd (x y : Nat) (s : List Nat) :
    mem y (insertOrd x s) = (decide (y = x) || mem y s) := by
  induction s with
  | nil =>
    simp [insertOrd, mem_cons, mem_nil, eq_comm]
  | cons a rest ih =>
    unfold insertOrd
    split
    · simp [mem_cons, eq_comm]
    · split
      · rename_i _ hax
        subst hax
        rw [mem_cons]
        by_cases hy : y = x <;> simp [hy]
      · rw [mem_cons, mem_cons, ih]
        by_cases h1 : y = x <;> by_cases h2 : a = y <;> simp [h1, h2]

theorem insertOrd_sorted (x : Nat) {s : List Nat} (hs : isSortedNodup s = true) :
    isSortedNodup (insertOrd x s) = true := by
  rw [isSortedNodup_iff_pairwise] at hs ⊢
  induction s with
  | nil => simp [insertOrd]
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hs
    unfold insertOrd
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨ha, hrest⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt
      · exact Nat.lt_trans hlt (ha z hz)
    · split
      · exact List.pairwise_cons.mpr ⟨ha, hrest⟩
      · rename_i hge hne
        refine List.pairwise_cons.mpr ⟨?_, ih hrest⟩
        intro z hz
        have hzm := (mem_iff_in z _).mpr hz
        rw [mem_insertOrd] at hzm
        simp only [Bool.or_eq_true, decide_eq_true_eq, mem_iff_in] at hzm
        rcases hzm with rfl | hzr
        · omega
        · exact ha z hzr

theorem mem_eraseOrd (x y : Nat) {s : List Nat} (hs : isSortedNodup s = true) :
    mem y (eraseOrd x s) = (decide (y ≠ x) && mem y s) := by
  induction s with
  | nil => simp [eraseOrd, mem_nil]
  | cons a rest ih =>
    have ha := sortedNodup_lt_all hs
    have hrest := sortedNodup_tail hs
    unfold eraseOrd
    split
    · rename_i hlt
      by_cases hy : y = x
      · subst hy
        have hnot : y ∉ a :: rest := by
          simp only [List.mem_cons, not_or]
          exact ⟨by omega, fun hm => by have := ha y hm; omega⟩
        have hf : mem y (a :: rest) = false := by
          cases hm : mem y (a :: rest)
          · rfl
          · exact absurd ((mem_iff_in y _).mp hm) hnot
        simp [hf]
      · simp [hy]
    · split
      · rename_i _ hax
        subst hax
        by_cases hy : y = x
        · subst hy
          have hnot : y ∉ rest := fun hm => Nat.lt_irrefl y (ha y hm)
          have hf : mem y rest = false := by
            cases hm : mem y rest
            · rfl
            · exact absurd ((mem_iff_in y _).mp hm) hnot
          simp [hf]
        · rw [mem_cons]
          simp [hy, Ne.symm hy]
      · rename_i _ hne
        rw [mem_cons, mem_cons, ih hrest]
        by_cases h1 : a = y
        · subst h1
          have hne' : a ≠ x := Ne.symm hne
          simp [hne']
        · simp [h1]

theorem eraseOrd_sorted (x : Nat) {s : List Nat} (hs : isSortedNodup s = true) :
    isSortedNodup (eraseOrd x s) = true := by
  rw [isSortedNodup_iff_pairwise] at hs ⊢
  induction s with
  | nil => simp [eraseOrd]
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hs
    have hrestB : isSortedNodup rest = true := (isSortedNodup_iff_pairwise rest).mpr hrest
    unfold eraseOrd
    split
    · exact List.pairwise_cons.mpr ⟨ha, hrest⟩
    · split
      · exact hrest
      · refine List.pairwise_cons.mpr ⟨?_, ih hrest⟩
        intro z hz
        have hzm := (mem_iff_in z _).mpr hz
        rw [mem_eraseOrd x z hrestB] at hzm
        simp only [Bool.and_eq_true, decide_eq_true_eq, mem_iff_in] at hzm
        exact ha z hzm.2

theorem mem_unionOrd (x : Nat) (a b : List Nat) :
    mem x (unionOrd a b) = (mem x a || mem x b) := by
  induction a generalizing b with
  | nil => simp [unionOrd, mem_nil]
  | cons u us ihu =>
    induction b with
    | nil => simp [unionOrd, mem_nil]
    | cons v vs ihv =>
      unfold unionOrd
      split
      · rw [mem_cons, ihu (v :: vs), mem_cons (a := u), Bool.or_assoc]
      · split
        · rename_i _ huv
          subst huv
          rw [mem_cons, ihu vs, mem_cons, mem_cons]
          by_cases hux : u = x <;> simp [hux]
        · rw [mem_cons, ihv, mem_cons, mem_cons]
          by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp [h1, h2]

theorem unionOrd_sorted {a b : List Nat}
    (ha : isSortedNodup a = true) (hb : isSortedNodup b = true) :
    isSortedNodup (unionOrd a b) = true := by
  rw [isSortedNodup_iff_pairwise] at ha hb ⊢
  induction a generalizing b with
  | nil => simpa [unionOrd] using hb
  | cons u us ihu =>
    obtain ⟨hu, hus⟩ := List.pairwise_cons.mp ha
    induction b with
    | nil => simpa [unionOrd] using List.pairwise_cons.mpr ⟨hu, hus⟩
    | cons v vs ihv =>
      obtain ⟨hv, hvs⟩ := List.pairwise_cons.mp hb
      unfold unionOrd
      split
      · rename_i huv
        refine List.pairwise_cons.mpr ⟨?_, ihu hus (List.pairwise_cons.mpr ⟨hv, hvs⟩)⟩
        intro z hz
        have hzm := (mem_iff_in z _).mpr hz
        rw [mem_unionOrd] at hzm
        simp only [Bool.or_eq_true, mem_iff_in, List.mem_cons] at hzm
        rcases hzm with h1 | rfl | h2
        · exact hu z h1
        · exact huv
        · exact Nat.lt_trans huv (hv z h2)
      · split
        · rename_i _ huv
          subst huv
          refine List.pairwise_cons.mpr ⟨?_, ihu hus hvs⟩
          intro z hz
          have hzm := (mem_iff_in z _).mpr hz
          rw [mem_unionOrd] at hzm
          simp only [Bool.or_eq_true, mem_iff_in] at hzm
          rcases hzm with h1 | h2
          · exact hu z h1
          · exact hv z h2
        · rename_i hge hne
          refine List.pairwise_cons.mpr ⟨?_, ihv hvs⟩
          intro z hz
          have hzm := (mem_iff_in z _).mpr hz
          rw [mem_unionOrd] at hzm
          simp only [Bool.or_eq_true, mem_iff_in, List.mem_cons] at hzm
          rcases hzm with (rfl | h1) | h2
          · omega
          · exact Nat.lt_trans (by omega) (hu z h1)
          · exact hv z h2

theorem mem_diffOrd (x : Nat) {a b : List Nat}
    (ha : isSortedNodup a = true) (hb : isSortedNodup b = true) :
    mem x (diffOrd a b) = (mem x a && !mem x b) := by
  induction a generalizing b with
  | nil => simp [diffOrd, mem_nil]
  | cons u us ihu =>
    have hu := sortedNodup_lt_all ha
    have hus := sortedNodup_tail ha
    induction b with
    | nil => simp [diffOrd, mem_nil]
    | cons v vs ihv =>
      have hv := sortedNodup_lt_all hb
      have hvs := sortedNodup_tail hb
      unfold diffOrd
      split
      · rename_i huv
        rw [mem_cons, ihu hus hb, mem_cons (a := u)]
        by_cases hux : u = x
        · subst hux
          have hnot : u ∉ v :: vs := by
            simp only [List.mem_cons, not_or]
            exact ⟨by omega, fun hm => by have := hv u hm; omega⟩
          have hf : mem u (v :: vs) = false := by
            cases hm : mem u (v :: vs)
            · rfl
            · exact absurd ((mem_iff_in u _).mp hm) hnot
          simp [hf]
        · simp [hux]
      · split
        · rename_i _ huv
          subst huv
          rw [ihu hus hvs, mem_cons, mem_cons]
          by_cases hux : u = x
          · subst hux
            have hnot : u ∉ us := fun hm => Nat.lt_irrefl u (hu u hm)
            have hf : mem u us = false := by
              cases hm : mem u us
              · rfl
              · exact absurd ((mem_iff_in u _).mp hm) hnot
            simp [hf]
          · simp [hux]
        · rename_i hge hne
          rw [ihv hvs, mem_cons (a := v)]
          by_cases hvx : v = x
          · subst hvx
            have hnot : v ∉ u :: us := by
              simp only [List.mem_cons, not_or]
              exact ⟨by omega, fun hm => by have := hu v hm; omega⟩
            have hf : mem v (u :: us) = false := by
              cases hm : mem v (u :: us)
              · rfl
              · exact absurd ((mem_iff_in v _).mp hm) hnot
            simp [hf]
          · simp [hvx]

theorem diffOrd_sorted {a b : List Nat}
    (ha : isSortedNodup a = true) (hb : isSortedNodup b = true) :
    isSortedNodup (diffOrd a b) = true := by
  rw [isSortedNodup_iff_pairwise] at ha ⊢
  induction a generalizing b with
  | nil => simp [diffOrd]
  | cons u us ihu =>
    obtain ⟨hu, hus⟩ := List.pairwise_cons.mp ha
    have husB : isSortedNodup us = true := (isSortedNodup_iff_pairwise us).mpr hus
    induction b with
    | nil => simpa [diffOrd] using List.pairwise_cons.mpr ⟨hu, hus⟩
    | cons v vs ihv =>
      have hvsB := sortedNodup_tail hb
      unfold diffOrd
      split
      · refine List.pairwise_cons.mpr ⟨?_, ihu hus hb⟩
        intro z hz
        have hzm := (mem_iff_in z _).mpr hz
        rw [mem_diffOrd z husB hb] at hzm
        simp only [Bool.and_eq_true, mem_iff_in] at hzm
        exact hu z hzm.1
      · split
        · exact ihu hus hvsB
        · exact ihv hvsB

theorem mem_filterGe (lo x : Nat) (s : List Nat) :
    mem x (filterGe lo s) = (decide (lo ≤ x) && mem x s) := by
  induction s with
  | nil => simp [filterGe, mem_nil]
  | cons a rest ih =>
    unfold filterGe
    by_cases hla : lo ≤ a
    · simp only [List.filter_cons, hla, decide_true, ↓reduceIte, mem_cons]
      change (decide (a = x) || mem x (filterGe lo rest)) = _
      rw [ih]
      by_cases hax : a = x
      · subst hax; simp [hla]
      · simp [hax]
    · simp only [List.filter_cons, hla, decide_false, Bool.false_eq_true, ↓reduceIte, mem_cons]
      change mem x (filterGe lo rest) = _
      rw [ih]
      by_cases hax : a = x
      · subst hax; simp [hla]
      · simp [hax]

theorem filterGe_sorted (lo : Nat) {s : List Nat} (hs : isSortedNodup s = true) :
    isSortedNodup (filterGe lo s) = true := by
  rw [isSortedNodup_iff_pairwise] at hs ⊢
  exact hs.filter _

theorem mem_rangeOrd (lo hi x : Nat) :
    mem x (rangeOrd lo hi) = decide (lo ≤ x ∧ x < hi) := by
  unfold rangeOrd
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte]
    rw [Bool.eq_iff_iff, mem_iff_in, List.mem_map]
    simp only [List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - lo, by omega, by omega⟩
  · simp only [h, ↓reduceIte, mem_nil, Bool.false_eq, decide_eq_false_iff_not]
    omega

theorem rangeOrd_sorted (lo hi : Nat) :
    isSortedNodup (rangeOrd lo hi) = true := by
  rw [isSortedNodup_iff_pairwise]
  unfold rangeOrd
  split
  · refine List.pairwise_map.mpr ?_
    exact List.pairwise_lt_range.imp (fun {a b} hab => by omega)
  · simp

/-! ## `closePrefix` specification -/

private theorem closePrefixAux_spec (fuel base : Nat) (s : List Nat)
    (hs : isSortedNodup s = true) :
    let res := closePrefixAux fuel base s
    base ≤ res.1 ∧ res.1 ≤ base + fuel ∧
      (∀ x, base ≤ x ∧ x < res.1 → mem x s = true) ∧
      (res.1 < base + fuel → mem res.1 s = false) ∧
      isSortedNodup res.2 = true ∧
      (∀ x, mem x res.2 = (decide (res.1 ≤ x ∨ x < base) && mem x s)) := by
  induction fuel generalizing base s with
  | zero =>
    simp only [closePrefixAux, Nat.add_zero]
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun x hx => by omega, fun h => by omega, hs, ?_⟩
    intro x
    have : base ≤ x ∨ x < base := by omega
    simp [this]
  | succ n ih =>
    unfold closePrefixAux
    by_cases hm : mem base s = true
    · simp only [hm, ↓reduceIte]
      have hes := eraseOrd_sorted base hs
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (base + 1) (eraseOrd base s) hes
      refine ⟨by omega, by omega, ?_, ?_, h5, ?_⟩
      · intro x ⟨hl, hr⟩
        by_cases hxb : x = base
        · subst hxb; exact hm
        · have hx := h3 x ⟨by omega, hr⟩
          rw [mem_eraseOrd base x hs] at hx
          exact (Bool.and_eq_true _ _ |>.mp hx).2
      · intro hlt
        have hn := h4 (by omega)
        rw [mem_eraseOrd base _ hs] at hn
        have hne : (closePrefixAux n (base + 1) (eraseOrd base s)).1 ≠ base := by omega
        simpa [hne] using hn
      · intro x
        rw [h6 x, mem_eraseOrd base x hs]
        by_cases hxb : x = base
        · subst hxb
          have hnot : ¬ (closePrefixAux n (x + 1) (eraseOrd x s)).1 ≤ x := by omega
          simp [hnot]
        · have heq : ((closePrefixAux n (base + 1) (eraseOrd base s)).1 ≤ x ∨ x < base + 1) ↔
              ((closePrefixAux n (base + 1) (eraseOrd base s)).1 ≤ x ∨ x < base) := by omega
          simp [hxb, heq]
    · have hmf : mem base s = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, by omega, fun x hx => by omega, fun _ => trivial, hs, ?_⟩
      intro x
      have : base ≤ x ∨ x < base := by omega
      simp [this]

theorem closePrefix_spec (base limit : Nat) (s : List Nat) (hs : isSortedNodup s = true)
    (hle : base ≤ limit) :
    let res := closePrefix base limit s
    base ≤ res.1 ∧ res.1 ≤ limit ∧
      (∀ x, base ≤ x ∧ x < res.1 → mem x s = true) ∧
      (res.1 < limit → mem res.1 s = false) ∧
      isSortedNodup res.2 = true ∧
      (∀ x, mem x res.2 = (decide (res.1 ≤ x) && mem x s)) := by
  unfold closePrefix
  have hfs := filterGe_sorted base hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := closePrefixAux_spec (limit - base) base (filterGe base s) hfs
  have hadd : base + (limit - base) = limit := by omega
  rw [hadd] at h2 h4
  refine ⟨h1, h2, ?_, ?_, h5, ?_⟩
  · intro x hx
    have h := h3 x hx
    rw [mem_filterGe] at h
    exact (Bool.and_eq_true _ _ |>.mp h).2
  · intro hlt
    have h := h4 hlt
    rw [mem_filterGe] at h
    simpa [h1] using h
  · intro x
    rw [h6 x, mem_filterGe]
    by_cases hx1 : (closePrefixAux (limit - base) base (filterGe base s)).1 ≤ x
    · have hxb : base ≤ x := Nat.le_trans h1 hx1
      simp [hx1, hxb]
    · by_cases hxb : base ≤ x
      · have hnot : ¬ x < base := by omega
        simp [hx1, hxb, hnot]
      · simp [hx1, hxb]

/-! ## `decodeSackBits` and `encodeSackBits` -/

private theorem decodeSackBits_fold_spec (sackBase mask : Nat) :
    ∀ n (acc : List Nat), isSortedNodup acc = true →
      let out := (List.range n).foldl
        (fun acc k => if (mask / 2 ^ k) % 2 = 1 then insertOrd (sackBase + k) acc else acc) acc
      isSortedNodup out = true ∧
        ∀ x, mem x out =
          (mem x acc || decide (sackBase ≤ x ∧ x < sackBase + n ∧ (mask / 2 ^ (x - sackBase)) % 2 = 1)) := by
  intro n
  induction n with
  | zero =>
    intro acc hacc
    refine ⟨hacc, fun x => ?_⟩
    rw [Bool.eq_iff_iff]
    simp only [List.range_zero, List.foldl_nil, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1, h2, _⟩)
      · exact h
      · omega
  | succ n ih =>
    intro acc hacc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hmidS, hmidM⟩ := ih acc hacc
    by_cases hbit : (mask / 2 ^ n) % 2 = 1
    · simp only [hbit, ↓reduceIte]
      refine ⟨insertOrd_sorted _ hmidS, fun x => ?_⟩
      rw [mem_insertOrd, hmidM]
      by_cases hxn : x = sackBase + n
      · subst hxn
        simp [Nat.add_sub_cancel_left, hbit]
      · have heq : (sackBase ≤ x ∧ x < sackBase + (n + 1) ∧ (mask / 2 ^ (x - sackBase)) % 2 = 1) ↔
            (sackBase ≤ x ∧ x < sackBase + n ∧ (mask / 2 ^ (x - sackBase)) % 2 = 1) := by
          constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by omega, c⟩
        simp [hxn, heq]
    · simp only [hbit, ↓reduceIte]
      refine ⟨hmidS, fun x => ?_⟩
      rw [hmidM]
      have heq : (sackBase ≤ x ∧ x < sackBase + (n + 1) ∧ (mask / 2 ^ (x - sackBase)) % 2 = 1) ↔
          (sackBase ≤ x ∧ x < sackBase + n ∧ (mask / 2 ^ (x - sackBase)) % 2 = 1) := by
        constructor
        · rintro ⟨a, b, c⟩
          have hne : x ≠ sackBase + n := by
            intro heq; subst heq; rw [Nat.add_sub_cancel_left] at c; exact hbit c
          exact ⟨a, by omega, c⟩
        · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩
      simp [heq]

theorem decodeSackBits_sorted (sackBase mask : Nat) :
    isSortedNodup (decodeSackBits sackBase mask) = true :=
  (decodeSackBits_fold_spec sackBase mask 64 [] rfl).1

theorem mem_decodeSackBits (sackBase mask x : Nat) :
    mem x (decodeSackBits sackBase mask) =
      decide (sackBase ≤ x ∧ x < sackBase + 64 ∧ (mask / 2 ^ (x - sackBase)) % 2 = 1) := by
  have h := (decodeSackBits_fold_spec sackBase mask 64 [] rfl).2 x
  simpa [decodeSackBits, mem_nil] using h

private theorem encodeSackBits_fold_spec (s : List Nat) (sackBase limit : Nat) :
    ∀ n,
      let out := (List.range n).foldl
        (fun acc k => let ord := sackBase + k; if ord < limit && mem ord s then acc + 2 ^ k else acc)
        0
      out < 2 ^ n ∧
        ∀ k < n, (out / 2 ^ k) % 2 =
          if sackBase + k < limit && mem (sackBase + k) s then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp, fun k hk => by omega⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hlt, hbits⟩ := ih
    dsimp only at hlt hbits ⊢
    generalize hacc : (List.range n).foldl
      (fun acc k => if decide (sackBase + k < limit) && mem (sackBase + k) s then acc + 2 ^ k else acc)
      0 = acc at hlt hbits ⊢
    by_cases hcond : (decide (sackBase + n < limit) && mem (sackBase + n) s) = true
    · simp only [hcond, ↓reduceIte]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      refine ⟨by omega, fun k hk => ?_⟩
      by_cases hkn : k = n
      · subst hkn
        have hdiv : (acc + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt]
        simp [hdiv, hcond]
      · have hklt : k < n := by omega
        have hpow_div : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hklt)]
        have hdiv : (acc + 2 ^ n) / 2 ^ k = acc / 2 ^ k + 2 ^ (n - k) := by
          rw [hpow_div, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
        have heven : 2 ^ (n - k) % 2 = 0 := by
          have hpos : n - k ≥ 1 := by omega
          rw [show n - k = (n - k - 1) + 1 by omega, Nat.pow_succ]
          omega
        rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, hbits k hklt]
    · have hcondF : (decide (sackBase + n < limit) && mem (sackBase + n) s) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      refine ⟨by omega, fun k hk => ?_⟩
      by_cases hkn : k = n
      · subst hkn
        rw [Nat.div_eq_of_lt hlt]
        simp [hcondF]
      · exact hbits k (by omega)

theorem encodeSackBits_lt (s : List Nat) (sackBase limit : Nat) :
    encodeSackBits s sackBase limit < 2 ^ 64 :=
  (encodeSackBits_fold_spec s sackBase limit 64).1

theorem encodeSackBits_bit (s : List Nat) (sackBase limit k : Nat) (hk : k < 64) :
    (encodeSackBits s sackBase limit / 2 ^ k) % 2 =
      if sackBase + k < limit && mem (sackBase + k) s then 1 else 0 :=
  (encodeSackBits_fold_spec s sackBase limit 64).2 k hk

/-! ## Circular bitmap ring projection and wrap safety (`no_alias_after_wrap`) -/

/-- No two distinct ordinals within a window of length at most `count * 64` can alias to
the same `(word, bit)` slot in a circular bitmap of `count` 64-bit words, regardless of
how many times the window has wrapped. -/
theorem no_alias_after_wrap {lo hi x y count : Nat}
    (_hcount : 0 < count)
    (hspan : hi - lo ≤ count * 64)
    (hx1 : lo ≤ x) (hx2 : x < hi)
    (hy1 : lo ≤ y) (hy2 : y < hi)
    (hw : (x / 64) % count = (y / 64) % count)
    (hb : x % 64 = y % 64) :
    x = y := by
  have hx : x = 64 * (x / 64) + x % 64 := (Nat.div_add_mod x 64).symm
  have hy : y = 64 * (y / 64) + y % 64 := (Nat.div_add_mod y 64).symm
  by_cases hle : x / 64 ≤ y / 64
  · have hdiff_lt : y / 64 - x / 64 < count := by omega
    have hdiv_eq : y / 64 = x / 64 := by
      have hmod : (y / 64 - x / 64) % count = 0 := by
        have h1 : y / 64 = count * ((y / 64) / count) + (y / 64) % count :=
          (Nat.div_add_mod _ _).symm
        have h2 : x / 64 = count * ((x / 64) / count) + (x / 64) % count :=
          (Nat.div_add_mod _ _).symm
        rw [← hw] at h1
        have hq : (x / 64) / count ≤ (y / 64) / count := Nat.div_le_div_right hle
        have hsub : y / 64 - x / 64 = count * ((y / 64) / count - (x / 64) / count) := by
          rw [Nat.mul_sub]; omega
        rw [hsub, Nat.mul_mod_right]
      rw [Nat.mod_eq_of_lt hdiff_lt] at hmod
      omega
    omega
  · have hlt : y / 64 < x / 64 := by omega
    have hdiff_lt : x / 64 - y / 64 < count := by omega
    have hdiv_eq : x / 64 = y / 64 := by
      have hmod : (x / 64 - y / 64) % count = 0 := by
        have h1 : x / 64 = count * ((x / 64) / count) + (x / 64) % count :=
          (Nat.div_add_mod _ _).symm
        have h2 : y / 64 = count * ((y / 64) / count) + (y / 64) % count :=
          (Nat.div_add_mod _ _).symm
        rw [hw] at h1
        have hq : (y / 64) / count ≤ (x / 64) / count := Nat.div_le_div_right (Nat.le_of_lt hlt)
        have hsub : x / 64 - y / 64 = count * ((x / 64) / count - (y / 64) / count) := by
          rw [Nat.mul_sub]; omega
        rw [hsub, Nat.mul_mod_right]
      rw [Nat.mod_eq_of_lt hdiff_lt] at hmod
      omega
    omega

/-- Bit test of ordinal `ord` in a circular bitmap represented as a list of 64-bit naturals. -/
def wordBit (words : List Nat) (ord : Nat) : Bool :=
  if words.length = 0 then false
  else decide (((words[(ord / 64) % words.length]! / 2 ^ (ord % 64)) % 2) = 1)

/-- Canonical finite ordinal set projected from circular bitmap `words` over `[lo, hi)`. -/
def ringProject (words : List Nat) (lo hi : Nat) : List Nat :=
  (rangeOrd lo hi).filter (wordBit words)

theorem ringProject_sorted (words : List Nat) (lo hi : Nat) :
    isSortedNodup (ringProject words lo hi) = true := by
  rw [isSortedNodup_iff_pairwise]
  exact ((isSortedNodup_iff_pairwise _).mp (rangeOrd_sorted lo hi)).filter _

theorem mem_ringProject (words : List Nat) (lo hi x : Nat) :
    mem x (ringProject words lo hi) = (decide (lo ≤ x ∧ x < hi) && wordBit words x) := by
  unfold ringProject
  rw [Bool.eq_iff_iff]
  simp only [mem_iff_in, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  rw [← mem_iff_in, mem_rangeOrd, decide_eq_true_eq]

/-- Every set bit in `words` corresponds to an ordinal inside `[lo, hi)`. -/
def RingZeroOutside (words : List Nat) (lo hi : Nat) : Prop :=
  0 < words.length ∧ lo ≤ hi ∧ hi - lo ≤ words.length * 64 ∧
    (∀ w ∈ words, w < 2 ^ 64) ∧
    ∀ w < words.length, ∀ b < 64,
      (words[w]! / 2 ^ b) % 2 = 1 →
      ∃ ord, lo ≤ ord ∧ ord < hi ∧ (ord / 64) % words.length = w ∧ ord % 64 = b

/-! ## S1 contiguous byte frontier credit-once theorem -/

theorem frontierBytes_mono (mtu total : Nat) {a b : Nat} (hab : a ≤ b) :
    frontierBytes mtu total a ≤ frontierBytes mtu total b := by
  unfold frontierBytes
  have := Nat.mul_le_mul_right mtu hab
  omega

theorem frontierBytes_le_total (mtu total ord : Nat) :
    frontierBytes mtu total ord ≤ total :=
  Nat.min_le_right _ _

theorem onData_expected_mono {c : Config} {r : ReceiverState} {pkt : DataArrival}
    {res : ReceiverResult} (h : onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets r pkt = some res) :
    r.expectedOrd ≤ res.state.expectedOrd ∧
      res.frontierAdvance =
        frontierBytes c.sender.mtuBytes c.sender.totalBytes res.state.expectedOrd -
          frontierBytes c.sender.mtuBytes c.sender.totalBytes r.expectedOrd := by
  unfold onData at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · cases h; simp
    · split at h
      · cases h; simp
      · split at h
        · cases h; simp
        · split at h
          · cases h; simp
          · cases h
            dsimp only
            split
            · have hmono : ∀ fuel base s, base ≤ (closePrefixAux fuel base s).1 := by
                intro fuel
                induction fuel with
                | zero => intro base s; exact Nat.le_refl _
                | succ k ih =>
                  intro base s
                  unfold closePrefixAux
                  split
                  · exact Nat.le_trans (Nat.le_succ base) (ih _ _)
                  · exact Nat.le_refl _
              exact ⟨hmono _ _ _, rfl⟩
            · exact ⟨Nat.le_refl _, by simp⟩

/-- Running any sequence of valid selective data arrivals credits the contiguous byte
frontier telescopically: total credited bytes equal `frontierBytes final.expectedOrd ≤ totalBytes`,
so every byte in `[0, totalBytes)` is credited at most once (including any short tail packet). -/
def runDataSequence (c : Config) : ReceiverState → List DataArrival → Option (ReceiverState × Nat)
  | r, [] => some (r, 0)
  | r, p :: ps =>
      match onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets r p with
      | none => none
      | some res =>
          match runDataSequence c res.state ps with
          | none => none
          | some (final, rest) => some (final, res.frontierAdvance + rest)

theorem frontier_credited_at_most_once (c : Config) (r : ReceiverState)
    (pkts : List DataArrival) (final : ReceiverState) (credited : Nat)
    (h : runDataSequence c r pkts = some (final, credited)) :
    r.expectedOrd ≤ final.expectedOrd ∧
      credited = frontierBytes c.sender.mtuBytes c.sender.totalBytes final.expectedOrd -
        frontierBytes c.sender.mtuBytes c.sender.totalBytes r.expectedOrd ∧
      credited ≤ c.sender.totalBytes := by
  induction pkts generalizing r final credited with
  | nil =>
    cases h
    exact ⟨Nat.le_refl _, by simp, Nat.zero_le _⟩
  | cons p ps ih =>
    unfold runDataSequence at h
    cases h1 : onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets r p with
    | none => simp [h1] at h
    | some res =>
      simp only [h1] at h
      cases h2 : runDataSequence c res.state ps with
      | none => simp [h2] at h
      | some pair =>
        simp only [h2] at h
        cases h
        obtain ⟨hstep_le, hstep_adv⟩ := onData_expected_mono h1
        obtain ⟨hrest_le, hrest_cred, _⟩ := ih res.state pair.1 pair.2 h2
        have hm1 := frontierBytes_mono c.sender.mtuBytes c.sender.totalBytes hstep_le
        have hm2 := frontierBytes_mono c.sender.mtuBytes c.sender.totalBytes hrest_le
        have htot := frontierBytes_le_total c.sender.mtuBytes c.sender.totalBytes pair.1.expectedOrd
        refine ⟨Nat.le_trans hstep_le hrest_le, ?_, ?_⟩
        · rw [hstep_adv, hrest_cred]; omega
        · rw [hstep_adv, hrest_cred]; omega

/-- Concrete S1 reorder sequence `0, 2, 2, 1, 3` with a short 500 B tail packet:
duplicate `2` earns `0` bytes, `1` releases both `1` and `2` (`2000` B), and `3` credits `500` B. -/
theorem reorder_0_2_2_1_short_tail :
    let cfg : Config :=
      { sender :=
          { mtuBytes := 1000
            totalBytes := 3500
            rtoNs := 100000
            windowBytes := 0
            variableWindow := false
            maximumRateBps := 1000000000
            initialRateBps := 1000000000
            congestionControl := .none }
        ackSizeBytes := 64
        reorderPackets := 8
        retryLimit := 3 }
    let r0 := initialReceiver
    ∃ o0 o2a o2b o1 o3,
      onData cfg.sender.mtuBytes cfg.sender.totalBytes cfg.reorderPackets r0 ⟨0, 1000, false⟩ = some o0 ∧
      onData cfg.sender.mtuBytes cfg.sender.totalBytes cfg.reorderPackets o0.state ⟨2000, 1000, true⟩ = some o2a ∧
      onData cfg.sender.mtuBytes cfg.sender.totalBytes cfg.reorderPackets o2a.state ⟨2000, 1000, false⟩ = some o2b ∧
      onData cfg.sender.mtuBytes cfg.sender.totalBytes cfg.reorderPackets o2b.state ⟨1000, 1000, false⟩ = some o1 ∧
      onData cfg.sender.mtuBytes cfg.sender.totalBytes cfg.reorderPackets o1.state ⟨3000, 500, false⟩ = some o3 ∧
      o0.frontierAdvance = 1000 ∧
      o2a.frontierAdvance = 0 ∧
      o2b.frontierAdvance = 0 ∧
      o1.frontierAdvance = 2000 ∧
      o3.frontierAdvance = 500 ∧
      o3.state.expectedOrd = 4 ∧
      o3.state.received = [] := by
  exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SelectiveProof
