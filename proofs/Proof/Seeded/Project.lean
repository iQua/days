import Proof.Seeded.Model

/-! The wire bytes and receipts of a dispatch matrix: the steps after
`dispatch_counts` in `bytes_in` and `received_copies_in`. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

private theorem max_word : U64.max + 1 = word := by
  rw [U64.max, U64.numBits]
  rfl

private theorem mul_word (x y : U64) :
    (word ≤ x.val * y.val ∧ U64.checked_mul x y = none) ∨
      (x.val * y.val < word ∧ ∃ z, U64.checked_mul x y = some z ∧ z.val = x.val * y.val) := by
  have h := U64.checked_mul_bv_spec x y
  have m := max_word
  revert h
  cases U64.checked_mul x y with
  | none => intro h; left; exact ⟨by omega, rfl⟩
  | some z => intro h; right; exact ⟨by omega, z, rfl, h.2.1⟩

private theorem add_word (x y : U64) :
    (word ≤ x.val + y.val ∧ U64.checked_add x y = none) ∨
      (x.val + y.val < word ∧ ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val) := by
  have h := U64.checked_add_bv_spec x y
  have m := max_word
  revert h
  cases U64.checked_add x y with
  | none => intro h; left; exact ⟨by omega, rfl⟩
  | some z => intro h; right; exact ⟨by omega, z, rfl, h.2.1⟩

private theorem refused {T : Type} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame seeded_matrix.Refused) (.Err ()) = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private theorem get_set_ne {α} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, h]

private theorem get_set_eq {α} [Inhabited α] (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  simp [h]

private theorem get_bang {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l[i] = l[i]! := (getElem!_pos l i h).symm

/-- One row's checked products from `target` on: a refusal at the first
overflow, otherwise each entry of the row from `target` on scaled. -/
theorem scale_row_loop_spec (b : Slice U64) (n source : Usize) (bpc : U64) (target : Usize)
    (hlen : b.length = n.val * n.val) (hs : source.val < n.val) (ht : target.val ≤ n.val) :
    ∃ r b', seeded_matrix.scale_row_loop b n source bpc target = ok (r, b') ∧
      ((∃ t, target.val ≤ t ∧ t < n.val ∧
          word ≤ b.val[source.val * n.val + t]!.val * bpc.val) → r = .Err ()) ∧
      ((∀ t, target.val ≤ t → t < n.val →
          b.val[source.val * n.val + t]!.val * bpc.val < word) →
        r = .Ok () ∧ b'.length = b.length ∧
        ∀ i, b'.val[i]!.val =
          if source.val * n.val + target.val ≤ i ∧ i < source.val * n.val + n.val then
            b.val[i]!.val * bpc.val
          else b.val[i]!.val) := by
  rw [seeded_matrix.scale_row_loop.eq_def]
  by_cases lt : target < n
  · have ltv : target.val < n.val := lt
    have rowlt : source.val * n.val + target.val < n.val * n.val := by
      have := Nat.mul_le_mul_right n.val (Nat.succ_le_of_lt hs)
      rw [Nat.succ_mul] at this
      omega
    have room : n.val * n.val ≤ Usize.max := by rw [← hlen]; scalar_tac
    obtain ⟨i, hi, iv⟩ := success (Usize.mul_spec (x := source) (y := n) (by
      have := Nat.mul_le_mul_right n.val (Nat.le_of_lt hs); omega))
    obtain ⟨pair, hp, pv⟩ := success (Usize.add_spec (x := i) (y := target) (by omega))
    have pairv : pair.val = source.val * n.val + target.val := by omega
    have pairlt : pair.val < b.length := by omega
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec b pair pairlt)
    have xget : x = b.val[source.val * n.val + target.val]! := by
      rw [xv, get_bang _ _ pairlt, pairv]
    rcases mul_word x bpc with ⟨big, none⟩ | ⟨small, z, some, zv⟩
    · refine ⟨.Err (), b, ?_, fun _ => rfl, fun all => ?_⟩
      · simp only [lt, ↓reduceIte, hi, hp, hx, bind_ok, lift, none,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, refused]
      · exact absurd (all target.val (Nat.le_refl _) ltv) (by rw [← xget]; omega)
    · obtain ⟨b1, hb1, b1v⟩ := success (Slice.update_spec b pair z pairlt)
      have len1 : b1.length = n.val * n.val := by rw [b1v]; simp [hlen]
      obtain ⟨target1, ht1, t1v⟩ := success (Usize.add_spec (x := target) (y := 1#usize) (by
        scalar_tac))
      change target1.val = target.val + 1 at t1v
      obtain ⟨r, b', run, err, done⟩ :=
        scale_row_loop_spec b1 n source bpc target1 len1 hs (by omega)
      have same : ∀ t, target1.val ≤ t → t < n.val →
          b1.val[source.val * n.val + t]! = b.val[source.val * n.val + t]! := by
        intro t h1 _
        rw [b1v, Slice.set_val_eq, get_set_ne _ _ _ _ (by omega)]
      refine ⟨r, b', ?_, ?_, ?_⟩
      · simp only [lt, ↓reduceIte, hi, hp, hx, bind_ok, lift, some,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, hb1, ht1, run]
      · rintro ⟨t, h1, h2, h3⟩
        apply err
        rcases Nat.eq_or_lt_of_le h1 with eq | gt
        · subst eq; rw [← xget] at h3; omega
        · exact ⟨t, by omega, h2, by rw [same t (by omega) h2]; exact h3⟩
      · intro all
        obtain ⟨ok1, blen, vals1⟩ := done fun t h1 h2 => by
          rw [same t h1 h2]; exact all t (by omega) h2
        refine ⟨ok1, by rw [blen, len1, hlen], fun j => ?_⟩
        rw [vals1 j]
        by_cases at_pair : j = source.val * n.val + target.val
        · subst at_pair
          have : ¬(source.val * n.val + target1.val ≤ source.val * n.val + target.val) := by omega
          simp only [this, false_and, ↓reduceIte, Nat.le_refl, true_and, b1v, Slice.set_val_eq,
            show source.val * n.val + target.val < source.val * n.val + n.val by omega]
          rw [← pairv, get_set_eq _ _ _ pairlt, zv, xget, pairv]
        · have unchanged : b1.val[j]! = b.val[j]! := by
            rw [b1v, Slice.set_val_eq, get_set_ne _ _ _ _ (by omega)]
          rw [unchanged]
          by_cases inrow : source.val * n.val + target.val ≤ j ∧ j < source.val * n.val + n.val
          · have : source.val * n.val + target1.val ≤ j ∧ j < source.val * n.val + n.val := by omega
            simp [inrow, this]
          · have : ¬(source.val * n.val + target1.val ≤ j ∧ j < source.val * n.val + n.val) := by
              omega
            simp [inrow, this]
  · have gev : n.val ≤ target.val := Nat.le_of_not_lt lt
    refine ⟨.Ok (), b, by simp only [lt, ↓reduceIte], ?_, fun _ => ⟨rfl, rfl, ?_⟩⟩
    · rintro ⟨t, h1, h2, _⟩; omega
    · intro j
      have : ¬(source.val * n.val + target.val ≤ j ∧ j < source.val * n.val + n.val) := by omega
      simp [this]
termination_by n.val - target.val
decreasing_by omega

/-- Two cells of an `n`-column row-major matrix coincide only at the same row and column. -/
private theorem cell_inj {n x y x' y' : Nat} (hy : y < n) (hy' : y' < n)
    (h : x * n + y = x' * n + y') : x = x' ∧ y = y' := by
  rcases Nat.lt_trichotomy x x' with lt | eq | gt
  · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  · subst eq; omega
  · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at this
    omega

private theorem cell_lt {n x y : Nat} (hx : x < n) (hy : y < n) : x * n + y < n * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at this
  omega

/-- Row `source` of the swap from column `target` on exchanges each cell left of
the diagonal with its mirror image. -/
theorem swap_row_loop_spec (b : Slice U64) (n source target : Usize)
    (hlen : b.length = n.val * n.val) (hs : source.val < n.val) (ht : target.val ≤ source.val) :
    ∃ b', seeded_matrix.swap_row_loop b n source target = ok b' ∧ b'.length = b.length ∧
      ∀ x y, x < n.val → y < n.val →
        b'.val[x * n.val + y]! =
          if (x = source.val ∧ target.val ≤ y ∧ y < source.val) ∨
              (y = source.val ∧ target.val ≤ x ∧ x < source.val) then b.val[y * n.val + x]!
          else b.val[x * n.val + y]! := by
  rw [seeded_matrix.swap_row_loop.eq_def]
  by_cases lt : target < source
  · have ltv : target.val < source.val := lt
    have room : n.val * n.val ≤ Usize.max := by rw [← hlen]; scalar_tac
    have tn : target.val < n.val := by omega
    have alt := cell_lt hs tn
    have clt := cell_lt tn hs
    obtain ⟨i, hi, iv⟩ := success (Usize.mul_spec (x := source) (y := n) (by
      have := Nat.mul_le_mul_right n.val (Nat.le_of_lt hs); omega))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := target) (by omega))
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.mul_spec (x := target) (y := n) (by
      have := Nat.mul_le_mul_right n.val (Nat.le_of_lt tn); omega))
    obtain ⟨i3, hi3, i3v⟩ := success (Usize.add_spec (x := i2) (y := source) (by omega))
    have av : i1.val = source.val * n.val + target.val := by omega
    have cv : i3.val = target.val * n.val + source.val := by omega
    obtain ⟨b1, hb1, len1, ga, gc, other⟩ :=
      success (core.slice.Slice.swap_spec b i1 i3 (by omega) (by omega))
    obtain ⟨t1, ht1, t1v⟩ := success (Usize.add_spec (x := target) (y := 1#usize) (by scalar_tac))
    change t1.val = target.val + 1 at t1v
    obtain ⟨b', run, blen, cells⟩ :=
      swap_row_loop_spec b1 n source t1 (by rw [len1, hlen]) hs (by omega)
    refine ⟨b', ?_, by rw [blen, len1], fun x y hx hy => ?_⟩
    · simp only [lt, ↓reduceIte, hi, hi1, hi2, hi3, hb1, ht1, bind_ok, run]
    · rw [cells x y hx hy, t1v]
      have notA : ∀ {u v}, u < n.val → v < n.val → u * n.val + v = i1.val →
          u = source.val ∧ v = target.val := fun hu hv h => cell_inj hv tn (h.trans av)
      have notC : ∀ {u v}, u < n.val → v < n.val → u * n.val + v = i3.val →
          u = target.val ∧ v = source.val := fun hu hv h => cell_inj hv hs (h.trans cv)
      by_cases p1 : x = source.val ∧ y = target.val
      · have n1 : ¬((x = source.val ∧ target.val + 1 ≤ y ∧ y < source.val) ∨
            (y = source.val ∧ target.val + 1 ≤ x ∧ x < source.val)) := by omega
        have c0 : (x = source.val ∧ target.val ≤ y ∧ y < source.val) ∨
            (y = source.val ∧ target.val ≤ x ∧ x < source.val) := by omega
        simp only [n1, c0, ↓reduceIte]
        rw [p1.1, p1.2, ← av, ga, cv]
      · by_cases p2 : x = target.val ∧ y = source.val
        · have n1 : ¬((x = source.val ∧ target.val + 1 ≤ y ∧ y < source.val) ∨
              (y = source.val ∧ target.val + 1 ≤ x ∧ x < source.val)) := by omega
          have c0 : (x = source.val ∧ target.val ≤ y ∧ y < source.val) ∨
              (y = source.val ∧ target.val ≤ x ∧ x < source.val) := by omega
          simp only [n1, c0, ↓reduceIte]
          rw [p2.1, p2.2, ← cv, gc, av]
        · have same : ((x = source.val ∧ target.val + 1 ≤ y ∧ y < source.val) ∨
              (y = source.val ∧ target.val + 1 ≤ x ∧ x < source.val)) ↔
              ((x = source.val ∧ target.val ≤ y ∧ y < source.val) ∨
              (y = source.val ∧ target.val ≤ x ∧ x < source.val)) := by omega
          have k1 : x * n.val + y ≠ i1.val := fun h => p1 (notA hx hy h)
          have k2 : x * n.val + y ≠ i3.val := fun h => p2 (notC hx hy h)
          have k3 : y * n.val + x ≠ i1.val := fun h => p2 (by have := notA hy hx h; omega)
          have k4 : y * n.val + x ≠ i3.val := fun h => p1 (by have := notC hy hx h; omega)
          rw [other _ k1 k2, other _ k3 k4]
          by_cases c : (x = source.val ∧ target.val ≤ y ∧ y < source.val) ∨
              (y = source.val ∧ target.val ≤ x ∧ x < source.val)
          · rw [ite_eq_left (same.mpr c), ite_eq_left c]
          · rw [ite_eq_right (fun h => c (same.mp h)), ite_eq_right c]
  · refine ⟨b, by simp only [lt, ↓reduceIte], rfl, fun x y _ _ => ?_⟩
    have : ¬((x = source.val ∧ target.val ≤ y ∧ y < source.val) ∨
        (y = source.val ∧ target.val ≤ x ∧ x < source.val)) := by
      have : source.val ≤ target.val := Nat.le_of_not_lt lt
      omega
    simp [this]
termination_by source.val - target.val
decreasing_by omega

/-- After the rows before `source`, the leading square block is transposed. -/
theorem transpose_loop_spec (b : Slice U64) (n source : Usize)
    (hlen : b.length = n.val * n.val) (hs : source.val ≤ n.val) :
    ∃ b', seeded_matrix.transpose_loop b n source = ok b' ∧ b'.length = b.length ∧
      ∀ x y, x < n.val → y < n.val →
        b'.val[x * n.val + y]! =
          if source.val ≤ x ∨ source.val ≤ y then b.val[y * n.val + x]!
          else b.val[x * n.val + y]! := by
  rw [seeded_matrix.transpose_loop.eq_def]
  by_cases lt : source < n
  · have ltv : source.val < n.val := lt
    obtain ⟨b1, run1, len1, cells1⟩ :=
      swap_row_loop_spec b n source 0#usize hlen ltv (Nat.zero_le _)
    obtain ⟨s1, hs1, s1v⟩ := success (Usize.add_spec (x := source) (y := 1#usize) (by scalar_tac))
    change s1.val = source.val + 1 at s1v
    obtain ⟨b', run, blen, cells⟩ :=
      transpose_loop_spec b1 n s1 (by rw [len1, hlen]) (by omega)
    refine ⟨b', ?_, by rw [blen, len1], fun x y hx hy => ?_⟩
    · simp only [lt, ↓reduceIte, seeded_matrix.swap_row, run1, hs1, bind_ok, run]
    · rw [cells x y hx hy, s1v]
      have z : (0#usize).val = 0 := rfl
      by_cases c : source.val + 1 ≤ x ∨ source.val + 1 ≤ y
      · simp only [c, ↓reduceIte]
        rw [cells1 y x hy hx, z]
        have : ¬((y = source.val ∧ 0 ≤ x ∧ x < source.val) ∨
            (x = source.val ∧ 0 ≤ y ∧ y < source.val)) := by omega
        simp only [this, ↓reduceIte]
        have : source.val ≤ x ∨ source.val ≤ y := by omega
        simp [this]
      · simp only [c, ↓reduceIte]
        rw [cells1 x y hx hy, z]
        by_cases d : (x = source.val ∧ 0 ≤ y ∧ y < source.val) ∨
            (y = source.val ∧ 0 ≤ x ∧ x < source.val)
        · simp only [d, ↓reduceIte]
          have : source.val ≤ x ∨ source.val ≤ y := by omega
          simp [this]
        · simp only [d, ↓reduceIte]
          by_cases e : source.val ≤ x ∨ source.val ≤ y
          · have : x = source.val ∧ y = source.val := by omega
            simp only [e, ↓reduceIte]
            rw [this.1, this.2]
          · simp [e]
  · refine ⟨b, by simp only [lt, ↓reduceIte], rfl, fun x y hx hy => ?_⟩
    have : ¬(source.val ≤ x ∨ source.val ≤ y) := by
      have : n.val ≤ source.val := Nat.le_of_not_lt lt
      omega
    simp [this]
termination_by n.val - source.val
decreasing_by omega

/-- `transpose` mirrors every cell. -/
theorem transpose_spec (b : Slice U64) (n : Usize) (hlen : b.length = n.val * n.val) :
    ∃ b', seeded_matrix.transpose b n = ok b' ∧ b'.length = b.length ∧
      ∀ x y, x < n.val → y < n.val → b'.val[x * n.val + y]! = b.val[y * n.val + x]! := by
  obtain ⟨b', run, len, cells⟩ := transpose_loop_spec b n 0#usize hlen (Nat.zero_le _)
  refine ⟨b', run, len, fun x y hx hy => ?_⟩
  rw [cells x y hx hy]
  simp

private theorem row_range {n x y source : Nat} (hy : y < n) :
    (source * n ≤ x * n + y ∧ x * n + y < source * n + n) ↔ x = source := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy x source with lt | eq | gt
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this
      omega
    · exact eq
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at this
      omega
  · rintro rfl
    omega

/-- `scale_row` turns row `source` into its wire bytes: zero on the diagonal and
the checked product elsewhere, refusing at an overflow. -/
theorem scale_row_spec (b : Slice U64) (n source : Usize) (bpc : U64)
    (hlen : b.length = n.val * n.val) (hs : source.val < n.val) :
    ∃ r b', seeded_matrix.scale_row b n source bpc = ok (r, b') ∧
      ((∃ t, t < n.val ∧
          word ≤ (if t = source.val then 0 else b.val[source.val * n.val + t]!.val) * bpc.val) →
        r = .Err ()) ∧
      ((∀ t, t < n.val →
          (if t = source.val then 0 else b.val[source.val * n.val + t]!.val) * bpc.val < word) →
        r = .Ok () ∧ b'.length = b.length ∧
        ∀ x y, x < n.val → y < n.val →
          b'.val[x * n.val + y]!.val =
            if x = source.val then
              (if y = source.val then 0 else b.val[source.val * n.val + y]!.val) * bpc.val
            else b.val[x * n.val + y]!.val) := by
  have room : n.val * n.val ≤ Usize.max := by rw [← hlen]; scalar_tac
  obtain ⟨i, hi, iv⟩ := success (Usize.mul_spec (x := source) (y := n) (by
    have := Nat.mul_le_mul_right n.val (Nat.le_of_lt hs); omega))
  have dlt := cell_lt hs hs
  obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := source) (by omega))
  have dv : i1.val = source.val * n.val + source.val := by omega
  have i1lt : i1.val < b.val.length := by
    have : b.val.length = b.length := rfl
    omega
  obtain ⟨s, hs1, sv⟩ := success (Slice.update_spec b i1 0#u64 i1lt)
  have slen : s.length = n.val * n.val := by rw [sv]; simp [hlen]
  have srow : ∀ t, t < n.val → s.val[source.val * n.val + t]!.val =
      if t = source.val then 0 else b.val[source.val * n.val + t]!.val := by
    intro t ht
    rw [sv, Slice.set_val_eq]
    by_cases e : t = source.val
    · rw [ite_eq_left e, e, ← dv, get_set_eq _ _ _ i1lt]
      rfl
    · rw [ite_eq_right e, get_set_ne _ _ _ _ (by omega)]
  obtain ⟨r, b', run, err, done⟩ :=
    scale_row_loop_spec s n source bpc 0#usize slen hs (Nat.zero_le _)
  refine ⟨r, b', ?_, ?_, ?_⟩
  · simp only [seeded_matrix.scale_row, hi, hi1, hs1, bind_ok, run]
  · rintro ⟨t, ht, big⟩
    exact err ⟨t, Nat.zero_le _, ht, by rw [srow t ht]; exact big⟩
  · intro all
    obtain ⟨ok1, blen, cells⟩ := done fun t _ ht => by rw [srow t ht]; exact all t ht
    refine ⟨ok1, by rw [blen, slen, hlen], fun x y hx hy => ?_⟩
    rw [cells (x * n.val + y)]
    have z : (0#usize).val = 0 := rfl
    rw [z, Nat.add_zero]
    by_cases e : x = source.val
    · rw [ite_eq_left ((row_range hy).mpr e), ite_eq_left e, e, srow y hy]
    · rw [ite_eq_right (fun h => e ((row_range hy).mp h)), ite_eq_right e, sv, Slice.set_val_eq,
        get_set_ne _ _ _ _ (by
          intro h
          rw [dv] at h
          exact e (cell_inj hs hy h).1.symm)]

private theorem vals_get (xs : List U64) (i : Nat) : (vals xs)[i]! = xs[i]!.val := by
  by_cases h : i < xs.length
  · simp [vals, getElem!_pos, h]
  · simp [vals, h]

private theorem cell_div {n x y : Nat} (hy : y < n) : (x * n + y) / n = x := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, Nat.zero_add]

private theorem cell_mod {n x y : Nat} (hy : y < n) : (x * n + y) % n = y := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

/-- A row-major list of `n * n` words is determined by its cells. -/
private theorem cells_eq (l : List U64) (n : Nat) (f : Nat → Nat) (len : l.length = n * n)
    (cells : ∀ x y, x < n → y < n → l[x * n + y]!.val = f (x * n + y)) :
    vals l = (List.range (n * n)).map f := by
  apply List.ext_getElem
  · simp [vals, len]
  · intro i h1 h2
    have npos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with z | p
      · subst z; simp [vals, len] at h1
      · exact p
    have hi : i < n * n := by simpa [vals, len] using h1
    have hx : i / n < n := by rw [Nat.div_lt_iff_lt_mul npos]; exact hi
    have hy : i % n < n := Nat.mod_lt _ npos
    have dec : i / n * n + i % n = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i n
    have := cells (i / n) (i % n) hx hy
    rw [dec] at this
    simp only [List.getElem_map, List.getElem_range, vals]
    rw [← this, getElem!_pos l i (by simpa [vals] using h1)]

/-- The wire bytes of the pair `(x, y)`: no bytes to itself, otherwise its copies
times the bytes per copy. -/
def entry (c : List Nat) (n bpc x y : Nat) : Nat := if x = y then 0 else c[x * n + y]! * bpc

private theorem wire_unfold (p : Params) (n : Nat) (c : List Nat) :
    wire p n c =
      if ((List.range n).any fun s => (List.range n).any fun t =>
          decide (word ≤ entry c n p.bytesPerCopy s t)) then none
      else some ((List.range (n * n)).map fun i =>
        if p.transpose then entry c n p.bytesPerCopy (i % n) (i / n)
        else entry c n p.bytesPerCopy (i / n) (i % n)) := rfl

private theorem any_cells (n : Nat) (f : Nat → Nat → Prop) [DecidableRel f] :
    ((List.range n).any fun s => (List.range n).any fun t => decide (f s t)) = true ↔
      ∃ x y, x < n ∧ y < n ∧ f x y := by
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, y, hx, hy, h⟩
  · rintro ⟨x, y, hx, hy, h⟩; exact ⟨x, hx, y, hy, h⟩

private theorem wire_none (p : Params) (n : Nat) (c : List Nat)
    (h : ∃ x y, x < n ∧ y < n ∧ word ≤ entry c n p.bytesPerCopy x y) : wire p n c = none := by
  rw [wire_unfold, (any_cells n _).mpr h]
  rfl

private theorem wire_some (p : Params) (n : Nat) (c : List Nat)
    (h : ∀ x y, x < n → y < n → entry c n p.bytesPerCopy x y < word) :
    wire p n c = some ((List.range (n * n)).map fun i =>
      if p.transpose then entry c n p.bytesPerCopy (i % n) (i / n)
      else entry c n p.bytesPerCopy (i / n) (i % n)) := by
  have : ((List.range n).any fun s => (List.range n).any fun t =>
      decide (word ≤ entry c n p.bytesPerCopy s t)) = false := by
    cases hb : ((List.range n).any fun s => (List.range n).any fun t =>
      decide (word ≤ entry c n p.bytesPerCopy s t))
    · rfl
    · obtain ⟨x, y, hx, hy, big⟩ := (any_cells n _).mp hb
      exact absurd (h x y hx hy) (Nat.not_lt.mpr big)
  rw [wire_unfold, this]
  rfl

/-- The scaling loop from row `k` on, given rows before `k` already scaled
without overflow and the rest still copy counts `c`. -/
theorem bytes_loop_from (self : seeded_matrix.SeededAllToAll) (bytes : alloc.vec.Vec U64)
    (n k : Usize) (c : List Nat) (hk : k.val ≤ n.val) (hlen : bytes.length = n.val * n.val)
    (cells : ∀ x y, x < n.val → y < n.val → bytes.val[x * n.val + y]!.val =
      if x < k.val then entry c n.val self.bytes_per_copy.val x y else c[x * n.val + y]!)
    (fine : ∀ x y, x < k.val → y < n.val → entry c n.val self.bytes_per_copy.val x y < word) :
    ∃ res, seeded_matrix.SeededAllToAll.bytes_in_loop self bytes n k = ok res ∧
      Exact res (wire (params self) n.val c) := by
  rw [seeded_matrix.SeededAllToAll.bytes_in_loop.eq_def]
  have bpc : (params self).bytesPerCopy = self.bytes_per_copy.val := rfl
  by_cases lt : k < n
  · have ltv : k.val < n.val := lt
    have slen : bytes.slice.length = n.val * n.val := hlen
    obtain ⟨r, b', run, err, done⟩ := scale_row_spec bytes.slice n k self.bytes_per_copy slen ltv
    -- The row being scaled still holds its copy counts.
    have row : ∀ t, t < n.val →
        (if t = k.val then 0 else bytes.slice.val[k.val * n.val + t]!.val) *
          self.bytes_per_copy.val = entry c n.val self.bytes_per_copy.val k.val t := by
      intro t ht
      have := cells k.val t ltv ht
      simp only [Nat.lt_irrefl, ↓reduceIte] at this
      unfold entry
      by_cases e : t = k.val
      · simp [e]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
        change bytes.val[k.val * n.val + t]!.val * _ = _
        rw [this]
    by_cases over : ∃ t, t < n.val ∧ word ≤ entry c n.val self.bytes_per_copy.val k.val t
    · have rerr := err (by
        obtain ⟨t, ht, big⟩ := over
        exact ⟨t, ht, by rw [row t ht]; exact big⟩)
      refine ⟨.Err (), ?_, ?_⟩
      · simp [lt, lift, alloc.vec.Vec.deref_mut, run, rerr,
          core.result.Result.Insts.CoreOpsTry.branch, refused]
      · rw [wire_none]
        · trivial
        · obtain ⟨t, ht, big⟩ := over
          exact ⟨k.val, t, ltv, ht, by rw [bpc]; exact big⟩
    · have all : ∀ t, t < n.val → entry c n.val self.bytes_per_copy.val k.val t < word :=
        fun t ht => Nat.lt_of_not_le fun big => over ⟨t, ht, big⟩
      obtain ⟨rok, blen, bcells⟩ := done fun t ht => by rw [row t ht]; exact all t ht
      obtain ⟨k1, hk1, k1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      change k1.val = k.val + 1 at k1v
      obtain ⟨res, rec, exact⟩ := bytes_loop_from self { slice := b' } n k1 c (by omega)
        (by change b'.length = _; rw [blen, slen])
        (fun x y hx hy => by
          change b'.val[x * n.val + y]!.val = _
          rw [bcells x y hx hy, k1v]
          by_cases e : x = k.val
          · rw [ite_eq_left e, ite_eq_left (by omega : x < k.val + 1), e, ← row y hy]
          · rw [ite_eq_right e]
            change bytes.val[x * n.val + y]!.val = _
            rw [cells x y hx hy]
            by_cases xl : x < k.val
            · rw [ite_eq_left xl, ite_eq_left (by omega : x < k.val + 1)]
            · rw [ite_eq_right xl, ite_eq_right (by omega : ¬x < k.val + 1)])
        (fun x y hx hy => by
          rw [k1v] at hx
          by_cases e : x = k.val
          · rw [e]; exact all y hy
          · exact fine x y (by omega) hy)
      refine ⟨res, ?_, exact⟩
      simp [lt, lift, alloc.vec.Vec.deref_mut, run, rok, hk1, rec,
        core.result.Result.Insts.CoreOpsTry.branch]
  · have kn : k.val = n.val := by have := Nat.le_of_not_lt lt; omega
    have all : ∀ x y, x < n.val → y < n.val →
        entry c n.val (params self).bytesPerCopy x y < word := by
      intro x y hx hy; rw [bpc]; exact fine x y (by omega) hy
    rw [wire_some _ _ _ all]
    have done : ∀ x y, x < n.val → y < n.val →
        bytes.val[x * n.val + y]!.val = entry c n.val self.bytes_per_copy.val x y := by
      intro x y hx hy
      rw [cells x y hx hy, ite_eq_left (by omega : x < k.val)]
    cases tr : self.transpose
    · refine ⟨.Ok bytes, by simp only [lt, ↓reduceIte, Bool.false_eq_true], ?_⟩
      have ptr : (params self).transpose = false := tr
      show vals bytes.val = _
      simp only [ptr, Bool.false_eq_true, ↓reduceIte]
      apply cells_eq _ _ _ hlen
      intro x y hx hy
      rw [done x y hx hy, cell_div hy, cell_mod hy, bpc]
    · have slen : bytes.slice.length = n.val * n.val := hlen
      obtain ⟨b', run, blen, mirror⟩ := transpose_spec bytes.slice n slen
      refine ⟨.Ok { slice := b' }, ?_, ?_⟩
      · simp [lt, lift, alloc.vec.Vec.deref_mut, run]
      · have ptr : (params self).transpose = true := tr
        show vals b'.val = _
        simp only [ptr, ↓reduceIte]
        apply cells_eq _ _ _ (by change b'.length = _; rw [blen]; exact slen)
        intro x y hx hy
        rw [mirror x y hx hy, cell_div hy, cell_mod hy, bpc]
        exact done y x hy hx
termination_by n.val - k.val
decreasing_by omega

/-- `bytes_in` after `dispatch_counts`: exactly the specified wire bytes of the
counts, or a refusal exactly when one of them overflows. -/
theorem bytes_loop_refines (self : seeded_matrix.SeededAllToAll) (counts : alloc.vec.Vec U64)
    (n : Usize) (hlen : counts.length = n.val * n.val) :
    ∃ res, seeded_matrix.SeededAllToAll.bytes_in_loop self counts n 0#usize = ok res ∧
      Exact res (wire (params self) n.val (vals counts.val)) :=
  bytes_loop_from self counts n 0#usize (vals counts.val) (Nat.zero_le _) hlen
    (fun x y _ _ => by
      have : ¬x < (0#usize).val := Nat.not_lt_zero x
      rw [ite_eq_right this, vals_get])
    (fun x _ hx => absurd hx (Nat.not_lt_zero x))

/-- One row added to the receipts from `target` on: a refusal at the first
overflowing sum, otherwise each receipt from `target` on increased. -/
theorem add_row_loop_spec (rec counts : Slice U64) (row target : Usize)
    (hc : row.val + rec.length ≤ counts.length) (ht : target.val ≤ rec.length) :
    ∃ r rec', seeded_matrix.add_row_loop rec counts row target = ok (r, rec') ∧
      ((∃ t, target.val ≤ t ∧ t < rec.length ∧
          word ≤ rec.val[t]!.val + counts.val[row.val + t]!.val) → r = .Err ()) ∧
      ((∀ t, target.val ≤ t → t < rec.length →
          rec.val[t]!.val + counts.val[row.val + t]!.val < word) →
        r = .Ok () ∧ rec'.length = rec.length ∧
        ∀ t, rec'.val[t]!.val =
          if target.val ≤ t ∧ t < rec.length then rec.val[t]!.val + counts.val[row.val + t]!.val
          else rec.val[t]!.val) := by
  rw [seeded_matrix.add_row_loop.eq_def]
  by_cases lt : target < Slice.len rec
  · have ltv : target.val < rec.length := by have := lt; scalar_tac
    have recl : rec.val.length = rec.length := rfl
    have cl : counts.val.length = counts.length := rfl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec rec target ltv)
    have xget : x = rec.val[target.val]! := by rw [xv, get_bang _ _ (by omega)]
    have cmax : counts.length ≤ Usize.max := by scalar_tac
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := row) (y := target) (by omega))
    have i2lt : i2.val < counts.val.length := by omega
    obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec counts i2 i2lt)
    have yget : y = counts.val[row.val + target.val]! := by rw [yv, get_bang _ _ i2lt, i2v]
    rcases add_word x y with ⟨big, hn⟩ | ⟨small, z, hs, zv⟩
    · refine ⟨.Err (), rec, ?_, fun _ => rfl, fun all => ?_⟩
      · simp [lt, hx, hi2, hy, lift, hn, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, refused]
      · exact absurd (all target.val (Nat.le_refl _) ltv) (by rw [← xget, ← yget]; omega)
    · obtain ⟨r1, hr1, r1v⟩ := success (Slice.update_spec rec target z (by omega))
      have len1 : r1.length = rec.length := by rw [r1v]; simp
      obtain ⟨t1, ht1, t1v⟩ := success (Usize.add_spec (x := target) (y := 1#usize) (by
        scalar_tac))
      change t1.val = target.val + 1 at t1v
      obtain ⟨r, rec', run, err, done⟩ :=
        add_row_loop_spec r1 counts row t1 (by rw [len1]; exact hc) (by omega)
      have same : ∀ t, target.val < t → r1.val[t]! = rec.val[t]! := by
        intro t h
        rw [r1v, Slice.set_val_eq, get_set_ne _ _ _ _ (by omega)]
      refine ⟨r, rec', ?_, ?_, ?_⟩
      · simp [lt, hx, hi2, hy, lift, hs, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, hr1, ht1, run]
      · rintro ⟨t, h1, h2, h3⟩
        apply err
        rcases Nat.eq_or_lt_of_le h1 with eq | gt
        · subst eq; rw [← xget, ← yget] at h3; omega
        · exact ⟨t, by omega, by rw [len1]; exact h2, by rw [same t gt]; exact h3⟩
      · intro all
        obtain ⟨ok1, rlen, vals1⟩ := done fun t h1 h2 => by
          rw [same t (by omega)]; exact all t (by omega) (by rw [len1] at h2; exact h2)
        refine ⟨ok1, by rw [rlen, len1], fun t => ?_⟩
        rw [vals1 t, len1]
        by_cases at_t : t = target.val
        · subst at_t
          have : ¬(target.val + 1 ≤ target.val ∧ target.val < rec.length) := by omega
          rw [t1v, ite_eq_right this, ite_eq_left ⟨Nat.le_refl _, ltv⟩, r1v, Slice.set_val_eq,
            get_set_eq _ _ _ (by omega), zv, xget, yget]
        · have unchanged : r1.val[t]! = rec.val[t]! := by
            rw [r1v, Slice.set_val_eq, get_set_ne _ _ _ _ (Ne.symm at_t)]
          rw [unchanged, t1v]
          by_cases inr : target.val ≤ t ∧ t < rec.length
          · rw [ite_eq_left (by omega : target.val + 1 ≤ t ∧ t < rec.length), ite_eq_left inr]
          · rw [ite_eq_right (by omega : ¬(target.val + 1 ≤ t ∧ t < rec.length)),
              ite_eq_right inr]
  · have gev : rec.length ≤ target.val := by
      have : ¬target.val < (Slice.len rec).val := lt
      rw [Slice.len_val] at this
      omega
    refine ⟨.Ok (), rec, by simp only [lt, ↓reduceIte], ?_, fun _ => ⟨rfl, rfl, ?_⟩⟩
    · rintro ⟨t, h1, h2, _⟩; omega
    · intro t
      have : ¬(target.val ≤ t ∧ t < rec.length) := by omega
      simp [this]
termination_by rec.length - target.val
decreasing_by omega

/-- Column `t`'s copies over the first `k` sources. -/
def partialColumn (c : List Nat) (n k t : Nat) : Nat := ((List.range k).map fun s => c[s * n + t]!).sum

private theorem partial_succ (c : List Nat) (n k t : Nat) :
    partialColumn c n (k + 1) t = partialColumn c n k t + c[k * n + t]! := by
  simp [partialColumn, List.range_succ]

private theorem partial_mono (c : List Nat) (n t : Nat) {k m : Nat} (h : k ≤ m) :
    partialColumn c n k t ≤ partialColumn c n m t := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · rw [eq]
    · rw [partial_succ]; have := ih (by omega); omega

private theorem columns_unfold (n : Nat) (c : List Nat) :
    columns n c =
      if ((List.range n).any fun t => decide (word ≤ partialColumn c n n t)) then none
      else some ((List.range n).map fun t => partialColumn c n n t) := rfl

/-- The receipts loop from source `k` on, given the receipts so far are the
column sums over the sources before `k`. -/
theorem received_from (counts : alloc.vec.Vec U64) (n k : Usize) (received : alloc.vec.Vec U64)
    (hk : k.val ≤ n.val) (hlen : counts.length = n.val * n.val) (hr : received.length = n.val)
    (sums : ∀ t, t < n.val →
      received.val[t]!.val = partialColumn (vals counts.val) n.val k.val t) :
    ∃ res, seeded_matrix.SeededAllToAll.received_copies_in_loop counts n received k = ok res ∧
      Exact res (columns n.val (vals counts.val)) := by
  rw [seeded_matrix.SeededAllToAll.received_copies_in_loop.eq_def]
  by_cases lt : k < n
  · have ltv : k.val < n.val := lt
    have cmax : counts.length ≤ Usize.max := by scalar_tac
    have rowfit : k.val * n.val + n.val ≤ n.val * n.val := by
      have := Nat.mul_le_mul_right n.val (Nat.succ_le_of_lt ltv)
      rw [Nat.succ_mul] at this
      exact this
    obtain ⟨i, hi, iv⟩ := success (Usize.mul_spec (x := k) (y := n) (by
      have := Nat.mul_le_mul_right n.val (Nat.le_of_lt ltv); omega))
    have dval : (alloc.vec.Vec.deref counts).val = counts.val := by simp [alloc.vec.Vec.deref]
    have dlen : (alloc.vec.Vec.deref counts).length = n.val * n.val := by
      change (alloc.vec.Vec.deref counts).val.length = _
      rw [dval]; exact hlen
    have dget : ∀ j : Nat, (alloc.vec.Vec.deref counts).val[j]! = counts.val[j]! := fun j => by
      rw [dval]
    have rlen : received.slice.length = n.val := hr
    obtain ⟨r, rec', run, err, done⟩ := add_row_loop_spec received.slice
      (alloc.vec.Vec.deref counts) i 0#usize (by rw [rlen, dlen, iv]; exact rowfit)
      (Nat.zero_le _)
    have step : ∀ t, t < n.val →
        received.slice.val[t]!.val + (alloc.vec.Vec.deref counts).val[i.val + t]!.val =
          partialColumn (vals counts.val) n.val (k.val + 1) t := by
      intro t ht
      rw [partial_succ, dget, iv, ← sums t ht, vals_get]
      rfl
    by_cases over : ∃ t, t < n.val ∧ word ≤ partialColumn (vals counts.val) n.val (k.val + 1) t
    · have rerr := err (by
        obtain ⟨t, ht, big⟩ := over
        exact ⟨t, Nat.zero_le _, by rw [rlen]; exact ht, by rw [step t ht]; exact big⟩)
      refine ⟨.Err (), ?_, ?_⟩
      · simp [lt, lift, alloc.vec.Vec.deref_mut, hi, seeded_matrix.add_row, run, rerr,
          core.result.Result.Insts.CoreOpsTry.branch, refused]
      · obtain ⟨t, ht, big⟩ := over
        have : ((List.range n.val).any fun t =>
            decide (word ≤ partialColumn (vals counts.val) n.val n.val t)) = true := by
          simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
          exact ⟨t, ht, Nat.le_trans big (partial_mono _ _ _ (by omega))⟩
        rw [columns_unfold, this]
        trivial
    · have all : ∀ t, t < n.val →
          partialColumn (vals counts.val) n.val (k.val + 1) t < word :=
        fun t ht => Nat.lt_of_not_le fun big => over ⟨t, ht, big⟩
      obtain ⟨rok, len', vals'⟩ := done fun t _ ht => by
        rw [rlen] at ht; rw [step t ht]; exact all t ht
      obtain ⟨k1, hk1, k1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      change k1.val = k.val + 1 at k1v
      obtain ⟨res, rec, exact⟩ := received_from counts n k1 { slice := rec' } (by omega) hlen
        (by change rec'.length = _; rw [len', rlen])
        (fun t ht => by
          change rec'.val[t]!.val = _
          rw [vals' t, rlen, ite_eq_left ⟨Nat.zero_le _, ht⟩, step t ht, k1v])
      refine ⟨res, ?_, exact⟩
      simp [lt, lift, alloc.vec.Vec.deref_mut, hi, seeded_matrix.add_row, run, rok,
        core.result.Result.Insts.CoreOpsTry.branch, hk1, rec]
  · have kn : k.val = n.val := by have := Nat.le_of_not_lt lt; omega
    have bounded : ∀ t, t < n.val → partialColumn (vals counts.val) n.val n.val t < word := by
      intro t ht
      have e := sums t ht
      rw [kn] at e
      rw [← e]
      have : received.val[t]!.val ≤ U64.max := by scalar_tac
      have := max_word
      omega
    have : ((List.range n.val).any fun t =>
        decide (word ≤ partialColumn (vals counts.val) n.val n.val t)) = false := by
      cases hb : ((List.range n.val).any fun t =>
          decide (word ≤ partialColumn (vals counts.val) n.val n.val t))
      · rfl
      · simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hb
        obtain ⟨t, ht, big⟩ := hb
        exact absurd (bounded t ht) (Nat.not_lt.mpr big)
    refine ⟨.Ok received, by simp only [lt, ↓reduceIte], ?_⟩
    rw [columns_unfold, this]
    show vals received.val = _
    apply List.ext_getElem
    · simp [vals, hr]
    · intro t h1 h2
      have ht : t < n.val := by simpa [vals, hr] using h1
      have e := sums t ht
      rw [kn] at e
      simp only [vals, List.getElem_map, List.getElem_range] at e ⊢
      rw [← e, getElem!_pos received.val t (by simpa [vals] using h1)]
termination_by n.val - k.val
decreasing_by omega

/-- `received_copies_in` after `dispatch_counts`: exactly the specified column
sums, or a refusal exactly when one of them overflows. -/
theorem received_loop_refines (counts : alloc.vec.Vec U64) (n : Usize)
    (received : alloc.vec.Vec U64) (hlen : counts.length = n.val * n.val)
    (hr : received.length = n.val) (zero : ∀ x ∈ received.val, x.val = 0) :
    ∃ res, seeded_matrix.SeededAllToAll.received_copies_in_loop counts n received 0#usize = ok res ∧
      Exact res (columns n.val (vals counts.val)) :=
  received_from counts n 0#usize received (Nat.zero_le _) hlen hr fun t ht => by
    have : received.val[t]! ∈ received.val := by
      rw [getElem!_pos received.val t (by simp [hr]; exact ht)]
      exact List.getElem_mem _
    rw [zero _ this]
    rfl

/-- Resizing an empty vector with zeros gives `n` zeros. -/
theorem resize_zeros (v : alloc.vec.Vec U64) (n : Usize) (empty : v.length = 0) :
    ∃ w, alloc.vec.Vec.resize core.clone.CloneU64 v n 0#u64 = ok w ∧ w.length = n.val ∧
      ∀ x ∈ w.val, x.val = 0 := by
  obtain ⟨w, hw, wv⟩ := success (alloc.vec.Vec.resize_spec core.clone.CloneU64 v n 0#u64 rfl)
  have nil : v.val = [] := List.eq_nil_of_length_eq_zero empty
  refine ⟨w, hw, by simp [wv, nil], fun x hx => ?_⟩
  rw [wv, nil] at hx
  simp [List.resize] at hx
  rw [hx.2]
  rfl

end SeededProof
