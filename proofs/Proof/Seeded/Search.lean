import Proof.Seeded.Model

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

/-- A comparison of the search as a number: one if the entry at `i` is at most the point. -/
private theorem compare_at (cum : Slice U64) (p : U64) (i : Usize) (h : i.val < cum.length) :
    ∃ c, Slice.index_usize cum i = ok c ∧
      ((core.convert.num.FromUsizeBool.from (decide (c ≤ p))).val = 1 ∧
          cum.val[i.val]!.val ≤ p.val ∨
        (core.convert.num.FromUsizeBool.from (decide (c ≤ p))).val = 0 ∧
          p.val < cum.val[i.val]!.val) := by
  obtain ⟨c, hc, cv⟩ := success (Slice.index_usize_spec cum i h)
  have cget : c.val = cum.val[i.val]!.val := by rw [cv, getElem!_pos cum.val i.val h]
  refine ⟨c, hc, ?_⟩
  rw [← cget]
  by_cases hle : c ≤ p
  · exact .inl ⟨by simp [core.convert.num.FromUsizeBool.from, hle], (UScalar.le_equiv _ _).mp hle⟩
  · refine .inr ⟨by simp [core.convert.num.FromUsizeBool.from, hle], ?_⟩
    exact Nat.lt_of_not_le fun l => hle ((UScalar.le_equiv _ _).mpr l)

/-- Of the three quarter points of the window from `b`, the point passes exactly the first `k`.
Then the answer is in the window from the last one it passes. -/
private theorem narrow (f : Nat → Nat) (len b s q k P : Nat)
    (mono : ∀ i j, i ≤ j → j < len → f i ≤ f j) (fits : 4 * q ≤ s) (inside : b + s ≤ len)
    (below : ∀ e, e < b → f e ≤ P) (above : ∀ e, b + s ≤ e → e < len → P < f e) (hk : k ≤ 3)
    (last : k = 0 ∨ f (b + k * q) ≤ P) (next : k = 3 ∨ P < f (b + (k * q + q))) (hq : 0 < q) :
    (∀ e, e < b + k * q → f e ≤ P) ∧
      ∀ e, b + k * q + (s - 3 * q) ≤ e → e < len → P < f e := by
  have kq : k * q ≤ 3 * q := Nat.mul_le_mul_right q hk
  constructor
  · intro e he
    rcases last with zero | last
    · exact below e (by subst zero; omega)
    · exact Nat.le_trans (mono e _ (by omega) (by omega)) last
  · intro e he hlen
    rcases next with three | next
    · exact above e (by subst three; omega) hlen
    · exact Nat.lt_of_lt_of_le next (mono _ e (by omega) hlen)

/-- Each step of the first loop keeps the answer in the window of `size` entries from `base`. -/
private theorem quarters_loop (cum : Slice U64) (p : U64)
    (mono : ∀ i j, i ≤ j → j < cum.length → cum.val[i]!.val ≤ cum.val[j]!.val)
    (base size : Usize) (inside : base.val + size.val ≤ cum.length)
    (below : ∀ e, e < base.val → cum.val[e]!.val ≤ p.val)
    (above : ∀ e, base.val + size.val ≤ e → e < cum.length → p.val < cum.val[e]!.val) :
    ∃ b s, seeded_matrix.expert_at_loop0 cum p base size = ok (b, s) ∧
      b.val + s.val ≤ cum.length ∧ (∀ e, e < b.val → cum.val[e]!.val ≤ p.val) ∧
      ∀ e, b.val + s.val ≤ e → e < cum.length → p.val < cum.val[e]!.val := by
  rw [seeded_matrix.expert_at_loop0.eq_def]
  by_cases h : 4 ≤ size.val
  · have ge : size ≥ 4#usize := by scalar_tac
    have room : cum.length ≤ Usize.max := by scalar_tac
    obtain ⟨q, hq, qv⟩ := success (Usize.div_spec size (y := 4#usize) (by decide))
    change q.val = size.val / 4 at qv
    obtain ⟨i, hi, iv⟩ := success (Usize.add_spec (x := base) (y := q) (by omega))
    obtain ⟨q2, hq2, q2v⟩ := success (Usize.mul_spec (x := 2#usize) (y := q) (by simp; omega))
    change q2.val = 2 * q.val at q2v
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := base) (y := q2) (by omega))
    obtain ⟨q3, hq3, q3v⟩ := success (Usize.mul_spec (x := 3#usize) (y := q) (by simp; omega))
    change q3.val = 3 * q.val at q3v
    obtain ⟨l, hl, lv⟩ := success (Usize.add_spec (x := base) (y := q3) (by omega))
    obtain ⟨c1, read1, one⟩ := compare_at cum p i (by omega)
    obtain ⟨c2, read2, two⟩ := compare_at cum p j (by omega)
    obtain ⟨c3, read3, three⟩ := compare_at cum p l (by omega)
    have m12 := mono i.val j.val (by omega) (by omega)
    have m23 := mono j.val l.val (by omega) (by omega)
    obtain ⟨n2, add2, n2v⟩ := success (Usize.add_spec
      (x := core.convert.num.FromUsizeBool.from (decide (c1 ≤ p)))
      (y := core.convert.num.FromUsizeBool.from (decide (c2 ≤ p))) (by omega))
    obtain ⟨k, add3, kv⟩ := success (Usize.add_spec (x := n2)
      (y := core.convert.num.FromUsizeBool.from (decide (c3 ≤ p))) (by omega))
    have k3 : k.val ≤ 3 := by omega
    have kq : k.val * q.val ≤ 3 * q.val := Nat.mul_le_mul_right _ k3
    obtain ⟨m, hm, mv⟩ := success (Usize.mul_spec (x := k) (y := q) (by omega))
    obtain ⟨b1, hb1, b1v⟩ := success (Usize.add_spec (x := base) (y := m) (by omega))
    obtain ⟨s1, hs1, s1v⟩ := success (Usize.sub_spec (x := size) (y := q3) (by omega))
    have s1v' : s1.val = size.val - 3 * q.val := by rw [s1v.1, q3v]
    have at1 : b1.val = base.val + k.val * q.val := by rw [b1v, mv]
    have last : k.val = 0 ∨ cum.val[base.val + k.val * q.val]!.val ≤ p.val := by
      rcases Nat.lt_or_ge k.val 1 with zero | _
      · exact .inl (by omega)
      · obtain k1 | k2 | k3 : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
        · rw [k1, Nat.one_mul, ← iv]; right; omega
        · rw [k2, ← q2v, ← jv]; right; omega
        · rw [k3, ← q3v, ← lv]; right; omega
    have next : k.val = 3 ∨ p.val < cum.val[base.val + (k.val * q.val + q.val)]!.val := by
      obtain k0 | k1 | k2 | k3 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
      · rw [k0, Nat.zero_mul, Nat.zero_add, ← iv]; right; omega
      · rw [k1, show 1 * q.val + q.val = q2.val by omega, ← jv]; right; omega
      · rw [k2, show 2 * q.val + q.val = q3.val by omega, ← lv]; right; omega
      · exact .inl k3
    obtain ⟨lo, hi'⟩ := narrow (fun e => cum.val[e]!.val) cum.length base.val size.val q.val k.val
      p.val mono (by omega) inside below above k3 last next (by omega)
    obtain ⟨b, s, run, fits⟩ := quarters_loop cum p mono b1 s1 (by omega)
      (fun e he => lo e (by omega)) (fun e he => hi' e (by omega))
    refine ⟨b, s, ?_, fits⟩
    simp only [ge, ↓reduceIte, hq, bind_ok, hi, read1, lift, hq2, hj, read2, add2, hq3, hl, read3,
      add3, hm, hb1, hs1, run]
  · have lt : ¬ size ≥ 4#usize := by scalar_tac
    exact ⟨base, size, by simp only [lt, ↓reduceIte], inside, below, above⟩
termination_by size.val
decreasing_by omega

/-- The second loop counts the entries of the window that are at most the point. Until it meets the
first greater one, `base` moves with `index`. -/
private theorem scan_loop (cum : Slice U64) (p : U64)
    (mono : ∀ i j, i ≤ j → j < cum.length → cum.val[i]!.val ≤ cum.val[j]!.val)
    (base last index : Usize) (hi : base.val ≤ index.val) (hl : index.val ≤ last.val)
    (inside : last.val ≤ cum.length)
    (below : ∀ e, e < base.val → cum.val[e]!.val ≤ p.val)
    (met : base.val = index.val ∨ p.val < cum.val[base.val]!.val)
    (above : ∀ e, last.val ≤ e → e < cum.length → p.val < cum.val[e]!.val) :
    ∃ x, seeded_matrix.expert_at_loop1 cum p base last index = ok x ∧ x.val ≤ cum.length ∧
      (∀ e, e < x.val → cum.val[e]!.val ≤ p.val) ∧
      (∀ e, x.val ≤ e → e < cum.length → p.val < cum.val[e]!.val) := by
  rw [seeded_matrix.expert_at_loop1.eq_def]
  have room : cum.length ≤ Usize.max := by scalar_tac
  by_cases h : index.val < last.val
  · have lt : index < last := by scalar_tac
    obtain ⟨c, read, one⟩ := compare_at cum p index (by omega)
    obtain ⟨b1, add, b1v⟩ := success (Usize.add_spec (x := base)
      (y := core.convert.num.FromUsizeBool.from (decide (c ≤ p))) (by omega))
    obtain ⟨i1, add1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    change i1.val = index.val + 1 at i1v
    have order := mono base.val index.val hi (by omega)
    obtain ⟨x, run, hx⟩ := scan_loop cum p mono b1 last i1 (by omega) (by omega) inside
      (by
        intro e he
        by_cases old : e < base.val
        · exact below e old
        · rw [show e = index.val by omega]; omega)
      (by
        rcases one with ⟨f, _⟩ | ⟨f, gt⟩
        · left; omega
        · right
          rw [show b1.val = base.val by omega]
          rcases met with eq | gt'
          · rw [eq]; exact gt
          · exact gt')
      above
    exact ⟨x, by simp only [lt, ↓reduceIte, read, bind_ok, lift, add, add1, run], hx⟩
  · have ge : ¬ index < last := by scalar_tac
    refine ⟨base, by simp only [ge, ↓reduceIte], by omega, below, fun e he hlen => ?_⟩
    rcases met with eq | gt
    · exact above e (by omega) hlen
    · exact Nat.lt_of_lt_of_le gt (mono base.val e he hlen)
termination_by last.val - index.val
decreasing_by omega

/-- `expert_at` is the first index whose cumulative weight exceeds the point. -/
theorem expert_at_refines (cum : Slice U64) (p : U64)
    (mono : ∀ i j, i ≤ j → j < cum.length → cum.val[i]!.val ≤ cum.val[j]!.val) :
    ∃ x, seeded_matrix.expert_at cum p = ok x ∧ x.val ≤ cum.length ∧
      (∀ e, e < x.val → cum.val[e]!.val ≤ p.val) ∧
      (∀ e, x.val ≤ e → e < cum.length → p.val < cum.val[e]!.val) := by
  have lenv : (Slice.len cum).val = cum.length := by simp [Slice.length]
  obtain ⟨b, s, run, inside, below, above⟩ := quarters_loop cum p mono 0#usize (Slice.len cum)
    (by simp [Slice.length]) (fun e he => by simp at he) (fun e he hlen => absurd he (by simp; omega))
  obtain ⟨last, add, lastv⟩ := success (Usize.add_spec (x := b) (y := s) (by scalar_tac))
  obtain ⟨x, scan, hx⟩ := scan_loop cum p mono b last b (Nat.le_refl _) (by omega) (by omega) below
    (.inl rfl) (fun e he => above e (by omega))
  exact ⟨x, by simp only [seeded_matrix.expert_at, run, bind_ok, uncurry_apply_pair, add, scan], hx⟩

end SeededProof
