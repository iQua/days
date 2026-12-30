import Proof.Sack.Ring

/-!
# Finding, joining and dropping ranges

The three walks over a ring, as facts about its list. `gaps` counts the octets that no range has.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec

/-- Octets of `[a, stop)` below `limit` in no range of an ascending list. -/
def gaps (limit stop : ℕ) : ℕ → List Range → ℕ
  | a, [] => min stop limit - a
  | a, r :: rs => (min r.1 limit - a) + gaps limit stop r.2 rs

theorem sat_sub_val (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := x.hBounds
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val]
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := x.bv.isLt
  omega

theorem part_below_spec (a b l : U64) :
    ∃ n, sack.ring.part_below a b l = ok n ∧ n.val = min b.val l.val - a.val := by
  refine ⟨_, by simp only [sack.ring.part_below, lift, bind_ok]; rfl, ?_⟩
  rw [sat_sub_val, core.cmp.impls.OrdU64.min_val]

namespace Ring

theorem get_view {r : Ring} (g : Good r) (i : Usize) (hi : i.val < (view r).length) :
    ∃ x, sack.ring.RangeRing.get r i = ok x ∧ pair x = (view r)[i.val] := by
  obtain ⟨x, hx, xv⟩ := get_spec g i (by have := g.fits; simp at hi; omega)
  exact ⟨x, hx, by rw [xv, view_get]⟩

/-- The range after the first `A`. -/
theorem get_at {r : Ring} (g : Good r) {A B : List Range} {b : Range} (e : view r = A ++ b :: B) (i : Usize)
    (hi : i.val = A.length) : ∃ x, sack.ring.RangeRing.get r i = ok x ∧ pair x = b := by
  obtain ⟨x, hx, xv⟩ := get_view g i (by rw [e]; simp; omega)
  refine ⟨x, hx, ?_⟩
  rw [xv]; simp only [e, hi]; simp

theorem set_view {r : Ring} (g : Good r) {A B : List Range} {b : Range} (e : view r = A ++ b :: B) (i : Usize)
    (x : sack.Range) (hi : i.val = A.length) :
    ∃ q, sack.ring.RangeRing.set r i x = ok q ∧ Good q ∧ view q = A ++ pair x :: B := by
  have len : r.len.val = A.length + 1 + B.length := by rw [← view_length, e]; simp; omega
  have fits := g.fits
  obtain ⟨q, hq, gq, ql, -, qc, qs⟩ := set_spec g i x (by omega)
  refine ⟨q, hq, gq, ?_⟩
  refine List.ext_getElem (by simp [ql, len]; omega) fun k h _ => ?_
  have hk : k < r.len.val := by rw [view_length, ql] at h; exact h
  rw [view_get, qs k (by omega)]
  by_cases a : k = i.val
  · rw [ite_eq_left a]; simp only [a, hi]; simp
  · rw [ite_eq_right a]
    have old : seat r k = (view r)[k]'(by simpa using hk) := by rw [view_get]
    rw [old]; simp only [e]
    by_cases lt : k < A.length
    · rw [List.getElem_append_left lt, List.getElem_append_left lt]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, k - A.length = m + 1 := ⟨k - A.length - 1, by omega⟩
      simp only [hm, List.getElem_cons_succ]

/-! ## The binary search -/

theorem first_ending_at_loop_spec {r : Ring} (g : Good r) (octet : U64)
    (mono : ∀ i j, i ≤ j → j < r.len.val → (seat r i).2 ≤ (seat r j).2) :
    ∀ (n : ℕ) (low high : Usize), high.val - low.val ≤ n → low.val ≤ high.val → high.val ≤ r.len.val →
      (∀ j < low.val, (seat r j).2 < octet.val) → (∀ j, high.val ≤ j → j < r.len.val → octet.val ≤ (seat r j).2) →
      ∃ k, sack.ring.RangeRing.first_ending_at_loop r.cells r.head r.len octet low high = ok k ∧ k.val ≤ r.len.val ∧
        (∀ j < k.val, (seat r j).2 < octet.val) ∧ (∀ j, k.val ≤ j → j < r.len.val → octet.val ≤ (seat r j).2) := by
  intro n
  induction n with
  | zero =>
    intro low high hn le hl below above
    have stop : ¬ low < high := by scalar_tac
    exact ⟨low, by rw [sack.ring.RangeRing.first_ending_at_loop, ite_eq_right stop], by omega, below,
      fun j a b => above j (by omega) b⟩
  | succ n ih =>
    intro low high hn le hl below above
    by_cases go : low < high
    · have go' : low.val < high.val := by scalar_tac
      have fits := g.fits
      obtain ⟨d, hd, dv⟩ := success (Usize.sub_spec (x := high) (y := low) (by omega))
      obtain ⟨h, hh, hv⟩ := success (Usize.div_spec d (y := 2#usize) (by scalar_tac))
      have two : (2#usize).val = 2 := rfl
      obtain ⟨m, hm, mv⟩ := success (Usize.add_spec (x := low) (y := h) (by scalar_tac))
      rw [two] at hv
      have mh : m.val < high.val := by omega
      obtain ⟨x, hx, xv⟩ := get_spec g m (by omega)
      have xe : x.end.val = (seat r m.val).2 := by rw [← xv]; rfl
      rw [sack.ring.RangeRing.first_ending_at_loop]
      simp only [go, ↓reduceIte, hd, hh, hm, hx, bind_ok]
      by_cases c : x.end < octet
      · obtain ⟨l, hl', lv⟩ := success (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
        have lv' : l.val = m.val + 1 := by scalar_tac
        have c' : (seat r m.val).2 < octet.val := by rw [← xe]; scalar_tac
        simp only [c, ↓reduceIte, hl', bind_ok]
        exact ih l high (by omega) (by omega) hl
          (fun j hj => lt_of_le_of_lt (mono j m.val (by omega) (by omega)) c') above
      · have c' : octet.val ≤ (seat r m.val).2 := by rw [← xe]; scalar_tac
        simp only [c, ↓reduceIte]
        exact ih low m (by omega) (by omega) (by omega) below
          (fun j a b => c'.trans (mono m.val j a b))
    · exact ⟨low, by rw [sack.ring.RangeRing.first_ending_at_loop, ite_eq_right go], by omega, below,
        fun j a b => above j (by scalar_tac) b⟩

/-- The ends of the ranges ascend. -/
def Ends (rs : List Range) : Prop := rs.Pairwise fun r q => r.2 ≤ q.2

/-- **The binary search splits the list at `octet`.** -/
theorem first_ending_at_spec {r : Ring} (g : Good r) (octet : U64) (ends : Ends (view r)) :
    ∃ k A B, sack.ring.RangeRing.first_ending_at r octet = ok k ∧ view r = A ++ B ∧ k.val = A.length ∧
      (∀ a ∈ A, a.2 < octet.val) ∧ ∀ b ∈ B, octet.val ≤ b.2 := by
  have mono : ∀ i j, i ≤ j → j < r.len.val → (seat r i).2 ≤ (seat r j).2 := by
    intro i j le lt
    rcases Nat.eq_or_lt_of_le le with rfl | l
    · exact le_rfl
    · have := List.pairwise_iff_getElem.mp ends i j (by simp; omega) (by simpa using lt) l
      simpa using this
  obtain ⟨k, hk, kl, below, above⟩ := first_ending_at_loop_spec g octet mono _ 0#usize r.len le_rfl (by scalar_tac) le_rfl
    (by intro j hj; scalar_tac) (by intro j a b; omega)
  refine ⟨k, (view r).take k.val, (view r).drop k.val, hk, (List.take_append_drop _ _).symm, by simp; omega, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have : j < k.val := by simp at hj; omega
    simpa using below j this
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    simp at hj
    simpa using above (k.val + j) (by omega) (by omega)

/-! ## Joining -/

/-- One step of `SackSpec.joined`. -/
def join (j r : Range) : Range := (min j.1 r.1, max j.2 r.2)

theorem absorb_loop_spec {r : Ring} (g : Good r) (stop limit : U64) {C : List Range} (far : ∀ c, C.head? = some c → stop.val < c.1) :
    ∀ (M A : List Range) (next : Usize) (s e f c : U64), view r = A ++ M ++ C → next.val = A.length →
      (∀ m ∈ M, m.1 ≤ stop.val) → f.val + gaps limit.val stop.val c.val M ≤ U64.max →
      ∃ n s' e' f' c', sack.ring.RangeRing.absorb_loop r stop limit next s e f c = ok (n, s', e', f', c') ∧
        n.val = A.length + M.length ∧ (s'.val, e'.val) = M.foldl join (s.val, e.val) ∧
        f'.val + (min stop.val limit.val - c'.val) = f.val + gaps limit.val stop.val c.val M := by
  intro M
  induction M with
  | nil =>
    intro A next s e f c hv hn near room
    refine ⟨next, s, e, f, c, ?_, by simpa using hn, rfl, rfl⟩
    rw [sack.ring.RangeRing.absorb_loop]
    have len : r.len.val = A.length + C.length := by rw [← view_length, hv]; simp
    cases C with
    | nil =>
      have : ¬ next < r.len := by simp at len; scalar_tac
      rw [ite_eq_right this]
    | cons d C =>
      have go : next < r.len := by simp at len; scalar_tac
      obtain ⟨x, hx, xv⟩ := get_at g (by simpa using hv) next hn
      have : stop < x.start := by
        have := far d rfl
        rw [← xv] at this
        exact this
      simp only [go, ↓reduceIte, hx, bind_ok, this]
  | cons m M ih =>
    intro A next s e f c hv hn near room
    have len : r.len.val = A.length + 1 + M.length + C.length := by rw [← view_length, hv]; simp; omega
    have go : next < r.len := by scalar_tac
    have fits := g.fits
    obtain ⟨x, hx, xv⟩ := get_at g (by simpa using hv) next hn
    have x1 : x.start.val = m.1 := by rw [← xv]; rfl
    have x2 : x.end.val = m.2 := by rw [← xv]; rfl
    have near' : ¬ stop < x.start := by
      have := near m List.mem_cons_self
      scalar_tac
    obtain ⟨p, hp, pv⟩ := part_below_spec c x.start limit
    simp only [gaps] at room
    obtain ⟨f1, hf, fv⟩ := success (U64.add_spec (x := f) (y := p) (by rw [pv, x1]; omega))
    obtain ⟨n1, hn1, nv⟩ := success (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
    have nv' : n1.val = next.val + 1 := by scalar_tac
    obtain ⟨n, s', e', f', c', hl, nn, jj, ff⟩ := ih (A ++ [m]) n1 (core.cmp.impls.OrdU64.min s x.start)
      (core.cmp.impls.OrdU64.max e x.end) f1 x.end (by simpa using hv) (by simp; omega)
      (fun q hq => near q (List.mem_cons_of_mem _ hq)) (by rw [fv, pv, x1, x2]; omega)
    refine ⟨n, s', e', f', c', ?_, by simp at nn ⊢; omega, ?_, ?_⟩
    · rw [sack.ring.RangeRing.absorb_loop]
      simp only [go, ↓reduceIte, hx, bind_ok, near', hp, hf, lift, hn1, hl]
    · rw [jj, List.foldl_cons]
      simp [join, core.cmp.impls.OrdU64.min_val, core.cmp.impls.OrdU64.max_val, x1, x2]
    · rw [ff, fv, pv, x1, x2]; simp only [gaps]; omega

/-- **`absorb` joins the segment with the ranges `M` that it touches,** and counts the octets that are new. -/
theorem absorb_spec {r : Ring} (g : Good r) (first : Usize) (start stop limit : U64) {A M C : List Range}
    (hv : view r = A ++ M ++ C) (hf : first.val = A.length) (near : ∀ m ∈ M, m.1 ≤ stop.val)
    (far : ∀ c, C.head? = some c → stop.val < c.1) (room : gaps limit.val stop.val start.val M ≤ U64.max) :
    ∃ t, sack.ring.RangeRing.absorb r first start stop limit = ok t ∧ t.next.val = A.length + M.length ∧
      pair t.joined = M.foldl join (start.val, stop.val) ∧ t.fresh.val = gaps limit.val stop.val start.val M := by
  have zero : (0#u64).val = 0 := rfl
  obtain ⟨n, s', e', f', c', hl, nn, jj, ff⟩ := absorb_loop_spec g stop limit far M A first start stop 0#u64 start hv hf near
    (by omega)
  obtain ⟨p, hp, pv⟩ := part_below_spec c' stop limit
  obtain ⟨f1, hf1, fv⟩ := success (U64.add_spec (x := f') (y := p) (by omega))
  refine ⟨⟨n, ⟨s', e'⟩, f1⟩, ?_, nn, jj, by show f1.val = _; omega⟩
  simp only [sack.ring.RangeRing.absorb, hl, bind_ok]
  change Std.bind (sack.ring.part_below c' stop limit) (fun p => Std.bind (f' + p) fun f => ok (⟨n, ⟨s', e'⟩, f⟩ : sack.ring.Absorbed)) = _
  rw [hp, bind_ok, hf1, bind_ok]

/-- **`replace` puts one range in the place of `M`.** -/
theorem replace_spec {r : Ring} (g : Good r) (first next : Usize) (x : sack.Range) {A M C : List Range}
    (hv : view r = A ++ M ++ C) (hf : first.val = A.length) (hn : next.val = A.length + M.length)
    (room : 2 * (view r).length + 4 ≤ Usize.max) :
    ∃ q, sack.ring.RangeRing.replace r first next x = ok q ∧ Good q ∧ view q = A ++ pair x :: C := by
  have len : r.len.val = A.length + M.length + C.length := by rw [← view_length, hv]; simp; omega
  cases M with
  | nil =>
    have e : first = next := by scalar_tac
    obtain ⟨q, hq, gq, qv⟩ := insert_spec g first x (by omega) (by simpa using room)
    refine ⟨q, by simp only [sack.ring.RangeRing.replace, e, ↓reduceIte]; rw [← e]; exact hq, gq, ?_⟩
    rw [qv, hv, hf]; simp
  | cons m M =>
    simp only [List.length_cons] at hn len
    have e : ¬ first = next := by scalar_tac
    obtain ⟨s, hs, gs, sv⟩ := set_view (B := M ++ C) g (by simpa using hv) first x hf
    obtain ⟨i, hi, iv⟩ := success (Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
    have iv' : i.val = first.val + 1 := by scalar_tac
    obtain ⟨d, hd, dv⟩ := success (Usize.sub_spec (x := next) (y := first) (by omega))
    obtain ⟨c, hc, cv⟩ := success (Usize.sub_spec (x := d) (y := 1#usize) (by scalar_tac))
    have cv' : c.val = M.length := by scalar_tac
    have sl : s.len.val = A.length + 1 + M.length + C.length := by rw [← view_length, sv]; simp; omega
    obtain ⟨q, hq, gq, qv⟩ := remove_spec gs i c (by omega)
    refine ⟨q, by simp only [sack.ring.RangeRing.replace, e, ↓reduceIte, hs, hi, hd, hc, bind_ok, hq], gq, ?_⟩
    rw [qv, sv, iv', cv', hf]
    have e1 : A ++ pair x :: (M ++ C) = (A ++ [pair x]) ++ (M ++ C) := by simp
    rw [e1, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [show A.length + 1 + M.length = (A ++ [pair x] ++ M).length by simp; omega, ← List.append_assoc, List.drop_left']
    · simp
    · rfl

/-! ## Dropping what is acknowledged -/

theorem drop_below_loop_spec {r : Ring} (g : Good r) (una limit : U64) {E : List Range}
    (stays : ∀ c, E.head? = some c → una.val < c.2) :
    ∀ (D A : List Range) (count : Usize) (cursor gone : U64), view r = A ++ D ++ E → count.val = A.length →
      (∀ d ∈ D, d.2 ≤ una.val) → gone.val + gaps limit.val una.val cursor.val D ≤ U64.max →
      ∃ n c' f', sack.ring.RangeRing.drop_below_loop r una limit count cursor gone =
          ok (r.cells, r.head, r.len, n, c', f') ∧ n.val = A.length + D.length ∧
        c'.val = (D.getLast?.map Prod.snd).getD cursor.val ∧
        f'.val + (min una.val limit.val - c'.val) = gone.val + gaps limit.val una.val cursor.val D := by
  intro D
  induction D with
  | nil =>
    intro A count cursor gone hv hn low room
    refine ⟨count, cursor, gone, ?_, by simpa using hn, rfl, rfl⟩
    rw [sack.ring.RangeRing.drop_below_loop]
    have len : r.len.val = A.length + E.length := by rw [← view_length, hv]; simp
    cases E with
    | nil =>
      have : ¬ count < r.len := by simp at len; scalar_tac
      rw [ite_eq_right this]
    | cons d E =>
      have go : count < r.len := by simp at len; scalar_tac
      obtain ⟨x, hx, xv⟩ := get_at g (by simpa using hv) count hn
      have : una < x.end := by
        have := stays d rfl
        rw [← xv] at this
        exact this
      simp only [go, ↓reduceIte, hx, bind_ok, this]
  | cons m D ih =>
    intro A count cursor gone hv hn low room
    have len : r.len.val = A.length + 1 + D.length + E.length := by rw [← view_length, hv]; simp; omega
    have go : count < r.len := by scalar_tac
    have fits := g.fits
    obtain ⟨x, hx, xv⟩ := get_at g (by simpa using hv) count hn
    have x1 : x.start.val = m.1 := by rw [← xv]; rfl
    have x2 : x.end.val = m.2 := by rw [← xv]; rfl
    have low' : ¬ una < x.end := by
      have := low m List.mem_cons_self
      scalar_tac
    obtain ⟨p, hp, pv⟩ := part_below_spec cursor x.start limit
    simp only [gaps] at room
    obtain ⟨f1, hf, fv⟩ := success (U64.add_spec (x := gone) (y := p) (by rw [pv, x1]; omega))
    obtain ⟨n1, hn1, nv⟩ := success (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
    have nv' : n1.val = count.val + 1 := by scalar_tac
    obtain ⟨n, c', f', hl, nn, cc, ff⟩ := ih (A ++ [m]) n1 x.end f1 (by simpa using hv) (by simp; omega)
      (fun q hq => low q (List.mem_cons_of_mem _ hq)) (by rw [fv, pv, x1, x2]; omega)
    refine ⟨n, c', f', ?_, by simp at nn ⊢; omega, ?_, ?_⟩
    · rw [sack.ring.RangeRing.drop_below_loop]
      simp only [go, ↓reduceIte, hx, bind_ok, low', hp, hf, hn1, hl]
    · rw [cc, x2, List.getLast?_cons]
      cases D.getLast? <;> rfl
    · rw [ff, fv, pv, x1, x2]; simp only [gaps]; omega

theorem gaps_append (limit stop : ℕ) (r : Range) : ∀ (D : List Range) (a : ℕ),
    gaps limit stop a (D ++ [r]) + (min stop limit - (D.getLast?.map Prod.snd).getD a) =
      gaps limit stop a D + (min r.1 limit - (D.getLast?.map Prod.snd).getD a) + (min stop limit - r.2)
  | [], a => by simp [gaps]; omega
  | d :: D, a => by
    have := gaps_append limit stop r D d.2
    have e : ((d :: D).getLast?.map Prod.snd).getD a = (D.getLast?.map Prod.snd).getD d.2 := by
      rw [List.getLast?_cons]; cases D.getLast? <;> rfl
    rw [e]; simp only [List.cons_append, gaps]; omega

/-- The first range begins at or beyond `una`. -/
def trim (una : ℕ) : List Range → List Range
  | [] => []
  | r :: rs => (max r.1 una, r.2) :: rs

/-- **`drop_below` leaves what lies at and beyond `una`,** and counts the octets of `[old, una)` in no range. -/
theorem drop_below_spec {r : Ring} (g : Good r) (old una limit : U64) {D E : List Range} (hv : view r = D ++ E)
    (low : ∀ d ∈ D, d.2 ≤ una.val) (stays : ∀ c, E.head? = some c → una.val < c.2)
    (room : gaps limit.val una.val old.val D ≤ U64.max)
    (room' : ∀ c, E.head? = some c → c.1 < una.val → gaps limit.val una.val old.val (D ++ [c]) ≤ U64.max) :
    ∃ n q, sack.ring.RangeRing.drop_below r old una limit = ok (n, q) ∧ Good q ∧
      view q = trim una.val E ∧
      n.val = gaps limit.val una.val old.val (D ++ (E.take 1).filter fun c => decide (c.1 < una.val)) := by
  have zero : (0#u64).val = 0 := rfl
  have zero' : (0#usize).val = 0 := rfl
  obtain ⟨n, c', f', hl, nn, cc, ff⟩ := drop_below_loop_spec g una limit stays D [] 0#usize old 0#u64 (by simpa using hv) rfl low
    (by omega)
  have len : r.len.val = D.length + E.length := by rw [← view_length, hv]; simp
  simp only [List.length_nil, Nat.zero_add] at nn
  obtain ⟨p, hp, gp, pv⟩ := remove_spec g 0#usize n (by omega)
  have pv' : view p = E := by rw [pv, zero', nn, hv]; simp
  have pl : p.len.val = E.length := by rw [← view_length, pv']
  let rest := fun self1 : Ring => (do
    let (self2, cursor1, gone1) ←
      if self1.len > 0#usize then (do
        let range ← sack.ring.RangeRing.get self1 0#usize
        if range.start < una then (do
          let i2 ← sack.ring.part_below c' range.start limit
          let gone2 ← f' + i2
          let self3 ← sack.ring.RangeRing.set self1 0#usize { range with start := una }
          ok (self3, una, gone2))
        else ok (self1, c', f'))
      else ok (self1, c', f')
    let i2 ← sack.ring.part_below cursor1 una limit
    let i3 ← gone1 + i2
    ok (i3, self2) : Result (U64 × Ring))
  have unfolded : sack.ring.RangeRing.drop_below r old una limit = rest p := by
    simp only [sack.ring.RangeRing.drop_below, hl, bind_ok]
    change Std.bind (sack.ring.RangeRing.remove r 0#usize n) rest = _
    rw [hp, bind_ok]
  rw [unfolded]
  simp only [rest]
  cases E with
  | nil =>
    have stop : ¬ p.len > 0#usize := by simp at pl; scalar_tac
    obtain ⟨x, hx, xv⟩ := part_below_spec c' una limit
    obtain ⟨y, hy, yv⟩ := success (U64.add_spec (x := f') (y := x) (by omega))
    refine ⟨y, p, ?_, gp, pv', ?_⟩
    · simp only [stop, ↓reduceIte, bind_ok]
      change Std.bind (sack.ring.part_below c' una limit) _ = _
      rw [hx, bind_ok, hy, bind_ok]
    simp; omega
  | cons c E =>
    have go : p.len > 0#usize := by simp at pl; scalar_tac
    obtain ⟨z, hz, zv⟩ := get_at (A := []) gp (by simpa using pv') 0#usize rfl
    have z1 : z.start.val = c.1 := by rw [← zv]; rfl
    have z2 : z.end.val = c.2 := by rw [← zv]; rfl
    by_cases lt : z.start < una
    · have lt' : c.1 < una.val := by rw [← z1]; scalar_tac
      have r' := room' c rfl lt'
      have ga := gaps_append limit.val una.val c D old.val
      rw [← cc] at ga
      have st := stays c rfl
      obtain ⟨x, hx, xv⟩ := part_below_spec c' z.start limit
      obtain ⟨y, hy, yv⟩ := success (U64.add_spec (x := f') (y := x) (by rw [xv, z1]; omega))
      obtain ⟨q, hq, gq, qv⟩ := set_view (A := []) gp (by simpa using pv') 0#usize { z with start := una } rfl
      obtain ⟨u, hu, uv⟩ := part_below_spec una una limit
      obtain ⟨w, hw, wv⟩ := success (U64.add_spec (x := y) (y := u) (by rw [yv, xv, uv, z1]; omega))
      refine ⟨w, q, ?_, gq, ?_, ?_⟩
      · simp only [go, ↓reduceIte, hz, bind_ok, lt, hx, hy, hq]
        change Std.bind (sack.ring.part_below una una limit) _ = _
        rw [hu, bind_ok, hw, bind_ok]
      · rw [qv]
        simp [pair, z2, trim, Nat.max_eq_right lt'.le]
      · simp only [List.take_succ_cons, List.take_zero, List.filter_cons, lt', decide_true, ↓reduceIte, List.filter_nil]
        rw [wv, yv, xv, uv, z1]; omega
    · have ge : ¬ c.1 < una.val := by rw [← z1]; scalar_tac
      obtain ⟨x, hx, xv⟩ := part_below_spec c' una limit
      obtain ⟨y, hy, yv⟩ := success (U64.add_spec (x := f') (y := x) (by omega))
      refine ⟨y, p, ?_, gp, ?_, ?_⟩
      · simp only [go, ↓reduceIte, hz, bind_ok, lt]
        change Std.bind (sack.ring.part_below c' una limit) _ = _
        rw [hx, bind_ok, hy, bind_ok]
      · rw [pv', trim, Nat.max_eq_left (by omega)]
      · simp only [List.take_succ_cons, List.take_zero, List.filter_cons, ge, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.append_nil]
        omega

end Ring

end SackProof
