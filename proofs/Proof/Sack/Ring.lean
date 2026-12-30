import Proof.Time.Funs
import Proof.Sack.Spec
import Proof.Words

/-!
# The ring of ranges is a list

`view` reads a `RangeRing` as the list of its ranges. Each operation of the ring is an operation on that list, wherever the
ranges lie in the cells. The only bound is the memory: a list of `n` ranges needs `2 * n + 4 ≤ Usize.max`.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec

abbrev Ring := sack.ring.RangeRing

/-- A range as two natural numbers. -/
def pair (r : sack.Range) : Range := (r.start.val, r.end.val)

namespace Ring

/-- The cell of position `i`. -/
def spot (cells head i : ℕ) : ℕ := if i < cells - head then head + i else i - (cells - head)

/-- What is at position `i`, also beyond the last range. -/
def seat (r : Ring) (i : ℕ) : Range := ((r.cells.val[spot r.cells.length r.head.val i]?).map pair).getD (0, 0)

/-- The ranges. -/
def view (r : Ring) : List Range := (List.range r.len.val).map (seat r)

structure Good (r : Ring) : Prop where
  head : r.head.val < r.cells.length ∨ (r.head.val = 0 ∧ r.cells.length = 0)
  fits : r.len.val ≤ r.cells.length

@[simp] theorem view_length (r : Ring) : (view r).length = r.len.val := by simp [view]

@[simp] theorem view_get (r : Ring) (i : ℕ) (_ : i < (view r).length) : (view r)[i] = seat r i := by simp [view]

theorem view_congr {r q : Ring} (len : r.len.val = q.len.val) (same : ∀ k < r.len.val, seat r k = seat q k) :
    view r = view q := by
  refine List.ext_getElem (by simpa using len) fun i h _ => ?_
  simp only [view_get]
  exact same i (by simpa using h)

theorem spot_lt {cells head i : ℕ} (_ : head < cells ∨ (head = 0 ∧ cells = 0)) (hi : i < cells) :
    spot cells head i < cells := by unfold spot; split <;> omega

theorem spot_inj {cells head i j : ℕ} (_ : head < cells ∨ (head = 0 ∧ cells = 0)) (hi : i < cells) (hj : j < cells) :
    spot cells head i = spot cells head j ↔ i = j := by unfold spot; split <;> split <;> omega

theorem cell_spec {r : Ring} (g : Good r) (i : Usize) (_ : i.val < r.cells.length ∨ (i.val = 0)) :
    ∃ c, sack.ring.RangeRing.cell r i = ok c ∧ c.val = spot r.cells.length r.head.val i.val := by
  have hh := g.head
  have bound := r.cells.property
  obtain ⟨b, hb, bv⟩ := success (Usize.sub_spec (x := alloc.vec.Vec.len r.cells) (y := r.head)
    (by simp only [alloc.vec.Vec.len_val]; omega))
  simp only [alloc.vec.Vec.len_val] at bv
  unfold sack.ring.RangeRing.cell spot
  simp only [hb, bind_ok]
  by_cases lt : i.val < r.cells.length - r.head.val
  · have lt' : i < b := by scalar_tac
    obtain ⟨c, hc, cv⟩ := success (Usize.add_spec (x := r.head) (y := i) (by simp only [alloc.vec.Vec.length] at *; omega))
    exact ⟨c, by simp only [lt', ↓reduceIte, hc], by simp only [lt, ↓reduceIte, cv]⟩
  · have ge' : ¬ i < b := by scalar_tac
    obtain ⟨c, hc, cv⟩ := success (Usize.sub_spec (x := i) (y := b) (by omega))
    exact ⟨c, by simp only [ge', ↓reduceIte, hc], by simp only [lt, ↓reduceIte]; omega⟩

theorem get_spec {r : Ring} (g : Good r) (i : Usize) (hi : i.val < r.cells.length) :
    ∃ x, sack.ring.RangeRing.get r i = ok x ∧ pair x = seat r i.val := by
  obtain ⟨c, hc, cv⟩ := cell_spec g i (.inl hi)
  have lt : c.val < r.cells.length := cv ▸ spot_lt g.head hi
  obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec r.cells c lt)
  refine ⟨x, by simp only [sack.ring.RangeRing.get, hc, bind_ok, alloc.vec.Vec.index_slice_index, hx], ?_⟩
  have lt' : c.val < r.cells.val.length := lt
  simp only [seat, ← cv, List.getElem?_eq_getElem lt', Option.map_some, Option.getD_some, xv]

theorem set_spec {r : Ring} (g : Good r) (i : Usize) (x : sack.Range) (hi : i.val < r.cells.length) :
    ∃ q, sack.ring.RangeRing.set r i x = ok q ∧ Good q ∧ q.len = r.len ∧ q.head = r.head ∧
      q.cells.length = r.cells.length ∧
      ∀ k < r.cells.length, seat q k = if k = i.val then pair x else seat r k := by
  obtain ⟨c, hc, cv⟩ := cell_spec g i (.inl hi)
  have lt : c.val < r.cells.length := cv ▸ spot_lt g.head hi
  obtain ⟨⟨y, back⟩, hy, yv⟩ := success (alloc.vec.Vec.index_mut_usize_spec r.cells c lt)
  have len : (r.cells.set c x).length = r.cells.length := by simp [alloc.vec.Vec.length]
  refine ⟨{ r with cells := r.cells.set c x }, ?_, ⟨by simpa only [len] using g.head, by simpa only [len] using g.fits⟩,
    rfl, rfl, len, fun k hk => ?_⟩
  · simp only [sack.ring.RangeRing.set, hc, bind_ok, alloc.vec.Vec.index_mut_slice_index, hy]
    simp_all
  · have lt' : c.val < r.cells.val.length := lt
    have := spot_inj g.head hk hi
    simp only [seat, len, alloc.vec.Vec.set_val_eq, List.getElem?_set, cv] at *
    by_cases e : k = i.val
    · subst e; simp [lt']
    · have ne : spot r.cells.length r.head.val i.val ≠ spot r.cells.length r.head.val k := fun h => e (this.mp h.symm)
      simp [ne, e]

/-- The same ring apart from its cells. -/
structure Same (r q : Ring) : Prop where
  len : q.len = r.len
  head : q.head = r.head
  cells : q.cells.length = r.cells.length

theorem shift_down_loop_spec (by' «from» count : Usize) (pos : 1 ≤ by'.val) :
    ∀ (n : ℕ) (r : Ring) (i : Usize), Good r → «from».val + count.val - i.val = n → by'.val ≤ i.val →
      «from».val + count.val ≤ r.cells.length →
      ∃ q, sack.ring.RangeRing.shift_down_loop r «from» by' count i = ok q ∧ Good q ∧ Same r q ∧
        ∀ k < r.cells.length, seat q k =
          if i.val - by'.val ≤ k ∧ k + by'.val < «from».val + count.val then seat r (k + by'.val) else seat r k := by
  intro n
  induction n with
  | zero =>
    intro r i g hn hb fit
    have bound := r.cells.property
    obtain ⟨e, he, ev⟩ := success (Usize.add_spec (x := «from») (y := count) (by simp only [alloc.vec.Vec.length] at *; omega))
    have stop : ¬ i < e := by scalar_tac
    refine ⟨r, by rw [sack.ring.RangeRing.shift_down_loop]; simp only [he, bind_ok, stop, ↓reduceIte], g, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro k hk
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro r i g hn hb fit
    have bound := r.cells.property
    obtain ⟨e, he, ev⟩ := success (Usize.add_spec (x := «from») (y := count) (by simp only [alloc.vec.Vec.length] at *; omega))
    have go : i < e := by scalar_tac
    obtain ⟨x, hx, xv⟩ := get_spec g i (by omega)
    obtain ⟨j, hj, jv⟩ := success (Usize.sub_spec (x := i) (y := by') (by omega))
    obtain ⟨q, hq, gq, ql, qh, qc, qs⟩ := set_spec g j x (by omega)
    obtain ⟨i1, hi1, iv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by simp only [alloc.vec.Vec.length] at *; scalar_tac))
    have iv' : i1.val = i.val + 1 := by scalar_tac
    obtain ⟨p, hp, gp, sp, ps⟩ := ih q i1 gq (by omega) (by omega) (by omega)
    refine ⟨p, ?_, gp, ⟨sp.len.trans ql, sp.head.trans qh, sp.cells.trans qc⟩, ?_⟩
    · rw [sack.ring.RangeRing.shift_down_loop]
      simp only [he, bind_ok, go, ↓reduceIte, hx, hj, hq, hi1, hp]
    · intro k hk
      rw [ps k (by omega)]
      by_cases c : i1.val - by'.val ≤ k ∧ k + by'.val < «from».val + count.val
      · rw [ite_eq_left c, ite_eq_left (by omega), qs _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right c, qs _ hk]
        by_cases e : k = j.val
        · rw [ite_eq_left e, ite_eq_left (by omega), xv]; congr 1; omega
        · rw [ite_eq_right e, ite_eq_right (by omega)]

theorem shift_up_loop_spec (by' «from» : Usize) (pos : 1 ≤ by'.val) :
    ∀ (n : ℕ) (r : Ring) (i : Usize), Good r → i.val - «from».val = n → i.val + by'.val ≤ r.cells.length →
      ∃ q, sack.ring.RangeRing.shift_up_loop r «from» by' i = ok q ∧ Good q ∧ Same r q ∧
        ∀ k < r.cells.length, seat q k =
          if «from».val + by'.val ≤ k ∧ k < i.val + by'.val then seat r (k - by'.val) else seat r k := by
  intro n
  induction n with
  | zero =>
    intro r i g hn fit
    have stop : ¬ «from» < i := by scalar_tac
    refine ⟨r, by rw [sack.ring.RangeRing.shift_up_loop]; simp only [stop, ↓reduceIte], g, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro k hk
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro r i g hn fit
    have bound := r.cells.property
    have go : «from» < i := by scalar_tac
    obtain ⟨i1, hi1, iv⟩ := success (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val + 1 = i.val := by scalar_tac
    obtain ⟨x, hx, xv⟩ := get_spec g i1 (by omega)
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i1) (y := by') (by simp only [alloc.vec.Vec.length] at *; omega))
    obtain ⟨q, hq, gq, ql, qh, qc, qs⟩ := set_spec g j x (by omega)
    obtain ⟨p, hp, gp, sp, ps⟩ := ih q i1 gq (by omega) (by omega)
    refine ⟨p, ?_, gp, ⟨sp.len.trans ql, sp.head.trans qh, sp.cells.trans qc⟩, ?_⟩
    · rw [sack.ring.RangeRing.shift_up_loop]
      simp only [bind_ok, go, ↓reduceIte, hi1, hx, hj, hq, hp]
    · intro k hk
      rw [ps k (by omega)]
      by_cases c : «from».val + by'.val ≤ k ∧ k < i1.val + by'.val
      · rw [ite_eq_left c, ite_eq_left (by omega), qs _ (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right c, qs _ hk]
        by_cases e : k = j.val
        · rw [ite_eq_left e, ite_eq_left (by omega), xv]; congr 1; omega
        · rw [ite_eq_right e, ite_eq_right (by omega)]

/-! ## More memory -/

theorem view_flat (q : Ring) (zero : q.head.val = 0) (fits : q.len.val ≤ q.cells.length) :
    view q = (q.cells.val.map pair).take q.len.val := by
  have len : q.cells.length = q.cells.val.length := rfl
  refine List.ext_getElem (by simp; omega) fun i h _ => ?_
  have hi : i < q.len.val := by simpa using h
  have lt : i < q.cells.val.length := by omega
  have e : spot q.cells.length q.head.val i = i := by unfold spot; split <;> omega
  simp only [view_get, seat, e, List.getElem?_eq_getElem lt, List.getElem_take, List.getElem_map, Option.map_some,
    Option.getD_some]

theorem grow_loop0_spec {r : Ring} (g : Good r) :
    ∀ (n : ℕ) (c : alloc.vec.Vec sack.Range) (i : Usize), r.len.val - i.val = n → i.val ≤ r.len.val →
      c.val.map pair = (List.range i.val).map (seat r) →
      ∃ c', sack.ring.RangeRing.grow_loop0 r.cells r.head r.len c i = ok (c', r.len) ∧ c'.val.map pair = view r := by
  intro n
  induction n with
  | zero =>
    intro c i hn le hc
    have stop : ¬ i < r.len := by scalar_tac
    have e : i = r.len := by scalar_tac
    exact ⟨c, by rw [sack.ring.RangeRing.grow_loop0, ite_eq_right stop, e], by rw [hc, e]; rfl⟩
  | succ n ih =>
    intro c i hn le hc
    have fits := g.fits
    have bound := r.cells.property
    have lc : c.val.length = i.val := by simpa using congrArg List.length hc
    have go : i < r.len := by scalar_tac
    obtain ⟨x, hx, xv⟩ := get_spec g i (by omega)
    obtain ⟨d, hd, dv⟩ := success (alloc.vec.Vec.push_spec c x (by simp only [alloc.vec.Vec.length] at *; omega))
    obtain ⟨i1, hi1, iv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by simp only [alloc.vec.Vec.length] at *; scalar_tac))
    have iv' : i1.val = i.val + 1 := by scalar_tac
    obtain ⟨c', hc', cv⟩ := ih d i1 (by omega) (by omega) (by
      rw [dv, iv', List.range_succ, List.map_append, List.map_append, hc]; simp [xv])
    refine ⟨c', ?_, cv⟩
    rw [sack.ring.RangeRing.grow_loop0]
    simp only [go, ↓reduceIte, hx, hd, hi1, bind_ok, hc']

theorem grow_loop1_spec (cap : Usize) :
    ∀ (n : ℕ) (c : alloc.vec.Vec sack.Range) (i : Usize), cap.val - i.val = n → i.val ≤ cap.val → c.val.length = i.val →
      ∃ c' rest, sack.ring.RangeRing.grow_loop1 cap c i = ok c' ∧ c'.val = c.val ++ rest ∧ c'.val.length = cap.val := by
  intro n
  induction n with
  | zero =>
    intro c i hn le lc
    have stop : ¬ i < cap := by scalar_tac
    exact ⟨c, [], by rw [sack.ring.RangeRing.grow_loop1]; simp only [stop, ↓reduceIte], by simp, by omega⟩
  | succ n ih =>
    intro c i hn le lc
    have go : i < cap := by scalar_tac
    obtain ⟨d, hd, dv⟩ := success (alloc.vec.Vec.push_spec c { start := 0#u64, «end» := 0#u64 } (by scalar_tac))
    obtain ⟨i1, hi1, iv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by scalar_tac
    obtain ⟨c', rest, hc', cv, cl⟩ := ih d i1 (by omega) (by omega) (by rw [dv]; simp; omega)
    refine ⟨c', _ :: rest, ?_, by rw [cv, dv, List.append_assoc]; rfl, cl⟩
    rw [sack.ring.RangeRing.grow_loop1]
    simp only [go, ↓reduceIte, hd, hi1, bind_ok, hc']

theorem grow_spec {r : Ring} (g : Good r) (full : r.len.val = r.cells.length) (room : 2 * r.len.val + 4 ≤ Usize.max) :
    ∃ q, sack.ring.RangeRing.grow r = ok q ∧ Good q ∧ view q = view r ∧ q.len = r.len ∧
      q.cells.length = if r.len.val = 0 then 4 else 2 * r.len.val := by
  obtain ⟨cap, hcap, capv⟩ : ∃ cap : Usize, (if r.len = 0#usize then ok 4#usize else 2#usize * r.len) = ok cap ∧
      cap.val = if r.len.val = 0 then 4 else 2 * r.len.val := by
    by_cases z : r.len.val = 0
    · have z' : r.len = 0#usize := by scalar_tac
      exact ⟨4#usize, by simp only [z', ↓reduceIte], by rw [ite_eq_left z]; rfl⟩
    · have z' : ¬ r.len = 0#usize := by scalar_tac
      obtain ⟨c, hc, cv⟩ := success (Usize.mul_spec (x := 2#usize) (y := r.len) (by scalar_tac))
      exact ⟨c, by simp only [z', ↓reduceIte, hc], by rw [ite_eq_right z, cv]; rfl⟩
  obtain ⟨c, hc, cv⟩ := grow_loop0_spec g _ (alloc.vec.Vec.with_capacity sack.Range cap) 0#usize rfl (by scalar_tac)
    (by simp [alloc.vec.Vec.with_capacity])
  have cl : c.val.length = r.len.val := by simpa using congrArg List.length cv
  obtain ⟨d, rest, hd, dv, dl⟩ := grow_loop1_spec cap _ c r.len rfl (by rw [capv]; split <;> omega) cl
  have dl' : d.length = cap.val := dl
  refine ⟨{ r with cells := d, head := 0#usize }, ?_, ⟨?_, ?_⟩, ?_, rfl, dl'.trans capv⟩
  · simp only [sack.ring.RangeRing.grow, hcap, bind_ok, hc]
    change Std.bind (sack.ring.RangeRing.grow_loop1 cap c r.len) (fun e => ok ({ cells := e, head := 0#usize, len := r.len } : Ring)) = _
    rw [hd, bind_ok]
  · left; show (0#usize).val < d.length; rw [dl', capv]; split <;> scalar_tac
  · show r.len.val ≤ d.length; rw [dl', capv]; split <;> omega
  · rw [view_flat _ rfl (by show r.len.val ≤ d.length; rw [dl', capv]; split <;> omega)]
    show (d.val.map pair).take r.len.val = _
    rw [dv, List.map_append, List.take_append_of_le_length (by simp [cl]), cv, List.take_of_length_le (by simp)]

/-! ## Insert and remove -/

theorem insert_view {r q : Ring} {i : ℕ} {x : Range} (hi : i ≤ r.len.val) (len : q.len.val = r.len.val + 1)
    (seats : ∀ k ≤ r.len.val, seat q k = if k < i then seat r k else if k = i then x else seat r (k - 1)) :
    view q = (view r).take i ++ x :: (view r).drop i := by
  refine List.ext_getElem (by simp; omega) fun k h _ => ?_
  have hk : k ≤ r.len.val := by simp at h; omega
  rw [view_get, seats k hk]
  by_cases a : k < i
  · rw [ite_eq_left a, List.getElem_append_left (by simp; omega)]; simp
  · rw [ite_eq_right a, List.getElem_append_right (by simp; omega)]
    have e : (List.take i (view r)).length = i := by simp; omega
    by_cases b : k = i
    · subst b; simp [e]
    · obtain ⟨m, rfl⟩ : ∃ m, k = i + 1 + m := ⟨k - i - 1, by omega⟩
      have : i + 1 + m - (List.take i (view r)).length = m + 1 := by omega
      simp only [this, ite_eq_right b, List.getElem_cons_succ, List.getElem_drop, view_get]
      congr 1; omega

theorem insert_spec {r : Ring} (g : Good r) (i : Usize) (x : sack.Range) (hi : i.val ≤ r.len.val)
    (room : 2 * r.len.val + 4 ≤ Usize.max) :
    ∃ q, sack.ring.RangeRing.insert r i x = ok q ∧ Good q ∧
      view q = (view r).take i.val ++ pair x :: (view r).drop i.val := by
  -- one free cell
  obtain ⟨s, hs, gs, sv, sl, free⟩ : ∃ s, (if r.len = alloc.vec.Vec.len r.cells then sack.ring.RangeRing.grow r else ok r) = ok s ∧
      Good s ∧ view s = view r ∧ s.len = r.len ∧ s.len.val < s.cells.length := by
    by_cases full : r.len.val = r.cells.length
    · obtain ⟨s, hs, gs, sv, sl, sc⟩ := grow_spec g full room
      have full' : r.len = alloc.vec.Vec.len r.cells := by simp only [UScalar.eq_equiv, alloc.vec.Vec.len_val]; exact full
      exact ⟨s, by rw [ite_eq_left full', hs], gs, sv, sl, by rw [sc, sl]; split <;> omega⟩
    · have full' : ¬ r.len = alloc.vec.Vec.len r.cells := by
        simp only [UScalar.eq_equiv, alloc.vec.Vec.len_val]; exact full
      exact ⟨r, by rw [ite_eq_right full'], g, rfl, rfl, by have := g.fits; omega⟩
  rw [← sv]
  have hi' : i.val ≤ s.len.val := by rw [sl]; exact hi
  have bound := s.cells.property
  have hl : s.cells.length = s.cells.val.length := rfl
  have hh := gs.head
  obtain ⟨a, ha, av⟩ := success (Usize.sub_spec (x := s.len) (y := i) (by omega))
  obtain ⟨l1, hl1, lv⟩ := success (Usize.add_spec (x := s.len) (y := 1#usize) (by scalar_tac))
  have lv' : l1.val = s.len.val + 1 := by scalar_tac
  -- the side that moves
  obtain ⟨p, hp, gp, pl, pc, ps⟩ : ∃ p, (if i < a then
        (do let i2 ← if s.head = 0#usize then (alloc.vec.Vec.len s.cells) - 1#usize else s.head - 1#usize
            sack.ring.RangeRing.shift_down { s with head := i2 } 1#usize 1#usize i)
      else sack.ring.RangeRing.shift_up s i 1#usize a) = ok p ∧ Good p ∧ p.len = s.len ∧ p.cells.length = s.cells.length ∧
      ∀ k ≤ s.len.val, k ≠ i.val → seat p k = if k < i.val then seat s k else seat s (k - 1) := by
    by_cases front : i < a
    · obtain ⟨h1, hh1, hv⟩ : ∃ h1 : Usize, (if s.head = 0#usize then (alloc.vec.Vec.len s.cells) - 1#usize else s.head - 1#usize) = ok h1 ∧
          h1.val = if s.head.val = 0 then s.cells.length - 1 else s.head.val - 1 := by
        by_cases z : s.head.val = 0
        · have z' : s.head = 0#usize := by scalar_tac
          obtain ⟨c, hc, cv⟩ := success (Usize.sub_spec (x := alloc.vec.Vec.len s.cells) (y := 1#usize) (by
            simp only [alloc.vec.Vec.len_val]; scalar_tac))
          simp only [alloc.vec.Vec.len_val] at cv
          exact ⟨c, by simp only [z', ↓reduceIte, hc], by rw [ite_eq_left z]; scalar_tac⟩
        · have z' : ¬ s.head = 0#usize := by scalar_tac
          obtain ⟨c, hc, cv⟩ := success (Usize.sub_spec (x := s.head) (y := 1#usize) (by scalar_tac))
          exact ⟨c, by simp only [z', ↓reduceIte, hc], by rw [ite_eq_right z]; scalar_tac⟩
      have g1 : Good { s with head := h1 } := ⟨.inl (by show h1.val < s.cells.length; rw [hv]; split <;> omega), gs.fits⟩
      have moved : ∀ k, k + 1 < s.cells.length → seat { s with head := h1 } (k + 1) = seat s k := by
        intro k hk
        have : spot s.cells.length h1.val (k + 1) = spot s.cells.length s.head.val k := by
          unfold spot; rw [hv]; split <;> split <;> split <;> omega
        simp only [seat, this]
      obtain ⟨p, hp, gp, sp, ps⟩ := shift_down_loop_spec 1#usize 1#usize i (by scalar_tac) _ { s with head := h1 } 1#usize g1 rfl
        (by scalar_tac) (by show (1#usize).val + i.val ≤ s.cells.length; scalar_tac)
      refine ⟨p, by simp only [front, ↓reduceIte, hh1, bind_ok, sack.ring.RangeRing.shift_down, hp], gp, sp.len, sp.cells, ?_⟩
      intro k hk ne
      have one : (1#usize).val = 1 := rfl
      rw [ps k (by show k < s.cells.length; omega), one]
      by_cases lt : k < i.val
      · rw [ite_eq_left lt, ite_eq_left (by omega), moved k (by omega)]
      · rw [ite_eq_right lt, ite_eq_right (by omega)]
        have := moved (k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
    · obtain ⟨e, he, ev⟩ := success (Usize.add_spec (x := i) (y := a) (by omega))
      have one : (1#usize).val = 1 := rfl
      obtain ⟨p, hp, gp, sp, ps⟩ := shift_up_loop_spec 1#usize i (by scalar_tac) _ s e gs rfl (by omega)
      refine ⟨p, by simp only [front, ↓reduceIte, sack.ring.RangeRing.shift_up, he, bind_ok, hp], gp, sp.len, sp.cells, ?_⟩
      intro k hk ne
      rw [ps k (by omega), one]
      by_cases lt : k < i.val
      · rw [ite_eq_left lt, ite_eq_right (by omega)]
      · rw [ite_eq_right lt, ite_eq_left (by omega)]
  have g2 : Good { p with len := l1 } := ⟨gp.head, by show l1.val ≤ p.cells.length; omega⟩
  obtain ⟨q, hq, gq, ql, -, -, qs⟩ := set_spec g2 i x (by show i.val < p.cells.length; omega)
  refine ⟨q, ?_, gq, insert_view hi' (by rw [ql]; exact lv') fun k hk => ?_⟩
  · simp only [sack.ring.RangeRing.insert, hs, bind_ok, ha]
    rw [hp]
    simp only [bind_ok, pl, hl1, hq]
  · rw [qs k (by show k < p.cells.length; omega)]
    by_cases e : k = i.val
    · simp [e]
    · rw [ite_eq_right e, ite_eq_right e]
      exact ps k hk e

theorem remove_view {r q : Ring} {i n : ℕ} (hi : i + n ≤ r.len.val) (len : q.len.val = r.len.val - n)
    (seats : ∀ k < r.len.val - n, seat q k = if k < i then seat r k else seat r (k + n)) :
    view q = (view r).take i ++ (view r).drop (i + n) := by
  refine List.ext_getElem (by simp; omega) fun k h _ => ?_
  have hk : k < r.len.val - n := by simp at h; omega
  rw [view_get, seats k hk]
  have e : (List.take i (view r)).length = i := by simp; omega
  by_cases a : k < i
  · rw [ite_eq_left a, List.getElem_append_left (by omega)]; simp
  · rw [ite_eq_right a, List.getElem_append_right (by omega)]
    simp only [e, List.getElem_drop, view_get]
    congr 1; omega

theorem remove_spec {r : Ring} (g : Good r) (i n : Usize) (hi : i.val + n.val ≤ r.len.val) :
    ∃ q, sack.ring.RangeRing.remove r i n = ok q ∧ Good q ∧ view q = (view r).take i.val ++ (view r).drop (i.val + n.val) := by
  by_cases z : n.val = 0
  · have z' : n = 0#usize := by scalar_tac
    exact ⟨r, by simp only [sack.ring.RangeRing.remove, z', ↓reduceIte], g, by rw [z, Nat.add_zero, List.take_append_drop]⟩
  have z' : ¬ n = 0#usize := by scalar_tac
  have fits := g.fits
  have hh := g.head
  have bound := r.cells.property
  have hl : r.cells.length = r.cells.val.length := rfl
  obtain ⟨b, hb, bv⟩ := success (Usize.sub_spec (x := r.len) (y := i) (by omega))
  obtain ⟨a, ha, av⟩ := success (Usize.sub_spec (x := b) (y := n) (by omega))
  obtain ⟨p, hp, gp, pl, ps⟩ : ∃ p, (if i < a then
        (do let s ← sack.ring.RangeRing.shift_up r 0#usize n i
            let h ← sack.ring.RangeRing.cell s n
            ok { s with head := h })
      else (do let e ← i + n
               sack.ring.RangeRing.shift_down r e n a)) = ok p ∧ Good p ∧ p.len = r.len ∧
      ∀ k < r.len.val - n.val, seat p k = if k < i.val then seat r k else seat r (k + n.val) := by
    by_cases front : i < a
    · obtain ⟨e, he, ev⟩ := success (Usize.add_spec (x := 0#usize) (y := i) (by scalar_tac))
      have ev' : e.val = i.val := by scalar_tac
      have zero : (0#usize).val = 0 := rfl
      obtain ⟨s, hs, gs, sp, ss⟩ := shift_up_loop_spec n 0#usize (by omega) _ r e g rfl (by scalar_tac)
      have sc := sp.cells
      have sh : s.head.val = r.head.val := by rw [sp.head]
      obtain ⟨h, hh', hv⟩ := cell_spec gs n (.inl (by scalar_tac))
      have hlt : h.val < s.cells.length := hv ▸ spot_lt gs.head (by scalar_tac)
      refine ⟨{ s with head := h }, ?_, ⟨.inl hlt, gs.fits⟩, sp.len, ?_⟩
      · simp only [front, ↓reduceIte, sack.ring.RangeRing.shift_up, he, bind_ok, hs, hh']
      · intro k hk
        have big : k + n.val < r.cells.length := by omega
        have : spot s.cells.length h.val k = spot s.cells.length s.head.val (k + n.val) := by
          rw [hv, sc, sh]; unfold spot; split <;> split <;> split <;> omega
        have moved : seat { s with head := h } k = seat s (k + n.val) := by simp only [seat, this]
        rw [moved, ss _ big, zero]
        by_cases lt : k < i.val
        · rw [ite_eq_left lt, ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right lt, ite_eq_right (by omega)]
    · obtain ⟨e, he, ev⟩ := success (Usize.add_spec (x := i) (y := n) (by scalar_tac))
      obtain ⟨p, hp, gp, sp, ps⟩ := shift_down_loop_spec n e a (by omega) _ r e g rfl (by omega) (by omega)
      refine ⟨p, by simp only [front, ↓reduceIte, he, bind_ok, sack.ring.RangeRing.shift_down, hp], gp, sp.len, ?_⟩
      intro k hk
      rw [ps k (by omega)]
      by_cases lt : k < i.val
      · rw [ite_eq_left lt, ite_eq_right (by omega)]
      · rw [ite_eq_right lt, ite_eq_left (by omega)]
  obtain ⟨l, hl', lv⟩ := success (Usize.sub_spec (x := r.len) (y := n) (by omega))
  refine ⟨{ p with len := l }, ?_, ⟨gp.head, ?_⟩, remove_view hi (by show l.val = _; omega) ps⟩
  · simp only [sack.ring.RangeRing.remove, z', ↓reduceIte, hb, ha, bind_ok]
    rw [hp]
    simp only [bind_ok, pl, hl']
  · have := gp.fits
    rw [pl] at this
    show l.val ≤ p.cells.length
    omega

end Ring

end SackProof
