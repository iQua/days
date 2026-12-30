import Proof.Sack.Score

/-!
# Reading the Rust scoreboard: IsLost, pipe and the holes
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec

theorem enough_spec (q o m : U64) : sack.enough q o m = ok (decide (enough m.val q.val o.val)) := by
  have three : sack.DUP_THRESH.val = 3 := by simp only [sack.DUP_THRESH]; rfl
  have iff : enough m.val q.val o.val ↔ 3 ≤ q.val ∨ 2 * m.val < o.val := Iff.rfl
  unfold sack.enough
  by_cases a : q ≥ sack.DUP_THRESH
  · have : 3 ≤ q.val := three ▸ (show sack.DUP_THRESH.val ≤ q.val from a)
    simp only [a, ↓reduceIte, decide_eq_true (iff.mpr (.inl this))]
  · have n : ¬ 3 ≤ q.val := fun h => a (show sack.DUP_THRESH.val ≤ q.val by omega)
    simp only [a, ↓reduceIte]
    by_cases b : o > m
    · have b' : m.val < o.val := b
      obtain ⟨d, hd, dv⟩ := success (U64.sub_spec (x := o) (y := m) (by omega))
      simp only [b, ↓reduceIte, hd, bind_ok, Result.ok.injEq, decide_eq_decide]
      rw [iff]
      constructor
      · intro h; have : m.val < d.val := h; right; omega
      · rintro (h | h)
        · exact absurd h n
        · show m.val < d.val; omega
    · have b' : ¬ m.val < o.val := b
      simp only [b, ↓reduceIte]
      rw [decide_eq_false]
      rw [iff]; omega

theorem Stands.len {b : Board} {una nxt : ℕ} {rs : List Range} (st : Stands b una nxt rs) : b.ranges.len.val = rs.length := by
  rw [← Ring.view_length, st.view]

/-! ## IsLost -/

theorem is_lost_loop_spec {b : Board} {una nxt : ℕ} {rs : List Range} (st : Stands b una nxt rs) (s m : U64) (lt : s.val < nxt) :
    ∀ (n : ℕ) (L S : List Range) (i : Usize) (q o : U64), rs = L ++ S → L.length = n → i.val = n → (∀ r ∈ S, s.val + 1 < r.2) →
      q.val = S.length → o.val = overlap s.val S → ¬ enough m.val S.length (overlap s.val S) →
      (∀ r ∈ L, r.2 + overlap s.val S ≤ U64.max) →
      sack.SackSender.is_lost_loop b.ranges s m i q o = ok (isLost m.val rs s.val) := by
  intro n
  induction n with
  | zero =>
    intro L S i q o e hL hi above hq ho ne _
    have : L = [] := List.length_eq_zero_iff.mp hL
    subst this
    have stop : ¬ i > 0#usize := by scalar_tac
    rw [sack.SackSender.is_lost_loop, ite_eq_right stop, e, lost_from_top m.val above, List.filter_nil, List.length_nil, Nat.zero_add,
      show overlap s.val [] = 0 from rfl, Nat.zero_add, decide_eq_false ne]
  | succ n ih =>
    intro L S i q o e hL hi above hq ho ne room
    obtain ⟨L', r, rfl⟩ : ∃ L' r, L = L' ++ [r] := by
      rcases List.eq_nil_or_concat L with rfl | ⟨L', r, h⟩
      · simp at hL
      · exact ⟨L', r, by rw [h, List.concat_eq_append]⟩
    have hL' : L'.length = n := by simpa using hL
    have e' : rs = L' ++ r :: S := by rw [e]; simp
    have sep := st.within.sep
    have hw := st.word
    have go : i > 0#usize := by scalar_tac
    obtain ⟨j, hj, jv⟩ := success (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jv' : j.val = L'.length := by scalar_tac
    obtain ⟨x, hx, xv⟩ := Ring.get_at st.good (by rw [st.view]; exact e') j jv'
    have x1 : x.start.val = r.1 := by rw [← xv]; rfl
    have x2 : x.end.val = r.2 := by rw [← xv]; rfl
    have one : (1#u64).val = 1 := rfl
    obtain ⟨t, ht, tv⟩ := success (U64.add_spec (x := s) (y := 1#u64) (by scalar_tac))
    rw [one] at tv
    have pos := sep.2 r (by rw [e']; simp)
    have cross := (Separate.append (e' ▸ sep)).2.2
    rw [sack.SackSender.is_lost_loop]
    simp only [go, ↓reduceIte, hj, hx, ht, bind_ok]
    by_cases c : x.end ≤ t
    · have c' : r.2 ≤ s.val + 1 := by have : x.end.val ≤ t.val := c; omega
      have none : (L' ++ [r]).filter (fun r => decide (s.val + 1 < r.2)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · have := cross y hy r List.mem_cons_self; simp; omega
        · rw [List.mem_singleton.mp hy]; simp; omega
      simp only [c, ↓reduceIte]
      rw [e, lost_from_top m.val above, none, List.length_nil, Nat.zero_add, show overlap s.val [] = 0 from rfl, Nat.zero_add,
        decide_eq_false ne]
    · have c' : s.val + 1 < r.2 := by have : ¬ x.end.val ≤ t.val := c; omega
      have small : S.length < 3 := by
        by_contra h; exact ne (.inl (by show 3 ≤ _; omega))
      have r1 := room r (by simp)
      have ov : overlap s.val (r :: S) = r.2 - max r.1 (s.val + 1) + overlap s.val S := by simp [overlap]
      obtain ⟨q1, hq1, qv⟩ := success (U64.add_spec (x := q) (y := 1#u64) (by scalar_tac))
      have mx : (core.cmp.impls.OrdU64.max x.start t).val = max r.1 (s.val + 1) := by
        rw [core.cmp.impls.OrdU64.max_val, x1, tv]
      obtain ⟨d, hd, dv⟩ := success (U64.sub_spec (x := x.end) (y := core.cmp.impls.OrdU64.max x.start t) (by rw [mx, x2]; omega))
      obtain ⟨o1, ho1, ov1⟩ := success (U64.add_spec (x := o) (y := d) (by omega))
      have qv' : q1.val = (r :: S).length := by simp; omega
      have ov' : o1.val = overlap s.val (r :: S) := by omega
      have above' : ∀ y ∈ r :: S, s.val + 1 < y.2 := by
        intro y hy; rcases List.mem_cons.mp hy with rfl | hy
        · exact c'
        · exact above y hy
      simp only [c, ↓reduceIte, hq1, bind_ok, lift, hd, ho1, enough_spec, qv', ov', decide_eq_true_eq]
      by_cases en : enough m.val (r :: S).length (overlap s.val (r :: S))
      · simp only [en, ↓reduceIte]
        rw [e', lost_from_top m.val above', decide_eq_true (enough_mono (by omega) (by omega) en)]
      · simp only [en, ↓reduceIte]
        refine ih L' (r :: S) j q1 o1 e' hL' (by omega) above' qv' ov' en fun y hy => ?_
        have := cross y hy r List.mem_cons_self
        rw [ov]; omega

/-- **`is_lost` is IsLost ().** -/
theorem is_lost_spec {b : Board} {una nxt : ℕ} {rs : List Range} (st : Stands b una nxt rs) (s m : U64) (lt : s.val < nxt) :
    sack.SackSender.is_lost b s m = ok (isLost m.val rs s.val) := by
  have zero : (0#u64).val = 0 := rfl
  simp only [sack.SackSender.is_lost, sack.ring.RangeRing.impl.len, bind_ok]
  exact is_lost_loop_spec st s m lt _ rs [] _ 0#u64 0#u64 (by simp) rfl st.len (by simp) (by simp) (by simp [overlap])
    (by simp [enough, overlap, dupThresh]) fun r hr => by
      have := st.within.high r hr; have := st.word; simp [overlap]; omega

/-! ## Pipe -/

theorem in_flight_loop_spec {b : Board} {una nxt : ℕ} {rs : List Range} (st : Stands b una nxt rs) (lowest m pres : U64)
    (hl : lowest.val = una) :
    ∀ (n : ℕ) (L S : List Range) (i : Usize) (u q o p : U64), rs = L ++ S → L.length = n → i.val = n → Ascending u.val una L →
      (∀ r ∈ S, u.val ≤ r.1 ∧ r.1 < r.2) → q.val = S.length → o.val = octets S → ¬ enough m.val S.length (octets S) →
      octets S + u.val ≤ U64.max → p.val + (u.val - una) ≤ U64.max →
      ∃ w, sack.SackSender.in_flight_loop b.ranges lowest m pres i u q o p = ok w ∧
        w.val = p.val + quiet m.val pres.val rs (holes u.val una L) := by
  intro n
  induction n with
  | zero =>
    intro L S i u q o p e hL hi asc above hq ho ne r1 r2
    have : L = [] := List.length_eq_zero_iff.mp hL
    subst this
    have stop : ¬ i > 0#usize := by scalar_tac
    have mx : (core.cmp.impls.OrdU64.max lowest pres).val = max una pres.val := by rw [core.cmp.impls.OrdU64.max_val, hl]
    obtain ⟨w, hw, wv⟩ := success (U64.add_spec (x := p) (y := core.num.U64.saturating_sub u (core.cmp.impls.OrdU64.max lowest pres))
      (by rw [sat_sub_val, mx]; omega))
    refine ⟨w, by rw [sack.SackSender.in_flight_loop]; simp only [stop, ↓reduceIte, lift, bind_ok, hw], ?_⟩
    rw [wv, sat_sub_val, mx, holes]
    congr 1
    refine (quiet_top ?_).symm
    by_cases lt : una < u.val
    · left
      rw [e, lost_above m.val (L := []) (by simp) (fun r hr => by have := above r hr; omega), decide_eq_false ne]
    · right; omega
  | succ n ih =>
    intro L S i u q o p e hL hi asc above hq ho ne r1 r2
    obtain ⟨L', r, rfl⟩ : ∃ L' r, L = L' ++ [r] := by
      rcases List.eq_nil_or_concat L with rfl | ⟨L', r, h⟩
      · simp at hL
      · exact ⟨L', r, by rw [h, List.concat_eq_append]⟩
    have hL' : L'.length = n := by simpa using hL
    have e' : rs = L' ++ r :: S := by rw [e]; simp
    obtain ⟨asc', pos, top⟩ := asc.front
    have le' := asc'.le
    have go : i > 0#usize := by scalar_tac
    obtain ⟨j, hj, jv⟩ := success (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jv' : j.val = L'.length := by scalar_tac
    obtain ⟨x, hx, xv⟩ := Ring.get_at st.good (by rw [st.view]; exact e') j jv'
    have x1 : x.start.val = r.1 := by rw [← xv]; rfl
    have x2 : x.end.val = r.2 := by rw [← xv]; rfl
    have one : (1#u64).val = 1 := rfl
    have small : S.length < 3 := by
      by_contra h; exact ne (.inl (by show 3 ≤ _; omega))
    have mx : (core.cmp.impls.OrdU64.max x.end pres).val = max r.2 pres.val := by rw [core.cmp.impls.OrdU64.max_val, x2]
    obtain ⟨p1, hp1, pv⟩ := success (U64.add_spec (x := p) (y := core.num.U64.saturating_sub u (core.cmp.impls.OrdU64.max x.end pres))
      (by rw [sat_sub_val, mx]; omega))
    rw [sat_sub_val, mx] at pv
    obtain ⟨q1, hq1, qv⟩ := success (U64.add_spec (x := q) (y := 1#u64) (by scalar_tac))
    obtain ⟨d, hd, dv⟩ := success (U64.sub_spec (x := x.end) (y := x.start) (by omega))
    have oc : octets (r :: S) = r.2 - r.1 + octets S := by simp [octets]
    obtain ⟨o1, ho1, ov⟩ := success (U64.add_spec (x := o) (y := d) (by omega))
    have qv' : q1.val = (r :: S).length := by simp; omega
    have ov' : o1.val = octets (r :: S) := by omega
    have above' : ∀ y ∈ r :: S, x.start.val ≤ y.1 ∧ y.1 < y.2 := by
      intro y hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x1.le, pos⟩
      · have := above y hy; exact ⟨by omega, this.2⟩
    have topmost : quiet m.val pres.val rs (if r.2 < u.val then [(r.2, u.val)] else []) = u.val - max r.2 pres.val := by
      refine quiet_top ?_
      by_cases lt : r.2 < u.val
      · left
        rw [e, lost_above m.val (fun y hy => ?_) (fun y hy => by have := above y hy; omega), decide_eq_false ne]
        rcases List.mem_append.mp hy with hy | hy
        · have := (Separate.append (e' ▸ st.within.sep)).2.2 y hy r List.mem_cons_self; omega
        · rw [List.mem_singleton.mp hy]; omega
      · right; omega
    rw [holes_append, quiet_append, topmost]
    rw [sack.SackSender.in_flight_loop]
    simp only [go, ↓reduceIte, hj, hx, bind_ok, lift, hp1, hq1, hd, ho1, enough_spec, qv', ov', decide_eq_true_eq]
    by_cases en : enough m.val (r :: S).length (octets (r :: S))
    · refine ⟨p1, by simp only [en, ↓reduceIte], ?_⟩
      rw [e', quiet_lost asc' (fun y hy => x1 ▸ above' y hy) en, pv]; omega
    · obtain ⟨w, hw, wv⟩ := ih L' (r :: S) j x.start q1 o1 p1 e' hL' (by omega) (x1 ▸ asc') above' qv' ov' en
        (by omega) (by omega)
      refine ⟨w, by simp only [en, ↓reduceIte, hw], ?_⟩
      rw [wv, pv, x1]; omega

/-- **`in_flight` is the first part of SetPipe ().** -/
theorem in_flight_spec {b : Board} {una nxt : U64} {rs : List Range} (st : Stands b una.val nxt.val rs) (m pres : U64) :
    ∃ w, sack.SackSender.in_flight b una nxt m pres = ok w ∧ w.val = quiet m.val pres.val rs (holes nxt.val una.val rs) := by
  have zero : (0#u64).val = 0 := rfl
  have word := st.word
  obtain ⟨w, hw, wv⟩ := in_flight_loop_spec st una m pres rfl _ rs [] b.ranges.len nxt 0#u64 0#u64 0#u64 (by simp) rfl st.len
    (st.within.ascending st.le) (by simp) (by simp) (by simp [octets]) (by simp [enough, octets, dupThresh]) (by simp [octets]; omega) (by omega)
  exact ⟨w, by simp only [sack.SackSender.in_flight, sack.ring.RangeRing.impl.len, bind_ok, hw], by rw [wv, zero, Nat.zero_add]⟩

/-! ## The holes -/

theorem Ascending.skip {nxt : ℕ} {D : List Range} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a (rs ++ D) →
    Ascending nxt ((rs.getLast?.map Prod.snd).getD a) D
  | [], _, h => h
  | r :: rs, a, h => by
    have e : ((r :: rs).getLast?.map Prod.snd).getD a = (rs.getLast?.map Prod.snd).getD r.2 := by
      rw [List.getLast?_cons]; cases rs.getLast? <;> rfl
    rw [e]; exact Ascending.skip h.2.2

/-- **`hole_from` finds the smallest octet at or beyond `from` that is not SACKed.** -/
theorem hole_from_spec {b : Board} {una : ℕ} {nxt : U64} {rs : List Range} (st : Stands b una nxt.val rs) (start : U64) (le : una ≤ start.val) :
    ∃ o, sack.SackSender.hole_from b start nxt = ok o ∧ o.map pair = holeFrom nxt.val una rs start.val := by
  have asc := st.within.ascending st.le
  by_cases c : nxt ≤ start
  · exact ⟨none, by simp only [sack.SackSender.hole_from, c, ↓reduceIte], (holeFrom_none asc c).symm⟩
  have lt : start.val < nxt.val := by have : ¬ nxt.val ≤ start.val := c; omega
  have one : (1#u64).val = 1 := rfl
  obtain ⟨t, ht, tv⟩ := success (U64.add_spec (x := start) (y := 1#u64) (by scalar_tac))
  obtain ⟨k, A, B, hk, hv, kv, left, right⟩ := Ring.first_ending_at_spec st.good t (by rw [st.view]; exact ends_of_separate st.within.sep)
  rw [st.view] at hv
  have len : b.ranges.len.val = A.length + B.length := by rw [st.len, hv]; simp
  have sepB := (Separate.append (hv ▸ st.within.sep)).2.1
  have low : (A.getLast?.map Prod.snd).getD una ≤ start.val := by
    cases h : A.getLast? with
    | none => simpa using le
    | some a => have := left a (List.mem_of_getLast? h); simp; omega
  rw [hv, holeFrom_skip (hv ▸ asc) (fun r hr => by have := left r hr; omega),
    holeFrom_here (Ascending.skip (hv ▸ asc)) sepB low lt (fun r hr => by have := right r hr; omega)]
  simp only [sack.SackSender.hole_from, c, ↓reduceIte, ht, hk, sack.ring.RangeRing.impl.len, bind_ok]
  cases B with
  | nil =>
    have c1 : ¬ k < b.ranges.len := by simp at len; scalar_tac
    have c2 : start < nxt := lt
    refine ⟨some ⟨start, nxt⟩, ?_, rfl⟩
    simp only [c1, ↓reduceIte, bind_ok]
    change (do let e ← (if k < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k; ok r.start) else ok nxt)
               if start < e then ok (some (⟨start, e⟩ : sack.Range)) else ok none) = _
    simp only [c1, ↓reduceIte, bind_tc_ok, c2]
  | cons r D =>
    have c1 : k < b.ranges.len := by simp at len; scalar_tac
    obtain ⟨x, hx, xv⟩ := Ring.get_at st.good (by rw [st.view]; exact hv) k kv
    have x1 : x.start.val = r.1 := by rw [← xv]; rfl
    have x2 : x.end.val = r.2 := by rw [← xv]; rfl
    by_cases c2 : x.start ≤ start
    · have c2' : ¬ start.val < r.1 := by have : x.start.val ≤ start.val := c2; omega
      obtain ⟨k1, hk1, k1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have k1v' : k1.val = k.val + 1 := by scalar_tac
      simp only [c1, ↓reduceIte, hx, bind_ok, c2, hk1, c2']
      cases D with
      | nil =>
        have c3 : ¬ k1 < b.ranges.len := by simp at len; scalar_tac
        by_cases c4 : x.end < nxt
        · have c4' : r.2 < nxt.val := by rw [← x2]; exact c4
          refine ⟨some ⟨x.end, nxt⟩, ?_, by simp [c4', pair, x2]⟩
          change (do let e ← (if k1 < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k1; ok r.start) else ok nxt)
                     if x.end < e then ok (some (⟨x.end, e⟩ : sack.Range)) else ok none) = _
          simp only [c3, ↓reduceIte, bind_tc_ok, c4]
        · have c4' : ¬ r.2 < nxt.val := by rw [← x2]; exact c4
          refine ⟨none, ?_, by simp [c4']⟩
          change (do let e ← (if k1 < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k1; ok r.start) else ok nxt)
                     if x.end < e then ok (some (⟨x.end, e⟩ : sack.Range)) else ok none) = _
          simp only [c3, ↓reduceIte, bind_tc_ok, c4]
      | cons q D =>
        have c3 : k1 < b.ranges.len := by simp at len; scalar_tac
        obtain ⟨y, hy, yv⟩ := Ring.get_at (A := A ++ [r]) (b := q) (B := D) st.good (by rw [st.view, hv]; simp) k1 (by simp; omega)
        have y1 : y.start.val = q.1 := by rw [← yv]; rfl
        have gap := (List.pairwise_cons.mp sepB.1).1 q List.mem_cons_self
        have c4 : x.end < y.start := by show x.end.val < y.start.val; omega
        refine ⟨some ⟨x.end, y.start⟩, ?_, by simp [pair, x2, y1]⟩
        change (do let e ← (if k1 < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k1; ok r.start) else ok nxt)
                   if x.end < e then ok (some (⟨x.end, e⟩ : sack.Range)) else ok none) = _
        simp only [c3, ↓reduceIte, hy, bind_tc_ok, c4]
    · have c2' : start.val < r.1 := by have : ¬ x.start.val ≤ start.val := c2; omega
      have c4 : start < x.start := by show start.val < x.start.val; omega
      refine ⟨some ⟨start, x.start⟩, ?_, by simp [c2', pair, x1]⟩
      simp only [c1, ↓reduceIte, hx, bind_ok, c2]
      change (do let e ← (if k < b.ranges.len then (do let r ← sack.ring.RangeRing.get b.ranges k; ok r.start) else ok nxt)
                 if start < e then ok (some (⟨start, e⟩ : sack.Range)) else ok none) = _
      simp only [c1, ↓reduceIte, hx, bind_tc_ok, c4]

/-- **`last_hole` is the highest hole.** -/
theorem last_hole_spec {b : Board} {una nxt : U64} {rs : List Range} (st : Stands b una.val nxt.val rs) :
    ∃ o, sack.SackSender.last_hole b una nxt = ok o ∧ o.map pair = (holes nxt.val una.val rs).getLast? := by
  have asc := st.within.ascending st.le
  have finish : ∀ u v : U64, ∃ o, (if u < v then ok (some (⟨u, v⟩ : sack.Range)) else ok none) = ok o ∧
      o.map pair = if u.val < v.val then some (u.val, v.val) else none := by
    intro u v
    by_cases c : u < v
    · have c' : u.val < v.val := c
      exact ⟨some ⟨u, v⟩, by simp only [c, ↓reduceIte], by simp [c', pair]⟩
    · have c' : ¬ u.val < v.val := c
      exact ⟨none, by simp only [c, ↓reduceIte], by simp [c']⟩
  have len := st.len
  simp only [sack.SackSender.last_hole, sack.ring.RangeRing.impl.len, bind_ok]
  rcases List.eq_nil_or_concat rs with rfl | ⟨L, r, h⟩
  · have c : ¬ b.ranges.len > 0#usize := by simp at len; scalar_tac
    simp only [c, ↓reduceIte, bind_ok]
    obtain ⟨o, ho, ov⟩ := finish una nxt
    exact ⟨o, ho, by rw [ov, holes]; split <;> rfl⟩
  rw [List.concat_eq_append] at h
  subst h
  simp only [List.length_append, List.length_singleton] at len
  have c : b.ranges.len > 0#usize := by scalar_tac
  obtain ⟨j, hj, jv⟩ := success (Usize.sub_spec (x := b.ranges.len) (y := 1#usize) (by scalar_tac))
  have jv' : j.val = L.length := by scalar_tac
  obtain ⟨x, hx, xv⟩ := Ring.get_at (B := []) st.good (by rw [st.view]) j jv'
  have x1 : x.start.val = r.1 := by rw [← xv]; rfl
  have x2 : x.end.val = r.2 := by rw [← xv]; rfl
  rw [last_hole asc st.within.sep]
  simp only [c, ↓reduceIte, hj, hx, bind_ok]
  by_cases top : x.end < nxt
  · have top' : r.2 < nxt.val := by rw [← x2]; exact top
    simp only [top, ↓reduceIte, bind_ok, top']
    obtain ⟨o, ho, ov⟩ := finish x.end nxt
    refine ⟨o, ho, ?_⟩
    rw [ov, x2, ite_eq_left top']
  · have top' : ¬ r.2 < nxt.val := by rw [← x2]; exact top
    simp only [top, ↓reduceIte, top']
    obtain ⟨z, hz, zv⟩ : ∃ z, (if b.ranges.len > 1#usize then
          (do let i4 ← b.ranges.len - 2#usize
              let r ← sack.ring.RangeRing.get b.ranges i4
              ok r.end)
        else ok una) = ok z ∧ z.val = (L.getLast?.map Prod.snd).getD una.val := by
      rcases List.eq_nil_or_concat L with rfl | ⟨L', q, h⟩
      · have c1 : ¬ b.ranges.len > 1#usize := by simp at len; scalar_tac
        exact ⟨una, by simp only [c1, ↓reduceIte], rfl⟩
      · rw [List.concat_eq_append] at h
        subst h
        simp only [List.length_append, List.length_singleton] at len
        have two : (2#usize).val = 2 := rfl
        have one : (1#usize).val = 1 := rfl
        have c1 : b.ranges.len > 1#usize := by show (1#usize).val < b.ranges.len.val; omega
        obtain ⟨i, hi, iv⟩ := success (Usize.sub_spec (x := b.ranges.len) (y := 2#usize) (by omega))
        have iv' : i.val = L'.length := by omega
        obtain ⟨y, hy, yv⟩ := Ring.get_at (A := L') (b := q) (B := [r]) st.good (by rw [st.view]; simp) i iv'
        exact ⟨y.end, by simp only [c1, ↓reduceIte, hi, hy, bind_ok], by simp [← yv, pair]⟩
    rw [hz]
    simp only [bind_ok]
    obtain ⟨o, ho, ov⟩ := finish z x.start
    refine ⟨o, ho, ?_⟩
    rw [ov, zv, x1]

end SackProof
