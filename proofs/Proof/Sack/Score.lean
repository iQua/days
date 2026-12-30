import Proof.Sack.Search
import Proof.Sack.Holes

/-!
# The Rust scoreboard is the scoreboard of the specification

`Stands` ties a `SackSender` to the ranges of the specification. Then `mark`, `update`, `is_lost`, `in_flight`, `hole_from`
and `last_hole` of `executor/src/sack.rs` are `mark`, `update`, `isLost`, the first part of `pipe`, `unsacked` and the last
of the `holes`.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec

abbrev Board := sack.SackSender

/-- The ranges of the board are those of the specification. `room`: there is memory for all ranges that can fit. -/
structure Stands (b : Board) (una nxt : ℕ) (rs : List Range) : Prop where
  good : Ring.Good b.ranges
  view : Ring.view b.ranges = rs
  within : Within una nxt rs
  le : una ≤ nxt
  word : nxt ≤ U64.max
  room : nxt - una + 5 ≤ Usize.max

theorem Stands.length {b : Board} {una nxt : ℕ} {rs : List Range} (s : Stands b una nxt rs) :
    2 * rs.length + 4 ≤ Usize.max := by
  have := s.within.length s.le
  have := s.room
  omega

theorem ends_of_separate {rs : List Range} (s : Separate rs) : Ring.Ends rs :=
  s.1.imp_of_mem fun {r q} _ hq lt => by have := s.2 q hq; omega

/-! ## Counting -/

/-- Ranges that a walk from `a` to `b` can meet: only the first can begin before `a`, only the last can end beyond `b`. -/
def Loose (b : ℕ) : ℕ → List Range → Prop
  | _, [] => True
  | a, r :: rs => a ≤ r.2 ∧ r.1 ≤ b ∧ r.1 ≤ r.2 ∧ (∀ q ∈ rs, r.2 ≤ q.1) ∧ Loose b r.2 rs

theorem gaps_nil (limit b a : ℕ) : gaps limit b a [] = bare limit [] a b := by
  have : (Finset.Ico a b).filter (· < limit) = Finset.Ico a (min b limit) := by ext; simp
  simp only [gaps, bare, isSacked, List.not_mem_nil, false_and, exists_false, ↓reduceIte]
  rw [Finset.sum_ite, this]; simp

theorem gaps_bare (limit b : ℕ) : ∀ (rs : List Range) (a : ℕ), Loose b a rs → a ≤ b ∨ rs = [] → gaps limit b a rs = bare limit rs a b
  | [], a, _, _ => gaps_nil limit b a
  | r :: rs, a, l, ab => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := l
    have ab : a ≤ b := by rcases ab with h | h <;> [exact h; exact absurd h (by simp)]
    have left : bare limit (r :: rs) a (max a r.1) = min r.1 limit - a := by
      have e := gaps_nil limit (max a r.1) a
      rw [bare_congr (qs := []), ← e]
      · simp only [gaps]; omega
      · intro s l h
        simp only [isSacked, List.mem_cons, exists_eq_or_imp, List.not_mem_nil, false_and, exists_false, iff_false, not_or]
        refine ⟨by omega, ?_⟩
        rintro ⟨q, hq, l', _⟩
        have := h4 q hq
        omega
    have mid : bare limit (r :: rs) (max a r.1) (min r.2 b) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have := Finset.mem_Ico.mp hs
      rw [ite_eq_left ⟨r, List.mem_cons_self, by omega, by omega⟩]
    have right : bare limit (r :: rs) (min r.2 b) b = gaps limit b r.2 rs := by
      rcases le_or_gt r.2 b with le | gt
      · rw [Nat.min_eq_left le, gaps_bare limit b rs r.2 h5 (.inl le)]
        apply bare_congr
        intro s l _
        simp only [isSacked, List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (h | h)
          · omega
          · exact h
        · exact .inr
      · rw [Nat.min_eq_right gt.le]
        have none : rs = [] := by
          cases rs with
          | nil => rfl
          | cons q rs => have := h4 q List.mem_cons_self; have := h5.2.1; omega
        rw [none]
        simp only [bare, Finset.Ico_self, Finset.sum_empty, gaps]; omega
    rw [bare_split limit (r :: rs) (b := max a r.1) (by omega) (by omega),
      bare_split limit (r :: rs) (a := max a r.1) (b := min r.2 b) (by omega) (by omega), left, mid, right, gaps]
    omega

/-- Some of separate ranges. -/
theorem loose_of_separate {b : ℕ} : ∀ {rs : List Range} {a : ℕ}, Separate rs → (∀ r ∈ rs, a ≤ r.2 ∧ r.1 ≤ b) → Loose b a rs
  | [], _, _, _ => trivial
  | r :: rs, a, s, h => by
    have p := List.pairwise_cons.mp s.1
    have := h r List.mem_cons_self
    refine ⟨this.1, this.2, (s.2 r List.mem_cons_self).le, fun q hq => (p.1 q hq).le, loose_of_separate s.tail fun q hq => ?_⟩
    have := p.1 q hq
    have := s.tail.2 q hq
    exact ⟨by omega, (h q (List.mem_cons_of_mem _ hq)).2⟩

/-! ## Update () -/

/-- The last ranges that a walk does not reach. -/
theorem split_first (p : Range → Bool) : ∀ rs : List Range, ∃ M C, rs = M ++ C ∧ (∀ m ∈ M, p m = true) ∧ ∀ c, C.head? = some c → p c = false
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | r :: rs => by
    by_cases h : p r = true
    · obtain ⟨M, C, e, a, b⟩ := split_first p rs
      exact ⟨r :: M, C, by rw [e]; rfl, by simpa [h] using a, b⟩
    · exact ⟨[], r :: rs, rfl, by simp, by simp [h]⟩

/-- **`mark` is `SackSpec.mark`,** says whether an octet was new, and takes the new octets below HighRxt from `again`. -/
theorem mark_spec {b : Board} {una nxt : ℕ} {rs : List Range} (st : Stands b una nxt rs) (start stop : U64) (low : una ≤ start.val)
    (pos : start.val < stop.val) (high : stop.val ≤ nxt) :
    ∃ n q a, sack.SackSender.mark b start stop = ok (n, { b with ranges := q, again := a }) ∧
      Stands { b with ranges := q, again := a } una nxt (mark rs (start.val, stop.val)) ∧
      a.val = b.again.val - bare b.high_rxt.val rs start.val stop.val ∧
      (n = true ↔ 0 < bare nxt rs start.val stop.val) := by
  have sep := st.within.sep
  obtain ⟨k, A, B, hk, hv, kv, left, right⟩ := Ring.first_ending_at_spec st.good start (by rw [st.view]; exact ends_of_separate sep)
  rw [st.view] at hv
  have sepB := (Separate.append (hv ▸ sep)).2.1
  have len : b.ranges.len.val = A.length + B.length := by rw [← Ring.view_length, st.view, hv]; simp
  by_cases cov : ∃ r C, B = r :: C ∧ r.1 ≤ start.val ∧ stop.val ≤ r.2
  · obtain ⟨r, C, rfl, l, h⟩ := cov
    obtain ⟨x, hx, xv⟩ := Ring.get_at st.good (by rw [st.view, hv]) k kv
    have x1 : x.start.val = r.1 := by rw [← xv]; rfl
    have x2 : x.end.val = r.2 := by rw [← xv]; rfl
    have same : mark rs (start.val, stop.val) = rs := by rw [hv]; exact mark_covered (hv ▸ sep) pos left l h
    have none (limit : ℕ) : bare limit rs start.val stop.val = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have := Finset.mem_Ico.mp hs
      rw [ite_eq_left ⟨r, by rw [hv]; simp, by omega, by omega⟩]
    refine ⟨false, b.ranges, b.again, ?_, by rw [same]; exact st, by rw [none]; rfl, by rw [none]; simp⟩
    have c0 : ¬ b.ranges.len ≤ k := by simp at len; scalar_tac
    have c1 : x.start ≤ start := by scalar_tac
    have c2 : stop ≤ x.end := by scalar_tac
    simp only [sack.SackSender.mark, hk, bind_ok, sack.ring.RangeRing.covers, c0, ↓reduceIte, hx, c1, c2, decide_true]
  · have notcov : sack.ring.RangeRing.covers b.ranges k start stop = ok false := by
      by_cases c0 : b.ranges.len ≤ k
      · simp only [sack.ring.RangeRing.covers, c0, ↓reduceIte]
      · cases B with
        | nil => exact absurd (by simp at len; scalar_tac) c0
        | cons r C =>
          obtain ⟨x, hx, xv⟩ := Ring.get_at st.good (by rw [st.view, hv]) k kv
          have x1 : x.start.val = r.1 := by rw [← xv]; rfl
          have x2 : x.end.val = r.2 := by rw [← xv]; rfl
          by_cases c1 : x.start ≤ start
          · have c2 : ¬ stop ≤ x.end := fun h => cov ⟨r, C, rfl, by scalar_tac, by scalar_tac⟩
            simp only [sack.ring.RangeRing.covers, c0, ↓reduceIte, hx, bind_ok, c1, c2, decide_false]
          · simp only [sack.ring.RangeRing.covers, c0, ↓reduceIte, hx, bind_ok, c1]
    obtain ⟨M, C, rfl, near, far⟩ := split_first (fun r => decide (r.1 ≤ stop.val)) B
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at near far
    have hv' : rs = A ++ M ++ C := by rw [hv, List.append_assoc]
    have sepMC := Separate.append sepB
    have farAll : ∀ c ∈ C, stop.val < c.1 := by
      intro c hc
      cases C with
      | nil => simp at hc
      | cons d C =>
        have := far d rfl
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · have := (List.pairwise_cons.mp sepMC.2.1.1).1 c hc
          have := sepMC.2.1.2 d List.mem_cons_self
          omega
    have nearAll : ∀ m ∈ M, m.1 ≤ stop.val ∧ start.val ≤ m.2 := fun m hm => ⟨near m hm, right m (List.mem_append_left _ hm)⟩
    have count (limit : ℕ) : gaps limit stop.val start.val M = bare limit rs start.val stop.val := by
      rw [gaps_bare limit stop.val M start.val (loose_of_separate sepMC.1 fun m hm => (nearAll m hm).symm) (.inl pos.le)]
      apply bare_congr
      intro s l h
      rw [hv']
      constructor
      · rintro ⟨q, hq, i⟩; exact ⟨q, by simp [hq], i⟩
      · rintro ⟨q, hq, i⟩
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · have := left q hq; omega
        · exact ⟨q, hq, i⟩
        · have := farAll q hq; omega
    have small := bare_le b.high_rxt.val rs start.val stop.val
    have bound := stop.hBounds
    obtain ⟨t, ht, tn, tj, tf⟩ := Ring.absorb_spec st.good k start stop b.high_rxt (by rw [st.view]; exact hv') kv near
      (fun c hc => by have := far c hc; omega) (by rw [count]; scalar_tac)
    obtain ⟨q, hq, gq, qv⟩ := Ring.replace_spec st.good k t.next t.joined (by rw [st.view]; exact hv') kv tn
      (by rw [st.view]; exact st.length)
    have new : 0 < bare nxt rs start.val stop.val := by
      -- the first octet, or the one after the range that has it
      obtain ⟨s, l, h, free⟩ : ∃ s, start.val ≤ s ∧ s < stop.val ∧ ¬ isSacked rs s := by
        have out : ∀ q ∈ A, ∀ s, start.val ≤ s → ¬ s < q.2 := fun q hq s h => by have := left q hq; omega
        cases hB : M ++ C with
        | nil =>
          refine ⟨start.val, le_rfl, pos, ?_⟩
          rintro ⟨q, hq, l, h⟩
          rw [hv, hB, List.append_nil] at hq
          exact out q hq _ le_rfl h
        | cons r D =>
          have p := List.pairwise_cons.mp (hB ▸ sepB).1
          have rr := right r (by rw [hB]; exact List.mem_cons_self)
          by_cases l : r.1 ≤ start.val
          · refine ⟨r.2, rr, by by_contra h; exact cov ⟨r, D, hB, l, by omega⟩, ?_⟩
            rintro ⟨q, hq, l', h'⟩
            rw [hv, hB, List.mem_append, List.mem_cons] at hq
            rcases hq with hq | rfl | hq
            · exact out q hq _ rr h'
            · omega
            · have := p.1 q hq; omega
          · refine ⟨start.val, le_rfl, pos, ?_⟩
            rintro ⟨q, hq, l', h'⟩
            rw [hv, hB, List.mem_append, List.mem_cons] at hq
            rcases hq with hq | rfl | hq
            · exact out q hq _ le_rfl h'
            · omega
            · have := p.1 q hq; have := (hB ▸ sepB).2 r List.mem_cons_self; omega
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨s, Finset.mem_Ico.mpr ⟨l, h⟩, ?_⟩
      rw [ite_eq_right free, ite_eq_left (by omega)]; exact Nat.one_pos
    refine ⟨true, q, core.num.U64.saturating_sub b.again t.fresh, ?_, ⟨gq, ?_, mark_within st.within low pos high, st.le, st.word, st.room⟩, ?_, ?_⟩
    · simp only [sack.SackSender.mark, hk, bind_ok, notcov, Bool.false_eq_true, ↓reduceIte, ht, lift, hq]
    · show Ring.view q = _
      rw [qv, tj, hv', mark_split (hv' ▸ sep) pos left nearAll farAll]; rfl
    · rw [sat_sub_val, tf, count]
    · simp [new]

/-- The blocks of an ACK. -/
def blocksOf (b : sack.SackBlocks) : List Range := (b.ranges.val.take b.count.val).map pair

theorem mark_part_spec {b : Board} {una nxt : U64} {rs : List Range} (st : Stands b una.val nxt.val rs) (x : sack.Range) :
    ∃ n q a, sack.SackSender.mark_part b x una nxt = ok (n, { b with ranges := q, again := a }) ∧
      Stands { b with ranges := q, again := a } una.val nxt.val (markPart una.val nxt.val rs (pair x)) ∧
      a.val = b.again.val - (bare b.high_rxt.val rs una.val nxt.val - bare b.high_rxt.val (markPart una.val nxt.val rs (pair x)) una.val nxt.val) ∧
      (∀ limit, bare limit (markPart una.val nxt.val rs (pair x)) una.val nxt.val ≤ bare limit rs una.val nxt.val) ∧
      (n = true ↔ bare nxt.val (markPart una.val nxt.val rs (pair x)) una.val nxt.val < bare nxt.val rs una.val nxt.val) := by
  have m1 : (core.cmp.impls.OrdU64.max x.start una).val = max x.start.val una.val := core.cmp.impls.OrdU64.max_val _ _
  have m2 : (core.cmp.impls.OrdU64.min x.end nxt).val = min x.end.val nxt.val := core.cmp.impls.OrdU64.min_val _ _
  by_cases c : max x.start.val una.val < min x.end.val nxt.val
  · have c' : ¬ core.cmp.impls.OrdU64.min x.end nxt ≤ core.cmp.impls.OrdU64.max x.start una := by
      intro h; have : (core.cmp.impls.OrdU64.min x.end nxt).val ≤ (core.cmp.impls.OrdU64.max x.start una).val := h
      omega
    obtain ⟨n, q, a, h, st', av, nv⟩ := mark_spec st (core.cmp.impls.OrdU64.max x.start una) (core.cmp.impls.OrdU64.min x.end nxt)
      (by omega) (by omega) (by omega)
    have e : markPart una.val nxt.val rs (pair x) =
        mark rs ((core.cmp.impls.OrdU64.max x.start una).val, (core.cmp.impls.OrdU64.min x.end nxt).val) := by
      rw [m1, m2]; exact ite_eq_left c
    have count (limit : ℕ) := bare_mark (limit := limit) (rs := rs) (a := una.val) (b := nxt.val)
      (r := ((core.cmp.impls.OrdU64.max x.start una).val, (core.cmp.impls.OrdU64.min x.end nxt).val))
      (by simp only; omega) (by simp only; omega) (by simp only; omega)
    have c1 := count b.high_rxt.val
    have c2 := count nxt.val
    refine ⟨n, q, a, by simp only [sack.SackSender.mark_part, lift, bind_ok, c', ↓reduceIte, h], e ▸ st', ?_, ?_, ?_⟩
    · rw [e, av]; simp only at c1 ⊢; omega
    · intro limit; have := count limit; rw [e]; simp only at this ⊢; omega
    · rw [e, nv]; simp only at c2 ⊢; omega
  · have c' : core.cmp.impls.OrdU64.min x.end nxt ≤ core.cmp.impls.OrdU64.max x.start una := by
      show (core.cmp.impls.OrdU64.min x.end nxt).val ≤ (core.cmp.impls.OrdU64.max x.start una).val
      omega
    have e : markPart una.val nxt.val rs (pair x) = rs := ite_eq_right c
    refine ⟨false, b.ranges, b.again, by simp only [sack.SackSender.mark_part, lift, bind_ok, c', ↓reduceIte], by rw [e]; exact st, ?_, ?_, ?_⟩
    · rw [e]; omega
    · intro _; rw [e]
    · rw [e]; simp

theorem update_loop_spec {una nxt : U64} (x : sack.SackBlocks) :
    ∀ (m : ℕ) (b : Board) (rs : List Range) (fresh : Bool) (i : Usize), (blocksOf x).length - i.val = m → i.val ≤ (blocksOf x).length →
      Stands b una.val nxt.val rs →
      ∃ n q a, sack.SackSender.update_loop b una nxt x fresh i = ok (n, { b with ranges := q, again := a }) ∧
        Stands { b with ranges := q, again := a } una.val nxt.val (((blocksOf x).drop i.val).foldl (markPart una.val nxt.val) rs) ∧
        a.val = b.again.val - (bare b.high_rxt.val rs una.val nxt.val -
          bare b.high_rxt.val (((blocksOf x).drop i.val).foldl (markPart una.val nxt.val) rs) una.val nxt.val) ∧
        (∀ limit, bare limit (((blocksOf x).drop i.val).foldl (markPart una.val nxt.val) rs) una.val nxt.val ≤ bare limit rs una.val nxt.val) ∧
        (n = true ↔ fresh = true ∨ bare nxt.val (((blocksOf x).drop i.val).foldl (markPart una.val nxt.val) rs) una.val nxt.val <
          bare nxt.val rs una.val nxt.val) := by
  have four : x.ranges.val.length = 4 := x.ranges.property
  have len : (blocksOf x).length = min x.count.val 4 := by simp only [blocksOf, List.length_map, List.length_take, four]
  have max4 : sack.MAX_BLOCKS.val = 4 := by simp only [sack.MAX_BLOCKS]; rfl
  intro m
  induction m with
  | zero =>
    intro b rs fresh i hm le st
    have e : (blocksOf x).drop i.val = [] := by rw [List.drop_eq_nil_iff]; omega
    rw [e, List.foldl_nil]
    refine ⟨fresh, b.ranges, b.again, ?_, st, by simp, fun _ => le_rfl, by simp⟩
    rw [sack.SackSender.update_loop]
    by_cases c : i < x.count
    · have c' : ¬ i < sack.MAX_BLOCKS := by
        have : i.val < x.count.val := c
        intro h; have : i.val < sack.MAX_BLOCKS.val := h
        omega
      simp only [c, ↓reduceIte, c']
    · simp only [c, ↓reduceIte]
  | succ m ih =>
    intro b rs fresh i hm le st
    have c : i < x.count := by show i.val < x.count.val; omega
    have c' : i < sack.MAX_BLOCKS := by show i.val < sack.MAX_BLOCKS.val; omega
    obtain ⟨y, hy, yv⟩ := success (Array.index_usize_spec x.ranges i (by simp only [Array.length, four]; omega))
    have ye : pair y = (blocksOf x)[i.val]'(by omega) := by
      simp only [blocksOf, List.getElem_map, List.getElem_take, yv]
    obtain ⟨n, q, a, h, st', av, le', nv⟩ := mark_part_spec st y
    obtain ⟨i1, hi1, iv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by scalar_tac
    obtain ⟨n', q', a', h', st'', av', le'', nv'⟩ := ih _ _ (fresh || n) i1 (by omega) (by omega) st'
    have e : (blocksOf x).drop i.val = pair y :: (blocksOf x).drop i1.val := by
      rw [iv', ye, List.drop_eq_getElem_cons]
    rw [e, List.foldl_cons]
    refine ⟨n', q', a', ?_, st'', ?_, fun l => (le'' l).trans (le' l), ?_⟩
    · rw [sack.SackSender.update_loop]
      have fr : (if fresh = true then ok true else ok n) = ok (fresh || n) := by cases fresh <;> rfl
      simp only [c, c', ↓reduceIte, hy, h, bind_ok]
      change Std.bind (if fresh = true then ok true else ok n) _ = _
      rw [fr, bind_ok, hi1, bind_ok]
      exact h'
    · have x1 := le' b.high_rxt.val
      have x2 := le'' b.high_rxt.val
      rw [av']; simp only [av]; omega
    · rw [nv', Bool.or_eq_true, nv]
      have x1 := le' nxt.val
      have x2 := le'' nxt.val
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · right; omega
        · right; omega
      · rintro (h | h)
        · exact .inl (.inl h)
        · by_cases g : bare nxt.val (markPart una.val nxt.val rs (pair y)) una.val nxt.val < bare nxt.val rs una.val nxt.val
          · exact .inl (.inr g)
          · right; omega

/-- **`update` is Update (),** and the ACK is a duplicate exactly if the specification says so. -/
theorem update_spec {b : Board} {old una nxt : U64} {rs : List Range} (st : Stands b old.val nxt.val rs) (le : old.val ≤ una.val)
    (le' : una.val ≤ nxt.val) (x : sack.SackBlocks) :
    ∃ n q a, sack.SackSender.update b old una nxt x = ok (n, { b with ranges := q, again := a }) ∧
      Stands { b with ranges := q, again := a } una.val nxt.val (update una.val nxt.val rs (blocksOf x)) ∧
      a.val = b.again.val - (bare b.high_rxt.val rs old.val nxt.val -
        bare b.high_rxt.val (update una.val nxt.val rs (blocksOf x)) una.val nxt.val) ∧
      bare b.high_rxt.val (update una.val nxt.val rs (blocksOf x)) una.val nxt.val ≤ bare b.high_rxt.val rs old.val nxt.val ∧
      (n = true ↔ octets (beyond una.val rs) < octets (update una.val nxt.val rs (blocksOf x))) := by
  have inside : Within una.val nxt.val (beyond una.val rs) := beyond_within st.within
  have room : nxt.val - una.val + 5 ≤ Usize.max := by have := st.room; omega
  obtain ⟨p, c, hp, sp, cv⟩ : ∃ p c, (if old < una then
        (do let (gone, rr) ← sack.ring.RangeRing.drop_below b.ranges old una b.high_rxt
            let i ← lift (core.num.U64.saturating_sub b.again gone)
            ok { b with ranges := rr, again := i })
      else ok b) = ok ({ b with ranges := p, again := c } : Board) ∧
      Stands { b with ranges := p, again := c } una.val nxt.val (beyond una.val rs) ∧
      c.val = b.again.val - bare b.high_rxt.val rs old.val una.val := by
    by_cases lt : old < una
    · have lt' : old.val < una.val := lt
      obtain ⟨D, E, hv, low, stays⟩ := split_first (fun r => decide (r.2 ≤ una.val)) rs
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at low stays
      have sep := st.within.sep
      have parts := Separate.append (hv ▸ sep)
      have count {F G : List Range} (e : rs = D ++ F ++ G) (far : ∀ r ∈ G, una.val ≤ r.1) (near : ∀ r ∈ F, r.1 ≤ una.val)
          (limit : ℕ) : gaps limit una.val old.val (D ++ F) = bare limit rs old.val una.val := by
        have sepDF := (Separate.append (e ▸ sep)).1
        rw [gaps_bare limit una.val _ old.val (loose_of_separate sepDF fun r hr => ?_) (.inl le)]
        · apply bare_congr
          intro s l h
          rw [e]
          constructor
          · rintro ⟨q, hq, i⟩; exact ⟨q, List.mem_append_left _ hq, i⟩
          · rintro ⟨q, hq, i⟩
            rcases List.mem_append.mp hq with hq | hq
            · exact ⟨q, hq, i⟩
            · have := far q hq; omega
        · have mem : r ∈ rs := by rw [e]; exact List.mem_append_left _ hr
          have := st.within.low r mem
          have := sep.2 r mem
          refine ⟨by omega, ?_⟩
          rcases List.mem_append.mp hr with hr | hr
          · have := low r hr; omega
          · exact near r hr
      have farTail : ∀ c E', E = c :: E' → ∀ r ∈ E', una.val ≤ r.1 := by
        intro c E' e r hr
        have := (List.pairwise_cons.mp (e ▸ parts.2.1).1).1 r hr
        have := stays c (by rw [e]; rfl)
        omega
      have bound := una.hBounds
      have small := bare_le b.high_rxt.val rs old.val una.val
      have g1 : gaps b.high_rxt.val una.val old.val D ≤ U64.max := by
        -- fewer octets than the interval has
        rw [gaps_bare b.high_rxt.val una.val D old.val (loose_of_separate parts.1 fun r hr => ?_) (.inl le)]
        · have := bare_le b.high_rxt.val D old.val una.val; scalar_tac
        · have mem : r ∈ rs := by rw [hv]; exact List.mem_append_left _ hr
          have := st.within.low r mem
          have := sep.2 r mem
          have := low r hr
          omega
      obtain ⟨n, q, h, gq, qv, nv⟩ := Ring.drop_below_spec st.good old una b.high_rxt (by rw [st.view]; exact hv) low stays g1 (by
        intro c hc lt
        cases hE : E with
        | nil => rw [hE] at hc; simp at hc
        | cons d E' =>
          have : d = c := by rw [hE] at hc; simpa using hc
          subst this
          rw [count (G := E') (by rw [hv, hE]; simp) (farTail d E' hE) (by simp; omega)]
          scalar_tac)
      have nv' : n.val = bare b.high_rxt.val rs old.val una.val := by
        rw [nv]
        cases hE : E with
        | nil => exact count (F := []) (G := []) (by rw [hv, hE]; simp) (by simp) (by simp) _
        | cons d E' =>
          by_cases c : d.1 < una.val
          · rw [show ((d :: E').take 1).filter (fun c => decide (c.1 < una.val)) = [d] by simp [c]]
            exact count (G := E') (by rw [hv, hE]; simp) (farTail d E' hE) (by simp; omega) _
          · rw [show ((d :: E').take 1).filter (fun c => decide (c.1 < una.val)) = [] by simp [c]]
            refine count (F := []) (G := d :: E') (by rw [hv, hE]; simp) (fun r hr => ?_) (by simp) _
            rcases List.mem_cons.mp hr with rfl | hr
            · omega
            · exact farTail d E' hE r hr
      refine ⟨q, core.num.U64.saturating_sub b.again n, by simp only [lt, ↓reduceIte, h, bind_ok, lift]; rfl, ⟨gq, ?_, inside, le', st.word, room⟩, ?_⟩
      · show Ring.view q = _
        rw [qv, hv, beyond_split (hv ▸ sep) low stays]
        cases E <;> rfl
      · rw [sat_sub_val, nv']
    · have e : old.val = una.val := by have : ¬ old.val < una.val := lt; omega
      refine ⟨b.ranges, b.again, by simp only [lt, ↓reduceIte], ?_, ?_⟩
      · rw [beyond_self (e ▸ st.within)]; exact e ▸ st
      · rw [e]; simp [bare]
  obtain ⟨n, q, a, h, st', av, leb, nv⟩ := update_loop_spec x _ _ _ false 0#usize rfl (by scalar_tac) sp
  rw [show (0#usize).val = 0 from rfl, List.drop_zero, ← update_eq] at st' av leb nv
  refine ⟨n, q, a, ?_, st', ?_, ?_, ?_⟩
  · simp only [sack.SackSender.update]
    rw [hp, bind_ok, h]
  · have := leb b.high_rxt.val
    have s1 := bare_split b.high_rxt.val rs le le'
    have s2 := bare_beyond_una (limit := b.high_rxt.val) (una := una.val) (nxt := nxt.val) (rs := rs)
    rw [av]; simp only [cv]; omega
  · have := leb b.high_rxt.val
    have s1 := bare_split b.high_rxt.val rs le le'
    have s2 := bare_beyond_una (limit := b.high_rxt.val) (una := una.val) (nxt := nxt.val) (rs := rs)
    omega
  · rw [nv, octets_lt_iff (inside.ascending le') ((update_within st.within _).ascending le')]
    simp

end SackProof
