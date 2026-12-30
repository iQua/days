import Proof.Sack.Octets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The scoreboard stays a scoreboard

* `Within`: separate, ascending ranges of `[una, nxt)`. `beyond_within`, `mark_within` and `update_within`: Update () keeps it,
  whatever blocks an ACK has.
* `mark_split`, `mark_covered`: a block changes only the ranges that it touches.
* `bare` counts octets that are not SACKed. `octets_bare`: the SACKed ones are the others. `bare_mark`: a block takes away
  exactly its own.
-/

namespace SackSpec

/-- The SACKed octets of `[una, nxt)`. -/
structure Within (una nxt : ℕ) (rs : List Range) : Prop where
  sep : Separate rs
  low : ∀ r ∈ rs, una ≤ r.1
  high : ∀ r ∈ rs, r.2 ≤ nxt

theorem Within.nil (una nxt : ℕ) : Within una nxt [] := ⟨⟨.nil, by simp⟩, by simp, by simp⟩

theorem Within.mono {una nxt nxt' : ℕ} {rs : List Range} (w : Within una nxt rs) (le : nxt ≤ nxt') : Within una nxt' rs :=
  ⟨w.sep, w.low, fun r hr => (w.high r hr).trans le⟩

theorem Separate.tail {r : Range} {rs : List Range} (s : Separate (r :: rs)) : Separate rs :=
  ⟨(List.pairwise_cons.mp s.1).2, fun q hq => s.2 q (List.mem_cons_of_mem _ hq)⟩

theorem Separate.append {A B : List Range} (s : Separate (A ++ B)) :
    Separate A ∧ Separate B ∧ ∀ a ∈ A, ∀ b ∈ B, a.2 < b.1 := by
  obtain ⟨p, q, r⟩ := List.pairwise_append.mp s.1
  exact ⟨⟨p, fun x hx => s.2 x (List.mem_append_left _ hx)⟩, ⟨q, fun x hx => s.2 x (List.mem_append_right _ hx)⟩, r⟩

theorem Within.ascending {nxt : ℕ} : ∀ {rs : List Range} {una : ℕ}, Within una nxt rs → una ≤ nxt → Ascending nxt una rs
  | [], _, _, le => le
  | r :: rs, una, w, le => by
    have p := List.pairwise_cons.mp w.sep.1
    exact ⟨w.low r List.mem_cons_self, w.sep.2 r List.mem_cons_self,
      Within.ascending ⟨w.sep.tail, fun q hq => (p.1 q hq).le, fun q hq => w.high q (List.mem_cons_of_mem _ hq)⟩
        (w.high r List.mem_cons_self)⟩

/-- Two octets for each range but the last: so many ranges fit. -/
theorem Within.length {nxt : ℕ} : ∀ {rs : List Range} {una : ℕ}, Within una nxt rs → una ≤ nxt → 2 * rs.length ≤ nxt - una + 1
  | [], _, _, _ => by simp
  | [r], una, w, _ => by
    have := w.low r List.mem_cons_self
    have := w.high r List.mem_cons_self
    have := w.sep.2 r List.mem_cons_self
    simp; omega
  | r :: q :: rs, una, w, le => by
    have p := List.pairwise_cons.mp w.sep.1
    have ih := Within.length (una := r.2 + 1) (rs := q :: rs)
      ⟨w.sep.tail, fun q hq => p.1 q hq, fun q hq => w.high q (List.mem_cons_of_mem _ hq)⟩ (by
        have := p.1 q List.mem_cons_self
        have := w.sep.2 q (by simp)
        have := w.high q (by simp)
        omega)
    have := w.low r List.mem_cons_self
    have := w.sep.2 r List.mem_cons_self
    have := p.1 q List.mem_cons_self
    have := w.sep.2 q (by simp)
    have := w.high q (by simp)
    simp only [List.length_cons] at ih ⊢
    omega

/-! ## Update () -/

/-- What lies below `una` goes, and the first range that stays is cut. -/
theorem beyond_split {una : ℕ} {D E : List Range} (sep : Separate (D ++ E)) (low : ∀ d ∈ D, d.2 ≤ una)
    (stays : ∀ c, E.head? = some c → una < c.2) :
    beyond una (D ++ E) = (match E with | [] => [] | c :: E => (max c.1 una, c.2) :: E) := by
  have none : D.filter (fun r => decide (una < r.2)) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; have := low r hr; simp; omega
  rw [beyond, List.filter_append, none, List.nil_append]
  cases E with
  | nil => rfl
  | cons c E =>
    have sE := (Separate.append sep).2.1
    have p := List.pairwise_cons.mp sE.1
    have lt := stays c rfl
    have all : (c :: E).filter (fun r => decide (una < r.2)) = c :: E := by
      rw [List.filter_eq_self]
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simpa using lt
      · have := p.1 r hr; have := sE.2 r (List.mem_cons_of_mem _ hr); simp; omega
    rw [all, List.map_cons]
    congr 1
    conv_rhs => rw [← List.map_id E]
    apply List.map_congr_left
    intro r hr
    have := p.1 r hr
    show (max r.1 una, r.2) = r
    rw [Nat.max_eq_left (by omega)]

theorem beyond_within {old una nxt : ℕ} {rs : List Range} (w : Within old nxt rs) : Within una nxt (beyond una rs) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [beyond, List.pairwise_map]
    refine (w.sep.1.filter _).imp_of_mem fun {r q} hr hq lt => ?_
    have : una < r.2 := by simpa using (List.mem_filter.mp hr).2
    show r.2 < max q.1 una
    omega
  all_goals
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq, lt⟩ := List.mem_filter.mp hq
    have := w.sep.2 q hq
    have := w.high q hq
    simp only [decide_eq_true_eq] at lt
    simp only
    omega

theorem beyond_self {una nxt : ℕ} {rs : List Range} (w : Within una nxt rs) : beyond una rs = rs := by
  have all : rs.filter (fun r => decide (una < r.2)) = rs := by
    rw [List.filter_eq_self]; intro r hr
    have := w.low r hr; have := w.sep.2 r hr; simp; omega
  rw [beyond, all]
  conv_rhs => rw [← List.map_id rs]
  apply List.map_congr_left
  intro r hr
  have := w.low r hr
  show (max r.1 una, r.2) = r
  rw [Nat.max_eq_left this]

theorem mark_within {una nxt : ℕ} {rs : List Range} (w : Within una nxt rs) {b : Range} (low : una ≤ b.1) (pos : b.1 < b.2)
    (high : b.2 ≤ nxt) : Within una nxt (mark rs b) := by
  obtain ⟨h1, h2, -, -, -⟩ := joined_ends b.1 b.2 rs
  refine ⟨mark_separate w.sep pos, ?_, ?_⟩ <;>
    simp only [mark, List.mem_append, List.mem_cons, List.mem_filter] <;>
    rintro r (⟨hr, _⟩ | rfl | ⟨hr, _⟩)
  · exact w.low r hr
  · rcases h1 with e | ⟨q, hq, -, e⟩
    · omega
    · rw [e]; exact w.low q hq
  · exact w.low r hr
  · exact w.high r hr
  · rcases h2 with e | ⟨q, hq, -, e⟩
    · omega
    · rw [e]; exact w.high q hq
  · exact w.high r hr

/-- One block of `update`. -/
def markPart (una nxt : ℕ) (rs : List Range) (b : Range) : List Range :=
  if max b.1 una < min b.2 nxt then mark rs (max b.1 una, min b.2 nxt) else rs

theorem update_eq (una nxt : ℕ) (rs blocks : List Range) :
    update una nxt rs blocks = blocks.foldl (markPart una nxt) (beyond una rs) := rfl

theorem markPart_within {una nxt : ℕ} {rs : List Range} (w : Within una nxt rs) (b : Range) :
    Within una nxt (markPart una nxt rs b) := by
  unfold markPart
  split
  · exact mark_within w (by simp) (by assumption) (by simp)
  · exact w

theorem marks_within {una nxt : ℕ} : ∀ (blocks : List Range) {rs : List Range}, Within una nxt rs →
    Within una nxt (blocks.foldl (markPart una nxt) rs)
  | [], _, w => w
  | b :: bs, _, w => marks_within bs (markPart_within w b)

/-- **Update () keeps a scoreboard, whatever the blocks are.** -/
theorem update_within {old una nxt : ℕ} {rs : List Range} (w : Within old nxt rs) (blocks : List Range) :
    Within una nxt (update una nxt rs blocks) := marks_within blocks (beyond_within w)

/-! ## A block changes only what it touches -/

theorem mark_split {A M C : List Range} {s e : ℕ} (sep : Separate (A ++ M ++ C)) (pos : s < e) (left : ∀ a ∈ A, a.2 < s)
    (near : ∀ m ∈ M, m.1 ≤ e ∧ s ≤ m.2) (right : ∀ c ∈ C, e < c.1) :
    mark (A ++ M ++ C) (s, e) = A ++ M.foldl (fun j r => (min j.1 r.1, max j.2 r.2)) (s, e) :: C := by
  have fA {p : Range → Bool} (h : ∀ a ∈ A, p a = true) : A.filter p = A := List.filter_eq_self.mpr h
  have pos' := sep.2
  simp only [List.mem_append] at pos'
  have t1 : (A ++ M ++ C).filter (fun r => decide (r.2 < s)) = A := by
    rw [List.filter_append, List.filter_append, fA (by intro a ha; simpa using left a ha),
      List.filter_eq_nil_iff.mpr (by intro m hm; have := near m hm; simp; omega),
      List.filter_eq_nil_iff.mpr (by intro c hc; have := right c hc; have := pos' c (.inr hc); simp; omega)]
    simp
  have t2 : (A ++ M ++ C).filter (fun r => decide (e < r.1)) = C := by
    rw [List.filter_append, List.filter_append,
      List.filter_eq_nil_iff.mpr (by intro a ha; have := left a ha; have := pos' a (.inl (.inl ha)); simp; omega),
      List.filter_eq_nil_iff.mpr (by intro m hm; have := near m hm; simp; omega),
      List.filter_eq_self.mpr (by intro c hc; simpa using right c hc)]
    simp
  have t3 : (A ++ M ++ C).filter (touches s e) = M := by
    rw [List.filter_append, List.filter_append,
      List.filter_eq_nil_iff.mpr (by intro a ha; have := left a ha; simp [touches]; omega),
      List.filter_eq_self.mpr (by intro m hm; have := near m hm; simp [touches]; omega),
      List.filter_eq_nil_iff.mpr (by intro c hc; have := right c hc; simp [touches]; omega)]
    simp
  simp only [mark, joined, t1, t2, t3]

/-- A block of octets that are all SACKed changes nothing. -/
theorem mark_covered {A C : List Range} {r : Range} {s e : ℕ} (sep : Separate (A ++ r :: C)) (pos : s < e) (left : ∀ a ∈ A, a.2 < s)
    (low : r.1 ≤ s) (high : e ≤ r.2) : mark (A ++ r :: C) (s, e) = A ++ r :: C := by
  have sC := (Separate.append sep).2.1
  have p := List.pairwise_cons.mp sC.1
  have := mark_split (A := A) (M := [r]) (C := C) (s := s) (e := e) (by simpa using sep) pos left
    (by simp; omega) (fun c hc => by have := p.1 c hc; omega)
  simp only [List.append_assoc, List.singleton_append, List.foldl_cons, List.foldl_nil] at this
  rw [this, Nat.min_eq_right low, Nat.max_eq_right high]

/-! ## Counting octets -/

/-- Octets of `[a, b)` below `limit` that are not SACKed. -/
def bare (limit : ℕ) (rs : List Range) (a b : ℕ) : ℕ := ∑ s ∈ Finset.Ico a b, if isSacked rs s then 0 else if s < limit then 1 else 0

theorem bare_le (limit : ℕ) (rs : List Range) (a b : ℕ) : bare limit rs a b ≤ b - a := by
  calc bare limit rs a b ≤ ∑ _s ∈ Finset.Ico a b, 1 := Finset.sum_le_sum fun s _ => by split_ifs <;> omega
    _ = b - a := by simp

theorem bare_split (limit : ℕ) (rs : List Range) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    bare limit rs a c = bare limit rs a b + bare limit rs b c := (Finset.sum_Ico_consecutive _ h h').symm

theorem bare_congr {limit : ℕ} {rs qs : List Range} {a b : ℕ} (same : ∀ s, a ≤ s → s < b → (isSacked rs s ↔ isSacked qs s)) :
    bare limit rs a b = bare limit qs a b := by
  apply Finset.sum_congr rfl
  intro s hs
  have := Finset.mem_Ico.mp hs
  simp only [same s this.1 this.2]

/-- Nothing lies below `limit`. -/
theorem bare_above {limit : ℕ} {rs : List Range} {a b : ℕ} (h : limit ≤ a) : bare limit rs a b = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  have := (Finset.mem_Ico.mp hs).1
  split_ifs <;> omega

/-- The limit can be the end. -/
theorem bare_beyond {limit : ℕ} {rs : List Range} {a b c : ℕ} (h : limit ≤ b) (h' : b ≤ c) (ab : a ≤ b) :
    bare limit rs a c = bare limit rs a b := by rw [bare_split limit rs ab h', bare_above h, Nat.add_zero]

/-- Raising the limit from `l` to `m` adds the octets between them. -/
theorem bare_raise {l m : ℕ} {rs : List Range} {a b : ℕ} (al : a ≤ l) (lm : l ≤ m) (mb : m ≤ b) (free : ∀ s, l ≤ s → s < m → ¬ isSacked rs s) :
    bare m rs a b = bare l rs a b + (m - l) := by
  rw [bare_beyond (le_refl m) mb (al.trans lm), bare_beyond (le_refl l) (lm.trans mb) al, bare_split m rs al lm]
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    have := (Finset.mem_Ico.mp hs).2
    simp [this, this.trans_le lm]
  · rw [← Nat.card_Ico l m, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro s hs
    have := Finset.mem_Ico.mp hs
    simp [free s this.1 this.2, this.2]

/-- **A block takes away its own octets.** -/
theorem bare_mark {limit : ℕ} {rs : List Range} {a b : ℕ} {r : Range} (low : a ≤ r.1) (pos : r.1 ≤ r.2) (high : r.2 ≤ b) :
    bare limit (mark rs r) a b + bare limit rs r.1 r.2 = bare limit rs a b := by
  have inside : bare limit (mark rs r) r.1 r.2 = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [ite_eq_left (mark_octets s |>.mpr (.inr (Finset.mem_Ico.mp hs)))]
  rw [bare_split limit (mark rs r) low (pos.trans high), bare_split limit (mark rs r) pos high, inside,
    bare_split limit rs low (pos.trans high), bare_split limit rs pos high,
    bare_congr (rs := mark rs r) (qs := rs) (a := a) (b := r.1) (fun s _ h => by rw [mark_octets]; constructor <;> [rintro (h | h); intro h] <;> [exact h; omega; exact .inl h]),
    bare_congr (rs := mark rs r) (qs := rs) (a := r.2) (b := b) (fun s h _ => by rw [mark_octets]; constructor <;> [rintro (h | h); intro h] <;> [exact h; omega; exact .inl h])]
  omega

/-- SACKed octets do not count, so the limit can move over them. -/
theorem bare_over {l m : ℕ} {rs : List Range} {a b : ℕ} (lm : l ≤ m) (covered : ∀ s, a ≤ s → l ≤ s → s < m → isSacked rs s) :
    bare m rs a b = bare l rs a b := by
  apply Finset.sum_congr rfl
  intro s hs
  have low := (Finset.mem_Ico.mp hs).1
  by_cases c : isSacked rs s
  · simp only [c, ↓reduceIte]
  · have : ¬ (l ≤ s ∧ s < m) := fun h => c (covered s low h.1 h.2)
    by_cases d : s < l
    · simp only [c, ↓reduceIte, d, d.trans_le lm]
    · simp only [c, ↓reduceIte, d, show ¬ s < m by omega]

/-- The octets that remain when SND.UNA moves. -/
theorem bare_beyond_una {limit una nxt : ℕ} {rs : List Range} : bare limit (beyond una rs) una nxt = bare limit rs una nxt := by
  apply bare_congr
  intro s low _
  simp only [isSacked, beyond, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨q, ⟨hq, _⟩, rfl⟩, l, h⟩
    exact ⟨q, hq, by simp only at l; omega, h⟩
  · rintro ⟨q, hq, l, h⟩
    exact ⟨_, ⟨q, ⟨hq, by omega⟩, rfl⟩, by simp only; omega, h⟩

/-- **The SACKed octets are the others.** -/
theorem octets_bare {nxt : ℕ} : ∀ {rs : List Range} {una : ℕ}, Ascending nxt una rs → octets rs + bare nxt rs una nxt = nxt - una
  | [], una, asc => by
    have : bare nxt [] una nxt = nxt - una := by
      rw [← Nat.card_Ico una nxt, Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro s hs
      have := (Finset.mem_Ico.mp hs).2
      simp [isSacked, this]
    simp [octets, this]
  | r :: rs, una, asc => by
    have ih := octets_bare asc.2.2
    have low : una ≤ r.1 := asc.1
    have pos := asc.2.1
    have high := asc.2.2.le
    have e1 : bare nxt (r :: rs) una r.1 = r.1 - una := by
      rw [← Nat.card_Ico una r.1, Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro s hs
      have := (Finset.mem_Ico.mp hs).2
      rw [ite_eq_right, ite_eq_left (by omega)]
      rintro ⟨q, hq, l, _⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := (asc.2.2.lower q hq).1; omega
    have e2 : bare nxt (r :: rs) r.1 r.2 = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rw [ite_eq_left ⟨r, List.mem_cons_self, Finset.mem_Ico.mp hs⟩]
    have e3 : bare nxt (r :: rs) r.2 nxt = bare nxt rs r.2 nxt := by
      apply bare_congr
      intro s h _
      simp only [isSacked, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact .inr
    rw [bare_split nxt _ low (pos.le.trans high), bare_split nxt _ pos.le high, e1, e2, e3]
    simp only [octets, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **What makes an ACK a duplicate:** its blocks have octets that were not SACKed. -/
theorem octets_lt_iff {una nxt : ℕ} {rs qs : List Range} (h : Ascending nxt una rs) (h' : Ascending nxt una qs) :
    octets rs < octets qs ↔ bare nxt qs una nxt < bare nxt rs una nxt := by
  have := octets_bare h
  have := octets_bare h'
  omega

end SackSpec
