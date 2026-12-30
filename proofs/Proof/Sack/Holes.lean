import Proof.Sack.Board
import Proof.Sack.Facts

/-!
# What the scoreboard says, from its top

Three ranges above an octet make it lost, so the code reads the scoreboard from the top and stops early.

* `lost_above`: IsLost for an octet below the ranges `S` and above the others depends only on the number and the octets of `S`.
* `quiet_pipe`, `pipe_split`: the first part of `pipe`, hole by hole from the top; the second part is `bare highRxt`.
* `unsacked_split`, `last_hole`: the first hole beyond an octet and the last hole are beside one range.
-/

namespace SackSpec

theorem holes_append (nxt : ℕ) (r : Range) : ∀ (rs : List Range) (a : ℕ),
    holes nxt a (rs ++ [r]) = holes r.1 a rs ++ if r.2 < nxt then [(r.2, nxt)] else []
  | [], a => by simp only [List.nil_append, holes]; split_ifs <;> rfl
  | q :: rs, a => by
    simp only [List.cons_append, holes, holes_append nxt r rs]
    split_ifs <;> rfl

theorem holes_bounds {nxt : ℕ} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a rs → ∀ h ∈ holes nxt a rs, a ≤ h.1 ∧ h.1 < h.2 ∧ h.2 ≤ nxt
  | [], a, _, h, hh => by
    unfold holes at hh
    split_ifs at hh with lt
    · rw [List.mem_singleton.mp hh]; exact ⟨le_rfl, lt, le_rfl⟩
    · simp at hh
  | r :: rs, a, asc, h, hh => by
    have tail : ∀ h ∈ holes nxt r.2 rs, a ≤ h.1 ∧ h.1 < h.2 ∧ h.2 ≤ nxt := fun h hh => by
      have := holes_bounds asc.2.2 h hh
      exact ⟨asc.1.trans (asc.2.1.le.trans this.1), this.2⟩
    unfold holes at hh
    split_ifs at hh with lt
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact ⟨le_rfl, lt, asc.2.1.le.trans asc.2.2.le⟩
      · exact tail h hh
    · exact tail h hh

/-- An octet that is not SACKed lies in a hole. -/
theorem exists_hole {nxt : ℕ} : ∀ {rs : List Range} {a x : ℕ}, Ascending nxt a rs → a ≤ x → x < nxt → ¬ isSacked rs x →
    ∃ h ∈ holes nxt a rs, h.1 ≤ x ∧ x < h.2
  | [], a, x, _, l, u, _ => ⟨(a, nxt), by simp [holes]; omega, l, u⟩
  | r :: rs, a, x, asc, l, u, free => by
    by_cases before : x < r.1
    · exact ⟨(a, r.1), by rw [holes, ite_eq_left (by omega)]; exact List.mem_cons_self, l, before⟩
    · have beyond : r.2 ≤ x := by
        by_contra c; exact free ⟨r, List.mem_cons_self, by omega, by omega⟩
      obtain ⟨h, hh, b⟩ := exists_hole asc.2.2 beyond u fun ⟨q, hq, i⟩ => free ⟨q, List.mem_cons_of_mem _ hq, i⟩
      refine ⟨h, ?_, b⟩
      rw [holes]
      split_ifs
      · exact List.mem_cons_of_mem _ hh
      · exact hh

theorem holes_sorted {nxt : ℕ} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a rs → (holes nxt a rs).Pairwise fun h k => h.2 ≤ k.1
  | [], a, _ => by unfold holes; split_ifs <;> simp
  | r :: rs, a, asc => by
    rw [holes]
    have ih := holes_sorted asc.2.2
    split_ifs
    · refine List.pairwise_cons.mpr ⟨fun k hk => ?_, ih⟩
      have := holes_bounds asc.2.2 k hk
      have := asc.2.1
      simp only; omega
    · exact ih

/-- Ascending up to the first of the ranges above. -/
theorem Ascending.front {nxt : ℕ} {r : Range} : ∀ {rs : List Range} {a : ℕ}, Ascending nxt a (rs ++ [r]) →
    Ascending r.1 a rs ∧ r.1 < r.2 ∧ r.2 ≤ nxt
  | [], _, h => ⟨h.1, h.2.1, h.2.2⟩
  | _ :: _, _, h => ⟨⟨h.1, h.2.1, (Ascending.front h.2.2).1⟩, (Ascending.front h.2.2).2⟩

/-! ## IsLost -/

/-- The condition of IsLost, on the number of sequences and of octets above. -/
def enough (smss sequences octs : ℕ) : Prop := dupThresh ≤ sequences ∨ (dupThresh - 1) * smss < octs

instance (smss sequences octs : ℕ) : Decidable (enough smss sequences octs) := by unfold enough; infer_instance

theorem enough_mono {smss q q' o o' : ℕ} (hq : q ≤ q') (ho : o ≤ o') : enough smss q o → enough smss q' o' := by
  rintro (h | h)
  · exact .inl (h.trans hq)
  · exact .inr (h.trans_le ho)

/-- **IsLost between the ranges `L` and `S`.** -/
theorem lost_above (smss : ℕ) {L S : List Range} {s : ℕ} (below : ∀ r ∈ L, r.2 ≤ s + 1) (above : ∀ r ∈ S, s + 1 ≤ r.1 ∧ r.1 < r.2) :
    isLost smss (L ++ S) s = decide (enough smss S.length (octets S)) := by
  have e1 : L.filter (fun r => decide (s + 1 < r.2)) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; have := below r hr; simp; omega
  have e2 : S.filter (fun r => decide (s + 1 < r.2)) = S := by
    rw [List.filter_eq_self]; intro r hr; have := above r hr; simp; omega
  have e3 : S.map (fun r => r.2 - max r.1 (s + 1)) = S.map fun r => r.2 - r.1 := by
    apply List.map_congr_left; intro r hr; have := above r hr; omega
  simp only [isLost, List.filter_append, e1, e2, List.nil_append, e3, enough, octets]
  exact decide_eq_decide.mpr Iff.rfl

/-- What the ranges with octets above `s` add to IsLost. -/
def overlap (s : ℕ) (rs : List Range) : ℕ := (rs.map fun r => r.2 - max r.1 (s + 1)).sum

/-- **IsLost from the top:** the ranges `S` end above `s`, and only some of `L` do. -/
theorem lost_from_top (smss : ℕ) {L S : List Range} {s : ℕ} (above : ∀ r ∈ S, s + 1 < r.2) :
    isLost smss (L ++ S) s = decide (enough smss ((L.filter fun r => decide (s + 1 < r.2)).length + S.length)
      (overlap s (L.filter fun r => decide (s + 1 < r.2)) + overlap s S)) := by
  have e2 : S.filter (fun r => decide (s + 1 < r.2)) = S := by
    rw [List.filter_eq_self]; intro q hq; simpa using above q hq
  simp only [isLost, List.filter_append, e2, enough, overlap, List.length_append, List.map_append, List.sum_append]
  exact decide_eq_decide.mpr Iff.rfl

/-! ## Pipe -/

/-- The first part of `pipe`: octets of the holes that are not lost. -/
def quiet (smss presumed : ℕ) (all : List Range) (hs : List Range) : ℕ :=
  (hs.map fun h => if isLost smss all h.1 then 0 else h.2 - max h.1 presumed).sum

theorem quiet_append (smss presumed : ℕ) (all hs hs' : List Range) :
    quiet smss presumed all (hs ++ hs') = quiet smss presumed all hs + quiet smss presumed all hs' := by
  simp [quiet, List.sum_append]

theorem bare_holes {limit nxt una : ℕ} {rs : List Range} (asc : Ascending nxt una rs) :
    ((holes nxt una rs).map fun h => min h.2 limit - h.1).sum = bare limit rs una nxt := by
  rw [bare, ← sum_holes _ asc]
  congr 1
  apply List.map_congr_left
  intro h _
  have : (Finset.Ico h.1 h.2).filter (· < limit) = Finset.Ico h.1 (min h.2 limit) := by ext; simp
  rw [Finset.sum_ite, this]; simp

/-- **Pipe is what is not lost and what was sent again.** -/
theorem pipe_split {smss una nxt highRxt presumed : ℕ} {rs : List Range} (asc : Ascending nxt una rs) :
    pipe smss rs una nxt highRxt presumed = quiet smss presumed rs (holes nxt una rs) + bare highRxt rs una nxt := by
  rw [← bare_holes asc, pipe, quiet, ← List.sum_map_add]

/-- All holes below the ranges `S` are lost if these are enough. -/
theorem quiet_lost {smss presumed una u : ℕ} {L S : List Range} (asc : Ascending u una L) (above : ∀ r ∈ S, u ≤ r.1 ∧ r.1 < r.2)
    (en : enough smss S.length (octets S)) : quiet smss presumed (L ++ S) (holes u una L) = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
  have b := holes_bounds asc h hh
  rw [ite_eq_left]
  have key : S.filter (fun r => decide (h.1 + 1 < r.2)) = S := by
    rw [List.filter_eq_self]; intro r hr; have := above r hr; simp; omega
  have e3 : S.map (fun r => r.2 - max r.1 (h.1 + 1)) = S.map fun r => r.2 - r.1 := by
    apply List.map_congr_left; intro r hr; have := above r hr; omega
  simp only [isLost, List.filter_append, key, List.length_append, List.map_append, List.sum_append, e3, decide_eq_true_eq]
  exact enough_mono (by omega) (by simp only [octets]; omega) en

/-- The highest hole of `L`, if the ranges `S` above it are not enough. -/
theorem quiet_top {smss presumed u : ℕ} {all : List Range} {a : ℕ} (l : isLost smss all a = false ∨ u ≤ a) :
    quiet smss presumed all (if a < u then [(a, u)] else []) = u - max a presumed := by
  split_ifs with lt
  · rcases l with l | l
    · simp [quiet, l]
    · omega
  · simp [quiet]; omega

/-! ## Next holes -/

/-- `unsacked`, on a list. -/
def holeFrom (nxt una : ℕ) (rs : List Range) (start : ℕ) : Option Range :=
  ((holes nxt una rs).find? fun h => decide (start < h.2)).map fun h => (max h.1 start, h.2)

theorem holeFrom_skip {nxt : ℕ} {D : List Range} : ∀ {rs : List Range} {una start : ℕ}, Ascending nxt una (rs ++ D) →
    (∀ r ∈ rs, r.2 ≤ start) → holeFrom nxt una (rs ++ D) start = holeFrom nxt ((rs.getLast?.map Prod.snd).getD una) D start
  | [], una, start, _, _ => rfl
  | r :: rs, una, start, asc, low => by
    have l := low r List.mem_cons_self
    have ih := holeFrom_skip (rs := rs) (start := start) asc.2.2 fun q hq => low q (List.mem_cons_of_mem _ hq)
    have e : ((r :: rs).getLast?.map Prod.snd).getD una = (rs.getLast?.map Prod.snd).getD r.2 := by
      rw [List.getLast?_cons]; cases rs.getLast? <;> rfl
    rw [e, ← ih]
    simp only [holeFrom, List.cons_append]
    rw [holes]
    split_ifs with lt
    · have pos := asc.2.1
      rw [List.find?_cons, show decide (start < r.1) = false by simp; omega]
    · rfl

/-- The hole that begins at or after `start`, if the ranges `D` end above it. -/
theorem holeFrom_here {nxt una start : ℕ} {D : List Range} (asc : Ascending nxt una D) (sep : Separate D) (le : una ≤ start) (lt : start < nxt)
    (stays : ∀ r ∈ D, start < r.2) :
    holeFrom nxt una D start = (match D with
      | [] => some (start, nxt)
      | r :: rs => if start < r.1 then some (start, r.1)
        else match rs with
          | [] => if r.2 < nxt then some (r.2, nxt) else none
          | q :: _ => some (r.2, q.1)) := by
  cases D with
  | nil =>
    simp only [holeFrom, holes]
    rw [ite_eq_left (by omega)]
    simp [lt, Nat.max_eq_right le]
  | cons r rs =>
    have s := stays r List.mem_cons_self
    simp only [holeFrom]
    rw [holes]
    by_cases c : start < r.1
    · rw [ite_eq_left (by omega), ite_eq_left c]
      simp [c, Nat.max_eq_right le]
    · rw [ite_eq_right c]
      have skip : (List.find? (fun h : Range => decide (start < h.2)) (if una < r.1 then (una, r.1) :: holes nxt r.2 rs else holes nxt r.2 rs)) =
          List.find? (fun h : Range => decide (start < h.2)) (holes nxt r.2 rs) := by
        split_ifs
        · rw [List.find?_cons, show decide (start < r.1) = false by simp; omega]
        · rfl
      rw [skip]
      cases rs with
      | nil =>
        simp only [holes]
        split_ifs with n
        · simp [n.trans' s, Nat.max_eq_left s.le]
        · simp
      | cons q rs =>
        have g := (List.pairwise_cons.mp sep.1).1 q List.mem_cons_self
        rw [holes, ite_eq_left g]
        simp [g.trans' s, Nat.max_eq_left s.le]

theorem holeFrom_none {nxt una start : ℕ} {rs : List Range} (asc : Ascending nxt una rs) (le : nxt ≤ start) :
    holeFrom nxt una rs start = none := by
  rw [holeFrom, List.find?_eq_none.mpr, Option.map_none]
  intro h hh
  have := holes_bounds asc h hh
  simp; omega

/-- **The highest hole.** -/
theorem last_hole {nxt una : ℕ} {rs : List Range} {r : Range} (asc : Ascending nxt una (rs ++ [r])) (sep : Separate (rs ++ [r])) :
    (holes nxt una (rs ++ [r])).getLast? =
      if r.2 < nxt then some (r.2, nxt)
      else if (rs.getLast?.map Prod.snd).getD una < r.1 then some ((rs.getLast?.map Prod.snd).getD una, r.1) else none := by
  rw [holes_append]
  split_ifs with top low
  · simp
  · rw [List.append_nil]
    rcases List.eq_nil_or_concat rs with rfl | ⟨ps, q, rfl⟩
    · simp at low; simp [holes, low]
    · simp at low
      rw [List.concat_eq_append, holes_append]; simp [low]
  · rw [List.append_nil]
    rcases List.eq_nil_or_concat rs with rfl | ⟨ps, q, rfl⟩
    · simp at low; simp [holes, low]
    · have := (Separate.append sep).2.2 q (by simp) r (by simp)
      simp at low; omega

end SackSpec
