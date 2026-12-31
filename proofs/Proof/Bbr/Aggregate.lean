import Mathlib.Tactic.IntervalCases
import Proof.Bbr.Signals
import Proof.Bbr.Filter

/-!
# The aggregation of ACKs

`filter_extra_acked` puts a volume into the ring of the last ten rounds, and the specification puts it into a list.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime Protocols
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {r : bbr.Sample} {rs : Sample}

/-- The volumes of the ring. -/
def ringOf (ring : Array U64 10#usize) (i : ℕ) : ℕ := (ring.val[i]?.map (·.val)).getD 0

theorem ringOf_get (ring : Array U64 10#usize) {i : ℕ} (h : i < ring.val.length) : ringOf ring i = (ring.val[i]).val := by
  unfold ringOf; rw [List.getElem?_eq_getElem h]; rfl

theorem ringOf_set (ring : Array U64 10#usize) (i : Usize) (h : i.val < 10) (value : U64) :
    ringOf (ring.set i value) = Function.update (ringOf ring) i.val value.val := by
  have length : ring.val.length = 10 := ring.property
  funext j
  unfold ringOf
  rw [Array.set_val_eq]
  by_cases e : j = i.val
  · subst e; simp [length, h]
  · rw [Function.update_of_ne e, List.getElem?_set_ne (Ne.symm e)]

theorem ringOf_zero : ringOf (Array.repeat 10#usize 0#u64) = fun _ => 0 := by
  funext j
  unfold ringOf
  by_cases h : j < 10
  · interval_cases j <;> rfl
  · simp [Array.repeat, List.getElem?_replicate, h]

/-- What `Kept` relates. -/
structure Kept.Good (l : Kept) : Prop where
  fits : Fits l.list (ringOf l.ring) l.round l.full
  extra : l.extra.val = top l.list

theorem largest_loop_spec (ring : Array U64 10#usize) (most : U64) (i : Usize) (hi : i.val ≤ 10) :
    bbr.largest_loop ring most i ⦃ r => ∀ x, r.val ≤ x ↔ most.val ≤ x ∧ ∀ j, i.val ≤ j → j < 10 → ringOf ring j ≤ x ⦄ := by
  have length : ring.val.length = 10 := ring.property
  rw [bbr.largest_loop.eq_def]
  simp only [lift, bind_ok]
  have size : (Slice.len (Array.to_slice ring)).val = 10 := by simp [Slice.len, Array.to_slice, length]
  by_cases more : i.val < 10
  · have more' : i < Slice.len (Array.to_slice ring) := by rw [UScalar.lt_equiv, size]; exact more
    rw [ite_eq_left more']
    obtain ⟨v, e1, v1⟩ := success (Array.index_usize_spec ring i (by simpa [length] using more))
    obtain ⟨k, e2, v2⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have v2 : k.val = i.val + 1 := by simpa using v2
    simp only [e1, e2, bind_ok]
    refine WP.spec_mono (largest_loop_spec ring _ k (by omega)) fun q h x => ?_
    have here : ringOf ring i.val = v.val := by
      rw [ringOf_get ring (by omega), v1]
    rw [h, max_word, max_le_iff, v2]
    constructor
    · rintro ⟨⟨le, most⟩, rest⟩
      refine ⟨most, fun j h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with e | lt
      · rw [← e, here]; exact le
      · exact rest j lt h2
    · rintro ⟨most, rest⟩
      exact ⟨⟨here ▸ rest i.val (Nat.le_refl _) more, most⟩, fun j h1 h2 => rest j (by omega) h2⟩
  · have more' : ¬ i < Slice.len (Array.to_slice ring) := by rw [UScalar.lt_equiv, size]; exact more
    rw [ite_eq_right more', WP.spec_ok]
    intro x
    exact ⟨fun h => ⟨h, fun j h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩
termination_by 10 - i.val
decreasing_by omega

theorem windowMax_within (h : Fits l.list (ringOf l.ring) l.round l.full) (value len : ℕ)
    (all : len = 10 ∨ (len = 1 ∧ l.full = false)) :
    BbrSpec.Sender.windowMax l.list l.round value len = enter l.list l.round value := by
  unfold BbrSpec.Sender.windowMax enter
  have same : (l.list.filter fun e => decide (l.round < e.1 + len)) = l.list := by
    rw [List.filter_eq_self]
    intro e mem
    rw [decide_eq_true_iff]
    rcases all with rfl | ⟨rfl, early⟩
    · exact (h.window e mem).2
    · rw [h.present early e mem]; omega
  rw [same]
  rfl

theorem windowMax_next (h : Fits l.list (ringOf l.ring) l.round l.full) (value len : ℕ) :
    BbrSpec.Sender.windowMax l.list (l.round + 1) value len =
      (l.round + 1, value) :: l.list.filter fun e => decide (l.round + 1 < e.1 + len) := by
  unfold BbrSpec.Sender.windowMax
  have before : ∀ e ∈ l.list.filter (fun e => decide (l.round + 1 < e.1 + len)), e.1 ≠ l.round + 1 := by
    intro e mem
    have := (h.window e (List.mem_of_mem_filter mem)).1
    omega
  generalize l.list.filter _ = rest at before ⊢
  cases rest with
  | nil => rfl
  | cons e rest =>
    obtain ⟨t, v⟩ := e
    dsimp only
    rw [ite_eq_right (before (t, v) (by simp))]

theorem filter_extra_acked_spec (good : l.Good) (ring : b.extra_acked_filter = l.ring) (extra : b.extra_acked = l.extra)
    (round : b.round_count.val = (l.advance b.round_start).round) (full : l.full = true → b.full_bw_reached = true)
    (value : U64) :
    bbr.Bbr.filter_extra_acked b value ⦃ q => ∃ l' : Kept,
      q = { b with extra_acked := l'.extra, extra_acked_filter := l'.ring } ∧ l'.Good ∧ l'.rest = l.rest ∧ l'.round = b.round_count.val ∧
      l'.full = b.full_bw_reached ∧ l'.list = BbrSpec.Sender.windowMax l.list b.round_count.val value.val
        (if b.full_bw_reached then BbrSpec.extraAckedFilterLen else 1) ⦄ := by
  have length : l.ring.val.length = 10 := l.ring.property
  have ten := filter_len_val
  unfold bbr.Bbr.filter_extra_acked
  obtain ⟨i, e1, v1⟩ := rem64 b.round_count (y := bbr.EXTRA_ACKED_FILTER_LEN) (by rw [ten]; decide)
  rw [ten] at v1
  have small : i.val < 10 := by omega
  have slot : (UScalar.cast .Usize i).val = b.round_count.val % 10 := by
    rw [← v1]; apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  simp only [e1, lift, bind_ok]
  generalize UScalar.cast .Usize i = k at slot ⊢
  have inside : k.val < 10 := by omega
  have ten' : BbrSpec.extraAckedFilterLen = 10 := rfl
  have fits := good.fits
  cases start : b.round_start
  · -- within a round
    have round : b.round_count.val = l.round := by rw [round, start]; rfl
    rw [round] at slot
    have len : (if b.full_bw_reached then BbrSpec.extraAckedFilterLen else 1) = 10 ∨
        ((if b.full_bw_reached then BbrSpec.extraAckedFilterLen else 1) = 1 ∧ l.full = false) := by
      cases reached : b.full_bw_reached
      · right
        refine ⟨by simp, ?_⟩
        cases h : l.full
        · rfl
        · rw [full h] at reached; cases reached
      · left; simp [ten']
    have list := windowMax_within fits value.val _ len
    have fits' : Fits l.list (ringOf l.ring) l.round b.full_bw_reached :=
      ⟨fits.window, fits.order, fits.held, fits.empty, fun early => fits.present (by
        cases h : l.full
        · rfl
        · rw [full h] at early; cases early)⟩
    obtain ⟨fits2, top2⟩ := fits'.within value.val list
    obtain ⟨old, e2, v2⟩ := success (Array.index_usize_spec l.ring k (by simpa [length] using inside))
    have here : ringOf l.ring (l.round % 10) = old.val := by
      rw [← slot, ringOf_get l.ring (by omega), v2]
    rw [round]
    generalize BbrSpec.Sender.windowMax _ _ _ _ = after at list fits2 top2 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, ring, e2, bind_ok]
    by_cases larger : value > old
    · have larger' : old.val < value.val := (gt_word _ _).mp larger
      obtain ⟨new, e3, v3⟩ := success (Array.update_spec l.ring k value (by simpa [length] using inside))
      simp only [larger, ↓reduceIte, e3, bind_ok, WP.spec_ok]
      refine ⟨⟨after, new, core.cmp.impls.OrdU64.max b.extra_acked value, l.rest, l.round, b.full_bw_reached⟩, rfl, ⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
      · dsimp only
        rw [v3, ringOf_set _ _ inside, slot]
        rw [here, Nat.max_eq_right (Nat.le_of_lt larger')] at fits2
        exact fits2
      · dsimp only
        rw [top2, max_word, extra, good.extra]
    · have larger' : value.val ≤ old.val := by
        rw [gt_word] at larger; omega
      simp only [larger, ↓reduceIte, WP.spec_ok]
      refine ⟨⟨after, l.ring, b.extra_acked, l.rest, l.round, b.full_bw_reached⟩, by rw [← ring, ← start], ⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
      · dsimp only
        rw [here, Nat.max_eq_left larger', ← here, Function.update_eq_self] at fits2
        exact fits2
      · dsimp only
        have le : value.val ≤ top l.list := by
          refine Nat.le_trans (here ▸ larger') ?_
          exact (fits.top_eq (top l.list)).mp (Nat.le_refl _) _ (Nat.mod_lt _ (by decide))
        rw [top2, extra, good.extra, Nat.max_eq_left le]
  · -- a new round
    have round : b.round_count.val = l.round + 1 := by rw [round, start]; rfl
    rw [round] at slot ⊢
    have list := windowMax_next fits value.val
    simp only [↓reduceIte, ring]
    cases reached : b.full_bw_reached
    · obtain ⟨new, e3, v3⟩ := success (Array.update_spec (Array.repeat 10#usize 0#u64) k value (by simp [Array.repeat, Array.length]; exact inside))
      simp only [Bool.false_eq_true, ↓reduceIte, e3, bind_ok, WP.spec_ok]
      have none : (l.list.filter fun e => decide (l.round + 1 < e.1 + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e mem
        have := (fits.window e mem).1
        rw [decide_eq_true_iff]; omega
      refine ⟨⟨[(l.round + 1, value.val)], new, value, l.rest, l.round + 1, false⟩, rfl, ⟨?_, ?_⟩, rfl, rfl, rfl, ?_⟩
      · dsimp only
        rw [v3, ringOf_set _ _ inside, slot, ringOf_zero]
        exact fits_single _ _ _
      · simp [top]
      · dsimp only
        rw [list, none]
    · obtain ⟨new, e3, v3⟩ := success (Array.update_spec l.ring k value (by simpa [length] using inside))
      simp only [↓reduceIte, e3, bind_ok, bbr.largest]
      obtain ⟨most, e4, v4⟩ := success (largest_loop_spec new 0#u64 0#usize (by decide))
      simp only [e4, bind_ok, WP.spec_ok]
      have fits2 := fits.next value.val
      have same : ringOf new = Function.update (ringOf l.ring) ((l.round + 1) % 10) value.val := by
        rw [v3, ringOf_set _ _ inside, slot]
      rw [← same] at fits2
      refine ⟨⟨_, new, most, l.rest, l.round + 1, true⟩, rfl, ⟨fits2, ?_⟩, rfl, rfl, rfl, by rw [list, ten']⟩
      dsimp only
      refine eq_of_forall_ge_iff fun x => ?_
      rw [v4, fits2.top_eq]
      simp

theorem update_ack_aggregation_spec (st : Stands b f (l.advance b.round_start) s) (good : l.Good) (w : Small n p a b f)
    (sm : Samples r rs) (newly : rs.newlyAcked = a) (now : U64) (hnow : now.val ≤ lastTime) :
    bbr.Bbr.update_ack_aggregation b f r now ⦃ q => ∃ l' : Kept, l'.Good ∧ l'.rest = l.rest ∧
      Stands q f l' (s.updateAckAggregation rs now.val) ⦄ := by
  have bw := w.bw
  have aggregated := w.aggregated
  have word := u64_lt b.delivered
  have time : now.val ≤ 4503599627370496 := by unfold lastTime at hnow; exact hnow
  have newly : r.newly_acked.val = a := by rw [← sm.newlyAcked]; exact newly
  have second : BbrSpec.second = bbr.SECOND.val := by rw [second_val]; rfl
  have most : b.bw.val * (now.val - b.extra_acked_start.val) ≤ 1099511627776 * 4503599627370496 :=
    Nat.mul_le_mul bw (Nat.le_trans (Nat.sub_le _ _) time)
  unfold bbr.Bbr.update_ack_aggregation
  simp only [lift, bind_ok]
  have elapsed := sat_sub now b.extra_acked_start
  generalize core.num.U64.saturating_sub now b.extra_acked_start = e at elapsed ⊢
  step with (mul_div_spec b.bw e bbr.SECOND (by rw [elapsed, second_val]; omega)) as ⟨expected, he⟩
  rw [elapsed] at he
  -- the three values after the comparison
  have three : (if b.extra_acked_delivered ≤ expected then ok (now, 0#u64, 0#u64)
      else ok (b.extra_acked_start, b.extra_acked_delivered, expected) : Result (U64 × U64 × U64)) =
      ok (if b.extra_acked_delivered ≤ expected then (now, 0#u64, 0#u64)
        else (b.extra_acked_start, b.extra_acked_delivered, expected)) := by split <;> rfl
  rw [three, bind_ok]
  have cwnd := st.cwnd
  have same : s.updateAckAggregation rs now.val =
      (let below := b.extra_acked_delivered ≤ expected
       let delivered := (if below then 0 else b.extra_acked_delivered.val) + r.newly_acked.val
       let extra := min (delivered - (if below then 0 else expected.val)) f.cwnd.val
       let filter := BbrSpec.Sender.windowMax l.list b.round_count.val extra
         (if b.full_bw_reached then BbrSpec.extraAckedFilterLen else 1)
       { s with model.extraAckedStart := if below then now.val else b.extra_acked_start.val
                model.extraAckedDelivered := delivered, model.extraAckedFilter := filter, model.extraAcked := top filter }) := by
    unfold BbrSpec.Sender.updateAckAggregation top
    rw [cwnd, st.model, sm.newlyAcked, second]
    simp only [modelOf, ← he, le_word]
    rfl
  rw [same]
  by_cases below : b.extra_acked_delivered ≤ expected
  all_goals
    simp only [below, ↓reduceIte, uncurry_apply_pair]
    step as ⟨i, hi⟩
    refine WP.spec_mono (filter_extra_acked_spec good (by exact st.ring) (by exact st.extra) (by exact st.round) (by exact st.full) _) ?_
    rintro q ⟨l', rfl, good', rest', round', full', list'⟩
    refine ⟨l', good', rest', ?_⟩
    dsimp only at round' full' list'
    rw [min_word, sat_sub, hi] at list'
    try rw [show (0#u64 : U64).val = 0 from rfl] at list'
    have extra' := good'.extra
    rw [list'] at extra'
    generalize BbrSpec.Sender.windowMax _ _ _ _ = after at list' extra' ⊢
    refine ⟨st.seed, st.key, st.tcp, st.conn, ?_, rfl, rfl, st.rest.trans rest'.symm, round'.symm, fun h => by rw [← full']; exact h⟩
    dsimp only
    rw [st.model]
    simp only [modelOf, Kept.advance, hi, extra', list']

end BbrProof
