import Proof.Bbr.State

/-!
# The volumes of the model

Each function of Rust that computes a volume returns the number of the specification.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ}

theorem initial_cwnd_words (smss : U64) (most : smss.val ≤ 16777216) :
    bbr.initial_cwnd smss ⦃ r => r.val = min (10 * smss.val) (max (2 * smss.val) 14600) ⦄ := by
  unfold bbr.initial_cwnd
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [lift, bind_ok, WP.spec_ok, min_word, max_word, hi, hj]
  rfl

theorem initial_cwnd_spec (st : Stands b f l s) (w : Small n p a b f) :
    bbr.initial_cwnd f.smss ⦃ r => r.val = s.initialCwnd ⦄ := by
  have := initial_cwnd_words f.smss w.most
  rwa [← st.smss] at this

theorem mul_div_spec (left right divisor : U64) (fits : left.val * right.val / divisor.val < 18446744073709551616) :
    bbr.mul_div left right divisor ⦃ r => r.val = left.val * right.val / divisor.val ⦄ := by
  obtain ⟨r, run, value⟩ := mul_div_eq left right divisor fits
  rw [run, WP.spec_ok]; exact value

theorem mul_div_up_spec (left right divisor : U64)
    (fits : BbrSpec.divUp (left.val * right.val) divisor.val < 18446744073709551616) :
    bbr.mul_div_up left right divisor ⦃ r => r.val = BbrSpec.divUp (left.val * right.val) divisor.val ⦄ := by
  obtain ⟨r, run, value⟩ := mul_div_up_eq left right divisor fits
  rw [run, WP.spec_ok]; exact value

theorem bdp_of_spec (st : Stands b f l s) (h : Room n p a s) (bw : U64) (hbw : bw.val ≤ 1099511627776) :
    bbr.Bbr.bdp_of b bw ⦃ r => r.val = s.bdpOf bw.val ∧ r.val ≤ 4951760157141521100 ⦄ := by
  have most := bdpOf_le h (bw := bw.val) (by unfold topRate; exact hbw)
  have minRtt : s.model.minRtt = b.min_rtt.val := by rw [st.model]; rfl
  have second : BbrSpec.second = bbr.SECOND.val := by rw [second_val]; rfl
  unfold bbr.Bbr.bdp_of
  unfold BbrSpec.Sender.bdpOf at most ⊢
  rw [minRtt, second] at most ⊢
  by_cases unknown : b.min_rtt = bbr.INFINITE
  · simp only [unknown, infinite_val, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, by decide⟩
  · rw [ite_eq_right unknown]
    rw [ite_eq_right (fun e => unknown ((is_infinite _).mpr e))] at most ⊢
    refine WP.spec_mono (mul_div_up_spec bw b.min_rtt bbr.SECOND (by omega)) fun r value => ?_
    exact ⟨value, by omega⟩

theorem bdp_multiple_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (bw gain : U64)
    (hbw : bw.val ≤ 1099511627776) (hg : gain.val ≤ 225) :
    bbr.Bbr.bdp_multiple b f.smss bw gain ⦃ r => r.val = s.bdpMultiple bw.val gain.val ∧ r.val ≤ 11141460353568422475 ⦄ := by
  have most := bdpMultiple_le h hn (bw := bw.val) (gain := gain.val) (by unfold topRate; exact hbw) hg
  have minRtt : s.model.minRtt = b.min_rtt.val := by rw [st.model]; rfl
  unfold bbr.Bbr.bdp_multiple
  unfold BbrSpec.Sender.bdpMultiple at most ⊢
  rw [minRtt] at most ⊢
  by_cases unknown : b.min_rtt = bbr.INFINITE
  · have unknown' : b.min_rtt.val = BbrSpec.inf := (is_infinite _).mp unknown
    rw [ite_eq_left unknown]
    rw [ite_eq_left unknown'] at most ⊢
    refine WP.spec_mono (initial_cwnd_spec st (small st h hn)) fun r value => ⟨value, by omega⟩
  · rw [ite_eq_right unknown]
    rw [ite_eq_right (fun e => unknown ((is_infinite _).mpr e))] at most ⊢
    step with (bdp_of_spec st h bw hbw) as ⟨r, value, _⟩
    have same : r.val * gain.val / (100#u64 : U64).val = gain.val * s.bdpOf bw.val / 100 := by
      rw [value, Nat.mul_comm]; rfl
    refine WP.spec_mono (mul_div_spec r gain 100#u64 (by rw [same]; omega)) fun q value => ?_
    rw [same] at value
    exact ⟨value, by omega⟩

theorem quantization_budget_spec (st : Stands b f l s) (w : Small n p a b f) (cap : U64) :
    bbr.Bbr.quantization_budget b f.smss cap ⦃ r => r.val = min BbrSpec.inf (s.quantizationBudget cap.val) ⦄ := by
  have quantum := w.quantum
  have most := w.most
  have word := u64_lt cap
  have e1 : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  have e2 : s.conn.sendQuantum = b.send_quantum.val := by rw [st.conn]; rfl
  unfold bbr.Bbr.quantization_budget BbrSpec.Sender.quantizationBudget BbrSpec.Sender.minPipeCwnd
  rw [st.smss, e1, e2]
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have value : (core.cmp.impls.OrdU64.max (core.cmp.impls.OrdU64.max cap i) j).val =
      max (max cap.val (3 * b.send_quantum.val)) (4 * f.smss.val) := by
    rw [max_word, max_word, hi, hj]
  generalize core.cmp.impls.OrdU64.max (core.cmp.impls.OrdU64.max cap i) j = budget at value ⊢
  cases b.phase <;> simp only [bind_ok, phaseOf, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, WP.spec_ok, value, Nat.add_zero]
  case Up =>
    step as ⟨k, hk⟩
    rw [sat_add, value, hk]
  all_goals (unfold BbrSpec.inf; omega)

theorem inflight_for_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (bw : U64)
    (hbw : bw.val ≤ 1099511627776) : bbr.Bbr.inflight_for b f.smss bw ⦃ r => r.val = s.inflightFor bw.val 100 ⦄ := by
  have w := small st h hn
  have quantum := w.quantum
  have most := w.most
  unfold bbr.Bbr.inflight_for BbrSpec.Sender.inflightFor
  step with (bdp_multiple_spec st h hn bw 100#u64 hbw (by decide)) as ⟨i, value, le⟩
  refine WP.spec_mono (quantization_budget_spec st w i) fun r value' => ?_
  rw [value', value]
  refine Nat.min_eq_right ?_
  unfold BbrSpec.Sender.quantizationBudget BbrSpec.Sender.minPipeCwnd
  have e1 : s.smss = f.smss.val := st.smss
  have e2 : s.conn.sendQuantum = b.send_quantum.val := by rw [st.conn]; rfl
  rw [← value, e1, e2]
  unfold BbrSpec.inf
  split <;> omega

theorem target_inflight_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) :
    bbr.Bbr.target_inflight b f ⦃ r => r.val = s.targetInflight ∧ r.val ≤ n ⦄ := by
  have w := small st h hn
  have cwnd := w.cwnd
  have bw : s.model.bw = b.bw.val := by rw [st.model]; rfl
  unfold bbr.Bbr.target_inflight BbrSpec.Sender.targetInflight BbrSpec.Sender.bdp
  rw [st.cwnd, bw]
  step with (bdp_of_spec st h b.bw w.bw) as ⟨i, value, _⟩
  rw [min_word, value]
  exact ⟨rfl, by omega⟩

theorem inflight_with_headroom_spec (st : Stands b f l s) (most : f.smss.val ≤ 16777216) :
    bbr.Bbr.inflight_with_headroom b f.smss ⦃ r => r.val = s.inflightWithHeadroom ⦄ := by
  have longterm : s.model.inflightLongterm = b.inflight_longterm.val := by rw [st.model]; rfl
  have word := u64_lt b.inflight_longterm
  unfold bbr.Bbr.inflight_with_headroom BbrSpec.Sender.inflightWithHeadroom BbrSpec.Sender.minPipeCwnd
  dsimp only
  rw [longterm, st.smss]
  by_cases unknown : b.inflight_longterm = bbr.INFINITE
  · simp only [unknown, infinite_val, ↓reduceIte, WP.spec_ok]
  · rw [ite_eq_right unknown, ite_eq_right (fun e => unknown ((is_infinite _).mpr e))]
    have fits : b.inflight_longterm.val * (15#u64 : U64).val / (100#u64 : U64).val = 15 * b.inflight_longterm.val / 100 := by
      rw [Nat.mul_comm]; rfl
    step with (mul_div_spec b.inflight_longterm 15#u64 100#u64 (by rw [fits]; omega)) as ⟨i, value⟩
    simp only [lift, bind_ok]
    step as ⟨j, hj⟩
    rw [max_word, sat_sub, max_word, value, hj]
    omega

theorem is_cwnd_limited_eq (st : Stands b f l s) : bbr.Bbr.is_cwnd_limited b = ok s.isCwndLimited := by
  unfold bbr.Bbr.is_cwnd_limited BbrSpec.Sender.isCwndLimited
  rw [st.conn]
  rfl

theorem pacing_gain_spec (phase : bbr.Phase) :
    bbr.Phase.pacing_gain phase ⦃ r => r.val = (phaseOf phase).pacingGain ∧ r.val ≤ 277 ⦄ := by
  unfold bbr.Phase.pacing_gain
  cases phase <;> dsimp only <;> rw [WP.spec_ok] <;> exact ⟨rfl, by decide⟩

theorem cwnd_gain_spec (phase : bbr.Phase) :
    bbr.Phase.cwnd_gain phase ⦃ r => r.val = (phaseOf phase).cwndGain ∧ r.val ≤ 225 ⦄ := by
  unfold bbr.Phase.cwnd_gain
  cases phase <;> dsimp only <;> rw [WP.spec_ok] <;> exact ⟨rfl, by decide⟩

theorem in_probe_bw_eq (phase : bbr.Phase) : bbr.Phase.in_probe_bw phase = ok (phaseOf phase).inProbeBw := by
  cases phase <;> rfl

theorem probing_eq (phase : bbr.Phase) : bbr.Phase.probing phase = ok (phaseOf phase).probing := by
  cases phase <;> rfl

theorem is_inflight_too_high_eq (lost tx : U64) :
    bbr.is_inflight_too_high lost tx = ok (BbrSpec.Sender.isInflightTooHigh lost.val tx.val) := by
  obtain ⟨q, run, value⟩ := div64 tx (y := 50#u64) (by decide)
  have value : q.val = tx.val / 50 := value
  unfold bbr.is_inflight_too_high
  rw [run, bind_ok, isInflightTooHigh_iff, ← value]
  rfl

theorem inflight_at_loss_spec (tx lost size : U64) (small : tx.val ≤ 1152921504606846976) :
    bbr.inflight_at_loss tx lost size ⦃ r => r.val = BbrSpec.Sender.inflightAtLoss tx.val lost.val size.val ∧
      r.val ≤ 1176450514904945894 ⦄ := by
  unfold bbr.inflight_at_loss BbrSpec.Sender.inflightAtLoss
  simp only [lift, bind_ok]
  have before : (core.num.U64.saturating_sub (core.num.U64.saturating_sub tx size) (core.num.U64.saturating_sub lost size)).val *
      (100#u64 : U64).val / (98#u64 : U64).val = 100 * (tx.val - size.val - (lost.val - size.val)) / 98 := by
    rw [sat_sub, sat_sub, sat_sub, Nat.mul_comm]; rfl
  refine WP.spec_mono (mul_div_spec _ _ _ (by rw [before]; omega)) fun r value => ?_
  rw [value, before]
  exact ⟨rfl, by omega⟩

end BbrProof
