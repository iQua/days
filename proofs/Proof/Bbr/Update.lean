import Proof.Bbr.Aggregate
import Proof.Bbr.Cycle
import Proof.Bbr.Control

/-!
# `UpdateOnACK`

The steps of one ACK together. The budget grows with each step that can count one more, and with the volume that the ACK
delivers.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {r : bbr.Sample} {rs : Sample}

theorem update_model_and_state_spec (st : Stands b f l s) (good : l.Good) (h : Room n p p s) (hn : n + 4 ≤ topBudget)
    (sm : Samples r rs) (room : SampleRoom n p rs) (found : U64) (hfound : found.val ≤ 144115188075855872) (now : U64)
    (hnow : now.val ≤ lastTime) :
    bbr.Bbr.update_model_and_state b f r found now ⦃ q => ∃ l' : Kept, l'.Good ∧ l'.rest = l.rest ∧
      Stands q.1 q.2 l' (s.updateModelAndState rs found.val now.val) ∧
      Room (n + 4) 0 0 (s.updateModelAndState rs found.val now.val) ⦄ := by
  unfold bbr.Bbr.update_model_and_state BbrSpec.Sender.updateModelAndState
  dsimp only
  step with (update_latest_delivery_signals_spec st sm) as ⟨b1, st1⟩
  have h1 := room_updateLatest h room
  generalize s.updateLatestDeliverySignals rs = s1 at st1 h1 ⊢
  step with (update_congestion_signals_spec st1 (small st1 h1 (by omega)) sm) as ⟨b2, st2⟩
  have h2 := room_updateCongestion h1 room
  generalize s1.updateCongestionSignals rs = s2 at st2 h2 ⊢
  have w2 := small st2 h2 (by omega)
  have filter : FilterRoom (n + 1) s2.model.extraAckedFilter := by
    have e1 : s2.model.extraAckedFilter = l.list := by rw [st2.model]; rfl
    have e2 : s2.model.extraAcked = b2.extra_acked.val := by rw [st2.model]; rfl
    have most := h2.extraAcked
    rw [e2, st2.extra] at most
    rw [e1]
    exact (top_le _ _).mp (Nat.le_trans (Nat.le_of_eq good.extra.symm) most)
  step with (update_ack_aggregation_spec st2 good w2 sm room.newly now hnow) as ⟨b3, l3, good3, rest3, st3⟩
  have h3 := (room_updateAckAggregation h2 filter room.newly (now := now.val)).1
  generalize s2.updateAckAggregation rs now.val = s3 at st3 h3 ⊢
  have room1 := room.mono (Nat.le_succ n)
  step with (check_full_bw_reached_spec st3 (small st3 h3 (by omega)) sm) as ⟨b4, st4⟩
  have h4 := room_checkFullBwReached h3 room1
  generalize s3.checkFullBwReached rs = s4 at st4 h4 ⊢
  step with (check_startup_done_spec st4 h4 (by omega) sm) as ⟨b5, st5⟩
  have h5 := room_checkStartupDone (rs := rs) h4 (by omega)
  generalize s4.checkStartupDone rs = s5 at st5 h5 ⊢
  step with (check_drain_done_spec st5 h5 (by omega) now) as ⟨b6, st6⟩
  have h6 := room_checkDrainDone h5 hnow
  generalize s5.checkDrainDone now.val = s6 at st6 h6 ⊢
  have room2 := room1.mono (Nat.le_succ (n + 1))
  step with (update_probe_bw_cycle_phase_spec st6 h6 (by omega) sm room2 found hfound now) as ⟨b7, st7⟩
  have h7 := room_updateProbeBwCyclePhase h6 (by omega) room2 found.val hnow
  generalize s6.updateProbeBwCyclePhase rs found.val now.val = s7 at st7 h7 ⊢
  step with (update_min_rtt_spec st7 h7 (by omega) sm now) as ⟨b8, st8⟩
  have h8 := room_updateMinRtt h7 room hnow
  generalize s7.updateMinRtt rs now.val = s8 at st8 h8 ⊢
  refine WP.spec_bind (check_probe_rtt_spec st8 h8 (by omega) sm now hnow) ?_
  rintro ⟨b9, f9⟩ st9
  have h9 := room_checkProbeRtt (rs := rs) h8 hnow
  rw [uncurry_apply_pair]
  dsimp only at st9
  generalize s8.checkProbeRtt rs now.val = s9 at st9 h9 ⊢
  step with (advance_latest_delivery_signals_spec st9 sm) as ⟨b10, st10⟩
  have h10 := room_advanceLatest h9 (room.mono (Nat.le_add_right n 4))
  generalize s9.advanceLatestDeliverySignals rs = s10 at st10 h10 ⊢
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨l3, good3, rest3, ?_, room_boundBw h10⟩
  unfold BbrSpec.Sender.boundBwForModel
  open_state s10 st10
  close_state [min_word]

/-- What the steps after the model do. -/
theorem updateOnAck_eq (s : Sender) (rs : Sample) (found now : ℕ) : s.updateOnAck rs found now =
    let g := s.generateRateSample rs
    let s2 := g.1.updateModelAndState g.2 found now
    let s3 := match g.2.rtt with
      | some r => if g.1.model.minRtt = BbrSpec.inf then s2.initPacingRate r else s2
      | none => s2
    ((s3.setPacingRateWithGain s3.model.phase.pacingGain).setSendQuantum).updateCwnd g.2 := rfl

/-- **`update_on_ack` is `UpdateOnACK`.** -/
theorem update_on_ack_spec (st : Stands b f l s) (good : l.Good) (h : Room n p p s) (hn : n + 4 + p ≤ topBudget)
    (sm : Samples r rs) (room : SampleRoom n p (s.generateRateSample rs).2) (found : U64)
    (hfound : found.val ≤ 144115188075855872) (now : U64) (hnow : now.val ≤ lastTime) :
    bbr.Bbr.update_on_ack b f r found now ⦃ q => ∃ l' : Kept, l'.Good ∧ l'.rest = l.rest ∧
      Stands q.1 q.2.1 l' (s.updateOnAck rs found.val now.val) ∧ Samples q.2.2 (s.generateRateSample rs).2 ∧
      Room (n + 4 + p) 0 0 (s.updateOnAck rs found.val now.val) ⦄ := by
  rw [updateOnAck_eq]
  dsimp only
  unfold bbr.Bbr.update_on_ack
  refine WP.spec_bind (generate_rate_sample_spec st sm room.rate) ?_
  rintro ⟨b1, r1⟩ ⟨st1, sm1⟩
  have h1 := room_generateRateSample (rs := rs) h
  rw [uncurry_apply_pair]
  dsimp only at st1 sm1
  generalize (s.generateRateSample rs).1 = s1 at st1 h1 ⊢
  generalize (s.generateRateSample rs).2 = rs1 at sm1 room ⊢
  refine WP.spec_bind (update_model_and_state_spec st1 good h1 (by omega) sm1 room found hfound now hnow) ?_
  rintro ⟨b2, f2⟩ ⟨l', good', rest', st2, h2⟩
  rw [uncurry_apply_pair]
  dsimp only at st2
  generalize s1.updateModelAndState rs1 found.val now.val = s2 at st2 h2 ⊢
  have most2 := (small st2 h2 (by omega)).most
  have rtt : r1.has_data = true → r1.rtt.val ≤ 4503599627370496 := by
    intro has
    have := room.rtt r1.rtt.val (by rw [sm1.rtt, has]; rfl)
    unfold lastTime at this
    exact this
  have e1 : s1.model.minRtt = b1.min_rtt.val := by rw [st1.model]; rfl
  generalize hs3 : (match rs1.rtt with
      | some r => if s1.model.minRtt = BbrSpec.inf then s2.initPacingRate r else s2
      | none => s2) = s3
  have h3 : Room (n + 4) 0 0 s3 := by
    rw [← hs3]
    split
    · split
      · exact room_initPacingRate h2 _
      · exact h2
    · exact h2
  refine WP.spec_bind (Pₘ := fun q => Stands q.1 q.2.1 l' s3 ∧ q.2.1 = f2 ∧ q.2.2 = r1) ?_ ?_
  · rw [← hs3, sm1.rtt, e1]
    by_cases first : b1.min_rtt = bbr.INFINITE
    · have first' := (is_infinite _).mp first
      rw [ite_eq_left first]
      by_cases has : r1.has_data = true
      · rw [ite_eq_left has, ite_eq_left has]
        dsimp only
        rw [ite_eq_left first']
        step with (init_pacing_rate_words st2 f2.smss r1.rtt rfl most2 (rtt has)) as ⟨b3, st3⟩
        exact st3
      · rw [ite_eq_right has, ite_eq_right has]
        simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
        exact ⟨st2, trivial, trivial⟩
    · have first' : ¬ b1.min_rtt.val = BbrSpec.inf := fun e => first ((is_infinite _).mpr e)
      rw [ite_eq_right first, WP.spec_ok]
      refine ⟨?_, rfl, rfl⟩
      split
      · rw [ite_eq_right first']; exact st2
      · exact st2
  rintro ⟨b3, f3, r3⟩ ⟨st3, e2, e3⟩
  dsimp only at st3 e2 e3
  subst e2 e3
  rw [uncurry_apply_pair, uncurry_apply_pair]
  have w3 := small st3 h3 (by omega)
  have e4 : s3.model.phase = phaseOf b3.phase := by rw [st3.model]; rfl
  step with (pacing_gain_spec b3.phase) as ⟨gain, hgain, hgain'⟩
  rw [e4, ← hgain]
  step with (set_pacing_rate_with_gain_spec st3 w3 gain hgain') as ⟨b4, st4⟩
  have h4 := room_setPacingRate h3 gain.val
  generalize s3.setPacingRateWithGain gain.val = s4 at st4 h4 ⊢
  step with (set_send_quantum_spec st4 f3.smss rfl most2) as ⟨b5, st5⟩
  have h5 := room_setSendQuantum h4
  generalize s4.setSendQuantum = s5 at st5 h5 ⊢
  have newly : r3.newly_acked.val = p := by rw [← sm1.newlyAcked]; exact room.newly
  step with (set_cwnd_spec st5 h5 sm1 (by rw [newly]; exact hn)) as ⟨f4, st6⟩
  exact ⟨l', good', rest', st6, sm1, room_updateCwnd h5 room.newly⟩

end BbrProof
