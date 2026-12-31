import Proof.Bbr.Volumes
import Proof.Bbr.Hash

/-!
# The window, the rounds and the transitions

Each function of Rust that changes the record keeps `Stands`, with the function of the specification of the same name.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ}

theorem mark_connection_app_limited_spec (st : Stands b f l s) (w : Small n p a b f) :
    bbr.Bbr.mark_connection_app_limited b ⦃ r => Stands r f l s.markAppLimited ⦄ := by
  have delivered := w.delivered
  have inflight := w.inflight
  have budget := w.budget
  open_state s st
  unfold bbr.Bbr.mark_connection_app_limited BbrSpec.Sender.markAppLimited
  step as ⟨i, value⟩
  close_state [max_word, value]

theorem check_if_application_limited_spec (st : Stands b f l s) (w : Small n p a b f) (sent : Bool)
    (all : sent = decide (s.tcp.total ≤ s.tcp.nxt))
    (waiting : b.waiting.val = 0 ↔ (s.packets.any fun p => p.isLost && !p.isDelivered) = false) :
    bbr.Bbr.check_if_application_limited b f sent ⦃ r => Stands r f l s.checkAppLimited ⦄ := by
  have mark := mark_connection_app_limited_spec st w
  have e1 : s.conn.inflight = b.inflight.val := by rw [st.conn]; rfl
  have same : s.checkAppLimited = if sent = true ∧ b.inflight < f.cwnd ∧ b.waiting = 0#u64 then s.markAppLimited else s := by
    unfold BbrSpec.Sender.checkAppLimited
    rw [e1, st.cwnd, all]
    congr 1
    have : b.waiting = 0#u64 ↔ b.waiting.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
    rw [this, waiting, UScalar.lt_equiv]
    simp only [decide_eq_true_eq, Bool.not_eq_true']
  rw [same]
  unfold bbr.Bbr.check_if_application_limited
  by_cases h1 : sent = true <;> by_cases h2 : b.inflight < f.cwnd <;> by_cases h3 : b.waiting = 0#u64 <;>
    simp only [h1, h2, h3, ↓reduceIte, and_self, and_false, false_and, WP.spec_ok, Bool.false_eq_true] <;> assumption

theorem save_cwnd_spec (st : Stands b f l s) : bbr.Bbr.save_cwnd b f ⦃ r => Stands r f l s.saveCwnd ⦄ := by
  have same : s.saveCwnd = { s with model.priorCwnd :=
      if !f.recovering && (phaseOf b.phase) ≠ .probeRtt then f.cwnd.val else max b.prior_cwnd.val f.cwnd.val } := by
    unfold BbrSpec.Sender.saveCwnd
    rw [st.recovering, st.cwnd, st.model]
    rfl
  rw [same]
  open_state s st
  unfold bbr.Bbr.save_cwnd
  cases h : f.recovering
  · cases phase : b.phase <;>
      simp only [lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, phaseOf, Bool.not_false, Bool.true_and,
        ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, decide_true, decide_false] <;>
      close_state [max_word, phase]
  · simp only [lift, bind_ok, ↓reduceIte, WP.spec_ok, Bool.not_true, Bool.false_and, Bool.false_eq_true]
    close_state [max_word]

theorem set_cwnd_tells {t : SackSpec.Sender} (h : Tells f t) {r : TcpSpec.Reno} (reno : t.control = .reno r) (value : U64) :
    Tells { f with cwnd := value } { t with control := .reno { r with cwnd := value.val } } := by
  obtain ⟨-, smss, -, recovering⟩ := h
  refine ⟨⟨_, rfl⟩, ?_, rfl, ?_⟩
  · rw [← smss]
    simp only [SackSpec.Sender.smss, reno]
    rfl
  · rw [← recovering]
    simp only [SackSpec.Sender.mode, reno]
    rfl

/-- The sender takes over the window that BBR returns. -/
theorem set_cwnd_stands (st : Stands b f l s) {value : U64} {window : ℕ} (e : value.val = window) :
    Stands b { f with cwnd := value } l (s.setCwnd window) := by
  obtain ⟨r, reno⟩ := st.tcp.control
  have same : s.setCwnd window = { s with tcp.control := .reno { r with cwnd := window } } := by
    unfold BbrSpec.Sender.setCwnd BbrSpec.Sender.withReno
    rw [reno]
  rw [same, ← e]
  exact ⟨st.seed, st.key, set_cwnd_tells st.tcp reno value, st.conn, st.model, st.ring, st.extra, st.rest, st.round, st.full⟩

theorem restore_cwnd_spec (st : Stands b f l s) :
    bbr.Bbr.restore_cwnd b f ⦃ r => Stands b r l s.restoreCwnd ∧ r = { f with cwnd := r.cwnd } ⦄ := by
  unfold bbr.Bbr.restore_cwnd
  simp only [lift, bind_ok, WP.spec_ok, and_true]
  refine set_cwnd_stands st ?_
  rw [max_word, st.cwnd, st.model]
  rfl

theorem start_round_spec (st : Stands b f l s) : bbr.Bbr.start_round b ⦃ r => Stands r f l s.startRound ⦄ := by
  open_state s st
  unfold bbr.Bbr.start_round BbrSpec.Sender.startRound
  rw [WP.spec_ok]
  close_state []

theorem reset_full_bw_spec (st : Stands b f l s) (baseline : U64) :
    bbr.Bbr.reset_full_bw b baseline ⦃ r => Stands r f l (s.resetFullBw baseline.val) ⦄ := by
  open_state s st
  unfold bbr.Bbr.reset_full_bw BbrSpec.Sender.resetFullBw
  rw [WP.spec_ok]
  close_state []

theorem reset_short_term_model_spec (st : Stands b f l s) :
    bbr.Bbr.reset_short_term_model b ⦃ r => Stands r f l s.resetShortTermModel ⦄ := by
  open_state s st
  unfold bbr.Bbr.reset_short_term_model BbrSpec.Sender.resetShortTermModel
  rw [WP.spec_ok]
  close_state []

theorem tag_rounds_val : bbr.TAG_ROUNDS.val = BbrSpec.tagRounds := by rw [bbr.TAG_ROUNDS]; rfl
theorem tag_wait_val : bbr.TAG_WAIT.val = BbrSpec.tagWait := by rw [bbr.TAG_WAIT]; rfl

theorem pick_probe_wait_spec (st : Stands b f l s) (picks : b.picks.val ≤ 144115188075855872) :
    bbr.Bbr.pick_probe_wait b f ⦃ r => Stands r f l s.pickProbeWait ⦄ := by
  have second : BbrSpec.second = bbr.SECOND.val := by rw [second_val]; rfl
  have value := second_val
  open_state s st
  unfold bbr.Bbr.pick_probe_wait BbrSpec.Sender.pickProbeWait
  step with (hash2_spec f.seed bbr.TAG_ROUNDS f.key b.picks) as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step with (hash2_spec f.seed bbr.TAG_WAIT f.key b.picks) as ⟨m, hm⟩
  step as ⟨q, hq⟩
  step as ⟨t, ht⟩
  step as ⟨u, hu⟩
  rw [tag_rounds_val] at hi
  rw [tag_wait_val] at hm
  rw [second]
  close_state [hj, hi, ht, hk, hq, hm, hu]

theorem start_probe_bw_down_spec (st : Stands b f l s) (picks : b.picks.val ≤ 144115188075855872) (now : U64) :
    bbr.Bbr.start_probe_bw_down b f now ⦃ r => Stands r f l (s.startDown now.val) ⦄ := by
  unfold bbr.Bbr.start_probe_bw_down BbrSpec.Sender.startDown
  have st1 : Stands { b with
      bw_latest := 0#u64, inflight_latest := 0#u64, loss_events_in_round := 0#u64,
      probe_up_acked_per_inc := bbr.INFINITE, is_loss_in_round := false } f l
      { s.resetCongestionSignals with model.probeUpAckedPerInc := BbrSpec.inf } := by
    open_state s st
    unfold BbrSpec.Sender.resetCongestionSignals
    close_state []
  step with (pick_probe_wait_spec st1 picks) as ⟨b1, st2⟩
  have st3 : Stands { b1 with cycle_stamp := now, is_bw_probe_stopping := true } f l
      { BbrSpec.Sender.pickProbeWait { s.resetCongestionSignals with model.probeUpAckedPerInc := BbrSpec.inf } with
        model.cycleStamp := now.val, model.isBwProbeStopping := true } := by
    generalize BbrSpec.Sender.pickProbeWait _ = s at st2 ⊢
    open_state s st2
    close_state []
  step with (start_round_spec st3) as ⟨b2, st4⟩
  generalize BbrSpec.Sender.startRound _ = s at st4 ⊢
  open_state s st4
  close_state []

theorem start_probe_bw_refill_spec (st : Stands b f l s) :
    bbr.Bbr.start_probe_bw_refill b ⦃ r => Stands r f l s.startRefill ⦄ := by
  unfold bbr.Bbr.start_probe_bw_refill BbrSpec.Sender.startRefill
  step with (reset_short_term_model_spec st) as ⟨b1, st1⟩
  generalize BbrSpec.Sender.resetShortTermModel _ = s at st1 ⊢
  have st2 : Stands { b1 with
      bw_probe_up_acked := 0#u64, bw_probe_up_rounds := 0#u8, is_bw_probe_stopping := false,
      prev_probe_precautionary := false } f l { s with
        model.bwProbeUpRounds := 0, model.bwProbeUpAcked := 0,
        model.prevProbePrecautionary := false, model.isBwProbeStopping := false } := by
    open_state s st1
    close_state []
  step with (start_round_spec st2) as ⟨b2, st3⟩
  generalize BbrSpec.Sender.startRound _ = s at st3 ⊢
  open_state s st3
  close_state []

theorem raise_inflight_longterm_slope_spec (st : Stands b f l s) (rounds : b.bw_probe_up_rounds.val ≤ 30) :
    bbr.Bbr.raise_inflight_longterm_slope b f ⦃ r => Stands r f l s.raiseSlope ⦄ := by
  have same : s.raiseSlope = { s with
      model.bwProbeUpRounds := min (b.bw_probe_up_rounds.val + 1) 30
      model.probeUpAckedPerInc := max (f.cwnd.val / 2 ^ b.bw_probe_up_rounds.val) f.smss.val } := by
    unfold BbrSpec.Sender.raiseSlope
    rw [st.cwnd, st.smss, st.model]
    rfl
  rw [same]
  open_state s st
  unfold bbr.Bbr.raise_inflight_longterm_slope
  step as ⟨i, hi⟩
  simp only [lift, bind_ok]
  step as ⟨j, hj⟩
  have least : (core.cmp.impls.OrdU8.min j 30#u8).val = min (b.bw_probe_up_rounds.val + 1) 30 := by
    unfold core.cmp.impls.OrdU8.min; split <;> scalar_tac
  close_state [max_word, least, hi, Nat.shiftRight_eq_div_pow]

theorem start_probe_bw_up_spec {rs : Sample} (st : Stands b f l s) (rounds : b.bw_probe_up_rounds.val ≤ 30) (rate : U64)
    (e : rs.rate = rate.val) : bbr.Bbr.start_probe_bw_up b f rate ⦃ r => Stands r f l (s.startUp rs) ⦄ := by
  unfold bbr.Bbr.start_probe_bw_up BbrSpec.Sender.startUp
  rw [e]
  have st1 := start_round_spec st
  unfold bbr.Bbr.start_round at st1 ⊢
  rw [WP.spec_ok] at st1
  have st2 := reset_full_bw_spec st1 rate
  unfold bbr.Bbr.reset_full_bw at st2 ⊢
  rw [WP.spec_ok] at st2
  simp only [bind_ok]
  refine raise_inflight_longterm_slope_spec ?_ rounds
  generalize BbrSpec.Sender.resetFullBw _ _ = s at st2 ⊢
  open_state s st2
  close_state []

end BbrProof
