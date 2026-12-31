import Proof.Bbr.LossEvents
import Proof.Bbr.Arrive
import Proof.Bbr.Update

/-!
# The other calls of the sender

`update_on_ack`, the window of a recovery, and the questions of the pacer, from `Whole` to `Whole`.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b b' : bbr.Bbr} {f f' : bbr.Flow} {l l' : Kept} {s s' : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ}
  {r : bbr.Sample} {rs : Sample}

theorem packetAt_congr (smss : f'.smss = f.smss) (total : f'.total = f.total) : packetAt f' = packetAt f := by
  funext ps i
  unfold packetAt packetOf
  rw [smss, total]

theorem window_congr (smss : f'.smss = f.smss) (total : f'.total = f.total) : window f' = window f := by
  funext ps first last
  unfold window
  rw [packetAt_congr smss total]

theorem Records.flow (r : Records ps b f first last) (smss : f'.smss = f.smss) (total : f'.total = f.total) :
    Records ps b f' first last :=
  ⟨r.ring, by rw [window_congr smss total]; exact r.waiting, by rw [smss, total]; exact r.inside, by rw [total]; exact r.total, r.few⟩

/-- A step of the model leaves the packets as they are. -/
theorem Whole.keep (w : Whole b f ps first last s) (st : Stands b f l s) (good' : l'.Good) (st' : Stands b' f' l' s')
    (rest : l'.rest = l.rest) : Whole b' f' ps first last s' := by
  have same := (st'.rest.trans rest).trans st.rest.symm
  have waiting : b'.waiting = b.waiting := congrArg Others.waiting same
  have examined : b'.examined = b.examined := congrArg Others.examined same
  have smss : f'.smss = f.smss := congrArg Others.smss same
  have total : f'.total = f.total := congrArg Others.total same
  have packets : s'.packets = s.packets := congrArg Others.packets same
  refine ⟨⟨l', good', st'⟩, (w.records.congr waiting).flow smss total, ?_, by rw [examined]; exact w.below, ?_⟩
  · rw [packets, window_congr smss total]; exact w.packets
  · rw [examined, packetAt_congr smss total]; exact w.examined

/-- **The model, the pacing rate and the window after an ACK** are those of `UpdateOnACK`. -/
theorem update_on_ack_whole (w : Whole b f ps first last s) (h : Room n p p s) (hn : n + 4 + p ≤ topBudget) (sm : Samples r rs)
    (room : SampleRoom n p (s.generateRateSample rs).2) (found : U64) (hfound : found.val ≤ topBudget) (now : U64)
    (hnow : now.val ≤ lastTime) :
    bbr.Bbr.update_on_ack b f r found now ⦃ q => Whole q.1 q.2.1 ps first last (s.updateOnAck rs found.val now.val) ∧
      Room (n + 4 + p) 0 0 (s.updateOnAck rs found.val now.val) ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  have hfound' : found.val ≤ 144115188075855872 := by unfold topBudget at hfound; exact hfound
  refine WP.spec_mono (update_on_ack_spec st good h hn sm room found hfound' now hnow) ?_
  rintro q ⟨l', good', rest, st', _, h'⟩
  exact ⟨w.keep st good' st' rest, h'⟩

theorem check_if_application_limited_whole (w : Whole b f ps first last s) (h : Room n p a s) (hn : n ≤ topBudget) (sent : Bool)
    (all : sent = decide (s.tcp.total ≤ s.tcp.nxt)) :
    bbr.Bbr.check_if_application_limited b f sent ⦃ q => Whole q f ps first last s.checkAppLimited ∧ Room n p a s.checkAppLimited ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  refine WP.spec_mono (check_if_application_limited_spec st (small st h hn) sent all w.waiting) fun q st' => ?_
  exact ⟨w.keep st good st' rfl, room_checkAppLimited h⟩

theorem save_cwnd_whole (w : Whole b f ps first last s) (h : Room n p a s) :
    bbr.Bbr.save_cwnd b f ⦃ q => Whole q f ps first last s.saveCwnd ∧ Room n p a s.saveCwnd ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  exact WP.spec_mono (save_cwnd_spec st) fun q st' => ⟨w.keep st good st' rfl, room_saveCwnd h⟩

theorem restore_cwnd_whole (w : Whole b f ps first last s) (h : Room n p a s) :
    bbr.Bbr.restore_cwnd b f ⦃ q => Whole b q ps first last s.restoreCwnd ∧ Room n p a s.restoreCwnd ∧
      q = { f with cwnd := q.cwnd } ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  exact WP.spec_mono (restore_cwnd_spec st) fun q st' => ⟨w.keep st good st'.1 rfl, room_restoreCwnd h, st'.2⟩

theorem has_room_eq (st : Stands b f l s) (w : Small n p a b f) : bbr.Bbr.has_room b f = ok s.room := by
  have budget := w.budget
  have inflight := w.inflight
  have most := w.most
  obtain ⟨x, run, value⟩ := add64 (x := b.inflight) (y := f.smss) (by omega)
  have e1 : s.conn.inflight = b.inflight.val := by rw [st.conn]; rfl
  unfold bbr.Bbr.has_room BbrSpec.Sender.room
  rw [run, bind_ok, e1, st.smss, st.cwnd, ← value]
  rfl

theorem departure_eq (b : bbr.Bbr) : ∃ x, bbr.Bbr.departure b = ok x ∧ x.val = BbrSpec.divUp b.next_send.val BbrSpec.tick := by
  obtain ⟨x, run, value⟩ := Protocols.success (core.num.U64.div_ceil.spec b.next_send bbr.TICK (by rw [tick_val]; decide))
  refine ⟨x, run, ?_⟩
  rw [value, tick_val, Nat.ceilDiv_eq_add_pred_div]
  rfl

/-- **The time of the next departure.** -/
theorem departure_spec (st : Stands b f l s) : bbr.Bbr.departure b ⦃ x => x.val = s.due ⦄ := by
  obtain ⟨x, run, value⟩ := departure_eq b
  rw [run, WP.spec_ok, value]
  unfold BbrSpec.Sender.due
  rw [st.conn]; rfl

theorem note_full_window_whole (w : Whole b f ps first last s) (h : Room n p a s) (hn : n ≤ topBudget) :
    bbr.Bbr.note_full_window b f ⦃ q =>
      let s' := if s.room then s else { s with conn.cwndLimited := s.conn.delivered + s.conn.inflight }
      Whole q f ps first last s' ∧ Room n p a s' ⦄ := by
  obtain ⟨l, good, st⟩ := w.stands
  have small' := small st h hn
  have budget := small'.budget
  have inflight := small'.inflight
  have delivered := small'.delivered
  unfold bbr.Bbr.note_full_window
  rw [has_room_eq st small', bind_ok]
  dsimp only
  by_cases free : s.room = true
  · rw [ite_eq_left free, ite_eq_left free, WP.spec_ok]
    exact ⟨w, h⟩
  · rw [ite_eq_right free, ite_eq_right free]
    obtain ⟨x, run, value⟩ := add64 (x := b.delivered) (y := b.inflight) (by omega)
    rw [run, bind_ok, WP.spec_ok]
    refine ⟨w.keep st (l' := l) good ?_ rfl, room_cwndLimited h _⟩
    open_state s st
    close_state [value]

/-! ## Before a packet leaves -/

theorem restart_eq (s : Sender) {s1 : Sender} (now : ℕ) (idle : s.conn.inflight = 0 ∧ s.conn.appLimited ≠ 0)
    (e : { s with model.idleRestart := true, model.extraAckedStart := now } = s1) :
    s.handleRestartFromIdle now = if s1.model.phase.inProbeBw then s1.setPacingRateWithGain 100
      else if s1.model.phase = .probeRtt then s1.checkProbeRttDone now else s1 := by
  subst e
  unfold BbrSpec.Sender.handleRestartFromIdle
  rw [ite_eq_left idle]

theorem restart_not (s : Sender) (now : ℕ) (busy : ¬ (s.conn.inflight = 0 ∧ s.conn.appLimited ≠ 0)) :
    s.handleRestartFromIdle now = s := by
  unfold BbrSpec.Sender.handleRestartFromIdle
  rw [ite_eq_right busy]

theorem handle_restart_from_idle_spec (st : Stands b f l s) (h : Room n p a s) (hn : n + 1 ≤ topBudget) (now : U64) :
    bbr.Bbr.handle_restart_from_idle b f now ⦃ q => Stands q.1 q.2 l (s.handleRestartFromIdle now.val) ⦄ := by
  have e1 : s.conn.inflight = b.inflight.val := by rw [st.conn]; rfl
  have e2 : s.conn.appLimited = b.app_limited.val := by rw [st.conn]; rfl
  have zero : ∀ x : U64, x = 0#u64 ↔ x.val = 0 := fun x => eq_word x 0#u64
  unfold bbr.Bbr.handle_restart_from_idle
  by_cases idle : b.inflight = 0#u64
  swap
  · rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq]; exact idle), restart_not _ _ (fun x => idle ((zero _).mpr (e1.symm.trans x.1))), WP.spec_ok]
    exact st
  rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq, not_not]; exact idle)]
  by_cases full : b.app_limited = 0#u64
  · rw [ite_eq_left full, restart_not _ _ (fun x => x.2 (e2.trans ((zero _).mp full))), WP.spec_ok]
    exact st
  rw [ite_eq_right full, in_probe_bw_eq, bind_ok]
  have both : s.conn.inflight = 0 ∧ s.conn.appLimited ≠ 0 :=
    ⟨e1.trans ((zero _).mp idle), fun x => full ((zero _).mpr (e2.symm.trans x))⟩
  have st1 : Stands { b with extra_acked_start := now, idle_restart := true } f l
      { s with model.idleRestart := true, model.extraAckedStart := now.val } := by
    open_state s st
    close_state []
  have h1 := room_restart h now.val
  generalize e : ({ s with model.idleRestart := true, model.extraAckedStart := now.val } : Sender) = s1 at st1 h1
  have e4 : s1.model.phase = phaseOf b.phase := by rw [st1.model]; rfl
  rw [restart_eq s now.val both e, e4]
  by_cases probe : (phaseOf b.phase).inProbeBw = true
  · rw [ite_eq_left probe, ite_eq_left probe]
    step with (set_pacing_rate_with_gain_spec st1 (small st1 h1 (by omega)) 100#u64 (by decide)) as ⟨b2, st2⟩
    exact st2
  · rw [ite_eq_right probe, ite_eq_right probe]
    refine WP.spec_bind (Pₘ := fun q => q = (b.phase, decide (phaseOf b.phase = .probeRtt)))
      (by cases b.phase <;> simp only [WP.spec_ok] <;> rfl) ?_
    rintro _ rfl
    rw [uncurry_apply_pair]
    by_cases inside : phaseOf b.phase = .probeRtt
    · simp only [inside, decide_true, ↓reduceIte]
      exact check_probe_rtt_done_spec st1 h1 (by omega) now
    · simp only [inside, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact st1

end BbrProof
