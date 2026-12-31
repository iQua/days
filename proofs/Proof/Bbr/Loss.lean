import Proof.Bbr.Records
import Proof.Bbr.Transitions
import Proof.Bbr.RoomSend

/-!
# Losses

`lose_below` marks what the scoreboard has found, and `on_timeout` all packets in flight. Both do for each packet what
`HandleLostPacket` says, in ascending order, so they are `markLost` of the specification.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ}

theorem Stands.packets (st : Stands b f l s) (list : List BbrSpec.Packet) :
    Stands b f { l with rest := ⟨b.waiting, b.examined, f.smss, f.total, list⟩ } { s with packets := list } :=
  ⟨st.seed, st.key, st.tcp, st.conn, st.model, st.ring, st.extra, rfl, st.round, st.full⟩

theorem Stands.waiting (st : Stands b f l s) (w : U64) : Stands { b with waiting := w } f { l with rest := ⟨w, b.examined, f.smss, f.total, s.packets⟩ } s :=
  ⟨st.seed, st.key, st.tcp, st.conn, st.model, st.ring, st.extra, rfl, st.round, st.full⟩

theorem note_loss_spec (st : Stands b f l s) (w : Small n p a b f) : bbr.Bbr.note_loss b f ⦃ q => Stands q f l s.noteLoss ⦄ := by
  have events := w.lossEvents
  have budget := w.budget
  have e1 : s.model.isLossInRound = b.is_loss_in_round := by rw [st.model]; rfl
  unfold bbr.Bbr.note_loss BbrSpec.Sender.noteLoss
  rw [e1]
  dsimp only
  have first : (if b.is_loss_in_round = true then ok b
      else bbr.Bbr.save_cwnd { b with loss_round_delivered := b.delivered } f) ⦃ q =>
      Stands q f l (if b.is_loss_in_round = true then s else
        BbrSpec.Sender.saveCwnd { s with model.lossRoundDelivered := s.conn.delivered }) ⦄ := by
    by_cases seen : b.is_loss_in_round = true
    · rw [ite_eq_left seen, ite_eq_left seen, WP.spec_ok]
      exact st
    · rw [ite_eq_right seen, ite_eq_right seen]
      refine save_cwnd_spec ?_
      open_state s st
      close_state []
  refine WP.spec_bind first ?_
  intro b1 st1
  have e2 : (if b.is_loss_in_round = true then s else
      BbrSpec.Sender.saveCwnd { s with model.lossRoundDelivered := s.conn.delivered }).model.lossEventsInRound =
      b.loss_events_in_round.val := by
    split <;> exact congrArg Model.lossEventsInRound st.model
  generalize (if b.is_loss_in_round = true then s else _) = s1 at st1 e2 ⊢
  have e3 : s1.model.lossEventsInRound = b1.loss_events_in_round.val := by rw [st1.model]; rfl
  step as ⟨i, hi⟩
  open_state s1 st1
  close_state [hi]

theorem handleInflightTooHigh_eq (s : Sender) {s1 : Sender} (tx : ℕ) (limited : Bool) (now : ℕ)
    (e : { s with model.prevProbeTooHigh := true, model.checkProbeLoss := false } = s1) :
    s.handleInflightTooHigh tx limited now =
      let s2 := if limited then s1 else { s1 with model.inflightLongterm := max tx (7 * s1.targetInflight / 10) }
      if s2.model.phase = .up then s2.startDown now else s2 := by
  subst e; rfl

theorem handle_inflight_too_high_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (tx : U64) (limited : Bool)
    (now : U64) :
    bbr.Bbr.handle_inflight_too_high b f tx limited now ⦃ q => Stands q f l (s.handleInflightTooHigh tx.val limited now.val) ⦄ := by
  have w := small st h hn
  have h1 : Room n p a { s with model.prevProbeTooHigh := true, model.checkProbeLoss := false } := room_tooHigh h
  have st1 : Stands { b with check_probe_loss := false, prev_probe_too_high := true } f l
      { s with model.prevProbeTooHigh := true, model.checkProbeLoss := false } := by
    open_state s st
    close_state []
  have picks := w.picks
  have budget := w.budget
  unfold bbr.Bbr.handle_inflight_too_high
  generalize e : ({ s with model.prevProbeTooHigh := true, model.checkProbeLoss := false } : Sender) = s1 at st1 h1
  rw [handleInflightTooHigh_eq s tx.val limited now.val e]
  dsimp only
  have target := target_inflight_spec st1 h1 hn
  have e1 : s1.model.phase = phaseOf b.phase := by rw [st1.model]; rfl
  have long : (if limited = true then ok b.inflight_longterm else do
        let i1 ← bbr.Bbr.target_inflight { b with check_probe_loss := false, prev_probe_too_high := true } f
        let i2 ← bbr.mul_div i1 7#u64 10#u64
        ok (core.cmp.impls.OrdU64.max tx i2) : Result U64) ⦃ i =>
      Stands { b with inflight_longterm := i, check_probe_loss := false, prev_probe_too_high := true } f l
        (if limited = true then s1 else { s1 with model.inflightLongterm := max tx.val (7 * s1.targetInflight / 10) }) ⦄ := by
    by_cases app : limited = true
    · rw [ite_eq_left app, ite_eq_left app, WP.spec_ok]
      exact st1
    · rw [ite_eq_right app, ite_eq_right app]
      refine WP.spec_bind target ?_
      rintro i1 ⟨hi1, le⟩
      have fits : i1.val * (7#u64 : U64).val / (10#u64 : U64).val < 18446744073709551616 := by
        show i1.val * 7 / 10 < _; omega
      step with (mul_div_spec i1 7#u64 10#u64 fits) as ⟨i2, hi2⟩
      have hi2 : i2.val = 7 * s1.targetInflight / 10 := by
        rw [hi2, hi1]; show s1.targetInflight * 7 / 10 = _; rw [Nat.mul_comm]
      rw [← hi2]
      open_state s1 st1
      close_state [max_word]
  refine WP.spec_bind long ?_
  intro i st2
  have e2 : (if limited = true then s1 else { s1 with model.inflightLongterm := max tx.val (7 * s1.targetInflight / 10) }).model.phase
      = phaseOf b.phase := by split <;> exact e1
  rw [e2]
  generalize (if limited = true then s1 else _) = s2 at st2 ⊢
  refine WP.spec_bind (Pₘ := fun q => q = (b.phase, decide (phaseOf b.phase = .up)))
    (by cases b.phase <;> simp only [WP.spec_ok] <;> rfl) ?_
  rintro _ rfl
  rw [uncurry_apply_pair]
  by_cases up : phaseOf b.phase = .up
  · simp only [up, decide_true, ↓reduceIte]
    exact start_probe_bw_down_spec st2 (by exact Nat.le_trans picks budget) now
  · simp only [up, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact st2

theorem handle_lost_packet_spec (st : Stands b f l s) (h : Room n p a s) (packet : bbr.packets.Packet) (i : ℕ) (size : U64)
    (hsize : size.val = (packetOf f i packet).size) (hn : n + size.val + 1 ≤ topBudget) (now : U64) :
    bbr.Bbr.handle_lost_packet b f packet size now ⦃ q => Stands q f l (s.handleLostPacket now.val (packetOf f i packet)) ⦄ := by
  have w := small st h (by omega)
  have budget := w.budget
  have lost := w.lost
  have hn' : n + size.val + 1 ≤ 144115188075855872 := by unfold topBudget at hn; exact hn
  obtain ⟨x, r1, v1⟩ := add64 (x := b.lost) (y := size) (by omega)
  obtain ⟨tx, r2, v2, small2⟩ := tx_in_flight_eq f i packet
  unfold bbr.Bbr.handle_lost_packet BbrSpec.Sender.handleLostPacket
  rw [r1, ← hsize]
  dsimp only
  simp only [lift, bind_ok]
  have st1 : Stands { b with lost := x, inflight := core.num.U64.saturating_sub b.inflight size } f l
      { s with conn.lost := s.conn.lost + size.val, conn.inflight := s.conn.inflight - size.val } := by
    open_state s st
    close_state [v1, sat_sub]
  have h1 : Room (n + size.val) p a
      { s with conn.lost := s.conn.lost + size.val, conn.inflight := s.conn.inflight - size.val } := room_lost h size.val
  generalize ({ s with conn.lost := s.conn.lost + size.val, conn.inflight := s.conn.inflight - size.val } : Sender) = s1
    at st1 h1 ⊢
  step with (note_loss_spec st1 (small st1 h1 (by omega))) as ⟨b2, st2⟩
  have h2 := room_noteLoss h1
  generalize s1.noteLoss = s2 at st2 h2 ⊢
  have e1 : s2.model.checkProbeLoss = b2.check_probe_loss := by rw [st2.model]; rfl
  have e2 : s2.conn.lost = b2.lost.val := by rw [st2.conn]; rfl
  rw [e1, e2]
  by_cases check : b2.check_probe_loss = true
  swap
  · rw [ite_eq_right check, ite_eq_left (by simpa using check), WP.spec_ok]
    exact st2
  have no : ¬ (!b2.check_probe_loss) = true := by simpa using check
  rw [ite_eq_left check, ite_eq_right no, r2, bind_ok, is_inflight_too_high_eq, bind_ok]
  have before := sat_sub b2.lost packet.lost
  have e3 : (packetOf f i packet).lost = packet.lost.val := rfl
  rw [e3, ← before, ← v2]
  generalize core.num.U64.saturating_sub b2.lost packet.lost = y at before ⊢
  by_cases high : BbrSpec.Sender.isInflightTooHigh y.val tx.val = true
  · rw [ite_eq_left high, ite_eq_left high]
    step with (inflight_at_loss_spec tx y size small2) as ⟨z, hz, hz'⟩
    rw [app_limited_eq f i packet, bind_ok, ← hz]
    exact handle_inflight_too_high_spec st2 h2 hn z _ now
  · rw [ite_eq_right high, ite_eq_right high, WP.spec_ok]
    exact st2

/-- One packet in flight is marked as lost. -/
theorem lose_spec (st : Stands b f l s) (h : Room n p a s) (hn : n + f.smss.val + 1 ≤ topBudget) (r : Records ps b f first last)
    (index : U64) (hi : first ≤ index.val) (hi' : index.val < last) (flying : (packetAt f ps index.val).inFlight = true) (now : U64) :
    bbr.Bbr.lose b f ps index now ⦃ q =>
      Stands q.1 f { l with rest := ⟨q.1.waiting, b.examined, f.smss, f.total, s.packets⟩ } (s.handleLostPacket now.val (packetAt f ps index.val)) ∧
      Records q.2 q.1 f first last ∧ packetAt f q.2 index.val = { packetAt f ps index.val with isLost := true } ∧
      ∀ j, first ≤ j → j < last → j ≠ index.val → packetAt f q.2 j = packetAt f ps j ⦄ := by
  obtain ⟨k, slots, room⟩ := r.slots hi hi'
  have few := r.few_waiting
  obtain ⟨q, r1, slots', written⟩ := set_lost_eq slots index
  obtain ⟨w, r2, v2⟩ := add64 (x := b.waiting) (y := 1#u64) (by show _ + 1 < _; omega)
  have v2 : w.val = b.waiting.val + 1 := v2
  obtain ⟨size, r3, v3, le, _⟩ := packet_size_eq r index hi' (view ps index.val)
  unfold bbr.Bbr.lose
  rw [get_eq slots, bind_ok, r1, bind_ok, r2, bind_ok, r3, bind_ok]
  refine WP.spec_bind (handle_lost_packet_spec (st.waiting w) h (view ps index.val) index.val size v3 (by omega) now) fun b1 st1 => ?_
  have same : b1.waiting = w := congrArg Others.waiting st1.rest
  obtain ⟨here, other⟩ := written_at (f := f) written slots room hi hi'
  rw [packetOf_lost] at here
  rw [WP.spec_ok]
  dsimp only
  rw [same]
  refine ⟨st1, r.write slots room slots' written hi hi' ?_, here, other⟩
  rw [same, v2, packetOf_lost]
  have old : waits (packetAt f ps index.val) = false := by
    unfold BbrSpec.Packet.inFlight at flying
    unfold waits
    simp at flying ⊢; simp [flying]
  have new : waits { packetOf f index.val (view ps index.val) with isLost := true } = true := by
    unfold packetAt BbrSpec.Packet.inFlight at flying
    unfold waits
    simp at flying ⊢; exact flying.1
  rw [old, new]; rfl

end BbrProof
