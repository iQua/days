import Proof.Bbr.Whole

/-!
# The delivery of packets

`deliver` goes over a range of packets and samples each one that no ACK has covered before, in ascending order, as
`UpdateRateSample` says. `Fresh` is the relation of the samples before the RTT is known.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ}
  {r : bbr.Sample} {rs : Sample}

/-- The samples agree but for the RTT. -/
def Fresh (r : bbr.Sample) (rs : Sample) : Prop := Samples r { rs with rtt := if r.has_data then some r.rtt.val else none }

theorem fresh_empty (r : bbr.Sample) (zero : r = ⟨false, false, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩) :
    Fresh r {} := by
  subst zero
  constructor <;> rfl

theorem update_rate_sample_spec (st : Stands b f l s) (sm : Fresh r rs) (i : ℕ) (packet : bbr.packets.Packet) (stop size now : U64)
    (hstop : stop.val = (packetOf f i packet).stop) (hsize : size.val = (packetOf f i packet).size)
    (small : r.newly_acked.val + size.val < 18446744073709551616) (small' : b.delivered.val + size.val < 18446744073709551616) :
    bbr.Bbr.update_rate_sample b r packet stop size now ⦃ q =>
      Stands q.1 f l { s with conn := (BbrSpec.Sender.updateRateSample s.conn rs now.val (packetOf f i packet)).1 } ∧
      Fresh q.2 (BbrSpec.Sender.updateRateSample s.conn rs now.val (packetOf f i packet)).2 ⦄ := by
  obtain ⟨x, r1, v1⟩ := add64 small
  obtain ⟨y, r2, v2⟩ := add64 small'
  obtain ⟨tx, r3, v3, _⟩ := tx_in_flight_eq f i packet
  have same : ∀ q : BbrSpec.Packet, BbrSpec.Sender.updateRateSample s.conn rs now.val q =
      let c : Conn := { s.conn with
        delivered := s.conn.delivered + q.size, deliveredTime := now.val, inflight := if q.inFlight then s.conn.inflight - q.size else s.conn.inflight }
      let rs1 := { rs with newlyAcked := rs.newlyAcked + q.size }
      if rs.hasData = false ∨ q.sendTime > s.conn.firstSendTime ∨ (q.sendTime = s.conn.firstSendTime ∧ q.stop > rs.lastAckedId) then
        ({ c with firstSendTime := q.sendTime },
         { rs1 with hasData := true, priorDelivered := q.delivered, priorTime := q.deliveredTime, priorLost := q.lost,
                    txInFlight := q.txInFlight, appLimited := q.appLimited, sendElapsed := q.sendTime - q.firstSendTime,
                    ackElapsed := now.val - q.deliveredTime, lastAckedId := q.stop })
      else (c, rs1) := by
    intro q
    unfold BbrSpec.Sender.updateRateSample
    simp only [Bool.not_eq_true']
  have data : rs.hasData = r.has_data := sm.hasData
  have id : rs.lastAckedId = r.last_acked_id.val := sm.lastAckedId
  have e1 : s.conn.firstSendTime = b.first_send_time.val := by rw [st.conn]; rfl
  have flying : ∃ z : U64, (if (packetOf f i packet).inFlight = true then ok (core.num.U64.saturating_sub b.inflight size)
      else ok b.inflight : Result U64) = ok z ∧
      z.val = if (packetOf f i packet).inFlight then s.conn.inflight - (packetOf f i packet).size else s.conn.inflight := by
    rw [st.conn, ← hsize]
    split
    · exact ⟨_, rfl, sat_sub _ _⟩
    · exact ⟨_, rfl, rfl⟩
  obtain ⟨z, r4, v4⟩ := flying
  have elapsed := sat_sub packet.send_time packet.first_send_time
  have elapsed' := sat_sub now packet.delivered_time
  rw [same, data, id, e1, ← hstop]
  unfold bbr.Bbr.update_rate_sample
  rw [r1, bind_ok, r2, bind_ok, in_flight_eq f i packet, bind_ok, r4, bind_ok, r3, app_limited_eq f i packet]
  simp only [lift, bind_ok, gt_word, eq_word]
  rw [← v4, ← hsize]
  have t1 : (packetOf f i packet).sendTime = packet.send_time.val := rfl
  have t2 : (packetOf f i packet).firstSendTime = packet.first_send_time.val := rfl
  have t3 : (packetOf f i packet).deliveredTime = packet.delivered_time.val := rfl
  have t4 : (packetOf f i packet).delivered = packet.delivered.val := rfl
  have t5 : (packetOf f i packet).lost = packet.lost.val := rfl
  rw [t1, t2, t3, t4, t5, ← v3, ← elapsed, ← elapsed']
  have newly : rs.newlyAcked = r.newly_acked.val := sm.newlyAcked
  have taken : Stands { b with delivered := y, delivered_time := now, first_send_time := packet.send_time, inflight := z } f l
      { s with conn := { s.conn with
        delivered := s.conn.delivered + size.val, deliveredTime := now.val, inflight := z.val, firstSendTime := packet.send_time.val } } := by
    open_state s st
    close_state [v2]
  have left' : Stands { b with delivered := y, delivered_time := now, inflight := z } f l
      { s with conn := { s.conn with delivered := s.conn.delivered + size.val, deliveredTime := now.val, inflight := z.val } } := by
    open_state s st
    close_state [v2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := sm
  by_cases has : r.has_data = true
  swap
  · have none : r.has_data = false := by simpa using has
    rw [ite_eq_right has, ite_eq_left (Or.inl none), WP.spec_ok]
    refine ⟨taken, ?_⟩
    constructor <;> dsimp only <;> first | rfl | assumption | exact has.symm | (rw [v1, newly])
  rw [ite_eq_left has]
  by_cases later : b.first_send_time.val < packet.send_time.val
  · rw [ite_eq_left later, ite_eq_left (Or.inr (Or.inl later)), WP.spec_ok]
    refine ⟨taken, ?_⟩
    constructor <;> dsimp only <;> first | rfl | assumption | exact has.symm | (rw [v1, newly])
  rw [ite_eq_right later]
  by_cases tie : packet.send_time.val = b.first_send_time.val
  · rw [ite_eq_left tie]
    by_cases beyond : r.last_acked_id.val < stop.val
    · rw [ite_eq_left beyond, ite_eq_left (Or.inr (Or.inr ⟨tie, beyond⟩)), WP.spec_ok]
      refine ⟨taken, ?_⟩
      constructor <;> dsimp only <;> first | rfl | assumption | exact has.symm | (rw [v1, newly])
    · have no : ¬ (r.has_data = false ∨ packet.send_time.val > b.first_send_time.val ∨
          packet.send_time.val = b.first_send_time.val ∧ stop.val > r.last_acked_id.val) := by
        rintro (x | x | x)
        · rw [has] at x; cases x
        · exact later x
        · exact beyond x.2
      rw [ite_eq_right beyond, ite_eq_right no, WP.spec_ok]
      refine ⟨left', ?_⟩
      constructor <;> dsimp only <;> first | rfl | assumption | exact has.symm | (rw [v1, newly])
  · have no : ¬ (r.has_data = false ∨ packet.send_time.val > b.first_send_time.val ∨
        packet.send_time.val = b.first_send_time.val ∧ stop.val > r.last_acked_id.val) := by
      rintro (x | x | x)
      · rw [has] at x; cases x
      · exact later x
      · exact tie x.1
    rw [ite_eq_right tie, ite_eq_right no, WP.spec_ok]
    refine ⟨left', ?_⟩
    constructor <;> dsimp only <;> first | rfl | assumption | exact has.symm | (rw [v1, newly])

theorem sample_rtt_spec (st : Stands b f l s) (sm : Fresh r rs) (rtt : U64) :
    bbr.Bbr.sample_rtt b r rtt ⦃ q =>
      Stands q.1 f l { s with conn.minRtt := if rs.hasData then min s.conn.minRtt rtt.val else s.conn.minRtt } ∧
      Samples q.2 { rs with rtt := if rs.hasData then some rtt.val else none } ⦄ := by
  have data : rs.hasData = r.has_data := sm.hasData
  unfold bbr.Bbr.sample_rtt
  rw [data]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := sm
  by_cases has : r.has_data = true
  · simp only [has, ↓reduceIte, lift, bind_ok, WP.spec_ok]
    refine ⟨?_, ?_⟩
    · open_state s st
      close_state [min_word]
    · constructor <;> dsimp only <;> first | assumption | rfl | (rw [← has]; assumption) | simp only [has, ↓reduceIte]
  · have none : r.has_data = false := by simpa using has
    simp only [none, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨st, ?_⟩
    constructor <;> dsimp only <;> first | assumption | rfl | (rw [← none]; assumption) | simp only [none, Bool.false_eq_true, ↓reduceIte]

end BbrProof
