import Proof.Bbr.Arrive
import Proof.Bbr.Update

/-!
# The sample that the deliveries leave

Of the premises on the sample of an ACK, only two speak of the network: its rate and its RTT. The others follow here.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

variable {f : bbr.Flow} {s : Sender} {n p a : ℕ} {ps : bbr.packets.Packets} {first last : ℕ} {rs : Sample}

/-- What `generateRateSample` finds: P.tx_in_flight fits, and it has not run yet. -/
def Plain (rs : Sample) : Prop := rs.txInFlight ≤ 1152921504606846976 ∧ rs.delivered = 0 ∧ rs.lost = 0

theorem plain_fold (now : ℕ) : ∀ (list : List BbrSpec.Packet) (x : Conn × Sample), (∀ q ∈ list, q.txInFlight ≤ 1152921504606846976) →
    Plain x.2 → Plain (list.foldl (sampled now) x).2 := by
  intro list
  induction list with
  | nil => intro x _ h; exact h
  | cons q list ih =>
    intro x small h
    refine ih _ (fun q' h' => small q' (List.mem_cons_of_mem _ h')) ?_
    have one := small q (by simp)
    unfold sampled BbrSpec.Sender.updateRateSample
    dsimp only
    split
    · exact ⟨one, h.2.1, h.2.2⟩
    · exact h

theorem window_small : ∀ q ∈ window f ps first last, q.txInFlight ≤ 1152921504606846976 := by
  intro q hq
  obtain ⟨i, _, _, rfl⟩ := mem_window hq
  obtain ⟨_, _, value, small⟩ := tx_in_flight_eq f i (view ps i)
  unfold packetAt
  rw [← value]; exact small

/-- **The sample of an ACK is one that `update_on_ack` takes**, if its rate is at most `2^40` bytes per second and its RTT at
most 52 days. -/
theorem sample_room (h : Room n p a s) (newly : rs.newlyAcked = p) (plain : Plain rs)
    (rate : (s.generateRateSample rs).2.rate ≤ topRate) (rtt : ∀ r, rs.rtt = some r → r ≤ lastTime) :
    SampleRoom n p (s.generateRateSample rs).2 := by
  obtain ⟨tx, delivered, lost⟩ := plain
  have h1 := room_generateRateSample (rs := rs) h
  have e1 : (s.generateRateSample rs).1.conn.delivered = s.conn.delivered := by
    unfold BbrSpec.Sender.generateRateSample; dsimp only
    split <;> split <;> (try split) <;> rfl
  have same : (s.generateRateSample rs).2.newlyAcked = rs.newlyAcked ∧ (s.generateRateSample rs).2.txInFlight = rs.txInFlight ∧
      (s.generateRateSample rs).2.rtt = rs.rtt ∧ (s.generateRateSample rs).2.delivered ≤ s.conn.delivered ∧
      (s.generateRateSample rs).2.lost ≤ s.conn.lost := by
    unfold BbrSpec.Sender.generateRateSample
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, by dsimp only; rw [delivered]; exact Nat.zero_le _, by dsimp only; rw [lost]; exact Nat.zero_le _⟩
    · split <;> split <;> exact ⟨rfl, rfl, rfl, Nat.sub_le _ _, Nat.sub_le _ _⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := same
  exact ⟨a1.trans newly, rate, Nat.le_trans a4 h.delivered, Nat.le_trans a5 h.lost, by rw [a2]; exact tx, by rw [a3]; exact rtt⟩

end BbrProof
