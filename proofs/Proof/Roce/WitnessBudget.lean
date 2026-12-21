import Proof.Roce.Reservation
import Proof.Roce.WitnessEntry
import Proof.Roce.Trace

/-! Project the captured states onto the five sender actions. The two
receiver events leave the sender's clocks unchanged. The live timeout
charges one pacing request and one renewal. Both ACKs remove a timer. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std Result RustTime.image RustTime.validate
open PfcControl.Grid (senderConfig)
open LeanGuard.Days.Roce

private def clock (p : Pair) := initialState p.g p.r

def spent : Usage := ⟨2, 1, 2, 3⟩

set_option maxRecDepth 4096 in
theorem prefix_bill : Timeline start.g start.r inventory spent := by
  have a : Pulse (senderConfig start.r) stop.val (clock start) (clock sent) tick1.key.time_ns.val 0 1 ⟨1, 0, 0, 1⟩ :=
    .tick (blocked := false)
      ⟨rfl, rfl, rfl, by intro h; contradiction, fun _ => .inl ⟨rfl, .inr rfl⟩⟩
      (.first (by decide))
  have b : Pulse (senderConfig start.r) stop.val (clock sent) (clock rewound) alarm1.key.time_ns.val 1 1 ⟨0, 1, 0, 1⟩ :=
    .other (.grid rfl (by decide) rfl (.inr (by decide +kernel)) rfl)
      ⟨le_rfl, fun _ _ => rfl, fun h => (Nat.lt_irrefl _ h).elim⟩ (.fire (by decide))
  have d : Pulse (senderConfig start.r) stop.val (clock received) (clock acknowledged)
      reply1.key.time_ns.val 1 1 ⟨0, 0, 1, 0⟩ :=
    .other (.stay rfl rfl (.inl rfl))
      ⟨by decide, fun h => (absurd h (by decide)), fun _ => by decide⟩ .disarm
  have e : Pulse (senderConfig start.r) stop.val (clock acknowledged) (clock lastSent)
      tick2.key.time_ns.val 1 50001 ⟨1, 0, 0, 1⟩ :=
    .tick (blocked := false)
      ⟨rfl, rfl, rfl, by intro h; contradiction, fun _ => .inl ⟨rfl, .inl rfl⟩⟩
      (.first (by decide))
  have f : Pulse (senderConfig start.r) stop.val (clock lastReceived) (clock complete)
      reply2.key.time_ns.val 50001 50001 ⟨0, 0, 1, 0⟩ :=
    .other (.stay rfl rfl (.inl rfl))
      ⟨by decide, fun h => (absurd h (by decide)), fun _ => by decide⟩ .disarm
  have last := History.cons (cut := tick2.key.time_ns.val) (by decide) (by decide) f .nil
  have send := History.cons (cut := reply1.key.time_ns.val) (by decide) (by decide) e last
  have ack := History.cons (cut := alarm1.key.time_ns.val) (by decide) (by decide) d send
  have loss := History.cons (cut := tick1.key.time_ns.val) (by decide) (by decide) b ack
  exact .running (first := tick1.key.time_ns) rfl rfl
    (.cons (by decide) (by decide) a loss)

/-- The five grid slots pay for at most five DATA packets and five
replies. The initial entry has no resident DATA, reply or timeout. -/
def Accounted : Prop :=
    spent.ordinary ≤ (5#u64).val ∧
    spent.pacing + booked inventory.stop.val (clock start) + spent.timers +
      wakeCredit (senderConfig start.r) (5#u64).val ≤ (29#u64).val

theorem budget : Accounted := by
  have grid := opportunities_refines start.g start.r inventory.gated inventory.stop inventory.first
    admitted.state.period
  rw [(checked_slots_ok _ 5#u64).mpr (by rfl)] at grid
  obtain ⟨k, renew, timers⟩ := timer_installations_refines inventory.stop inventory.first
    start.r.rto_ns (importedDeadline start.g start.r) 5#u64 5#u64
  change k.map UScalar.val = some 17 at timers
  have hk : k = some 17#u64 := by
    cases k
    · contradiction
    · rw [Option.some.injEq, UScalar.eq_equiv]
      exact Option.some.inj timers
  rw [hk] at renew
  obtain ⟨w, extra, count⟩ := restart_ticks_refines start.r 5#u64
  have hw : w = 7#u64 := by rw [UScalar.eq_equiv, count]; rfl
  rw [hw] at extra
  have trace : Routed spent 0#u64 0#u64
      [(markedData1.id, some ack1.id), (markedData2.id, some ack2.id)] :=
    ⟨[], [], [], [], [ack1.id, ack2.id], [some data1.id, some data2.id],
      rfl, rfl, rfl, rfl, .refl _, .refl _⟩
  have charged := admitted.reserved_events (subtotal := 22#u64) (total := 29#u64)
    (data := 5#u64) prefix_bill trace rfl rfl grid renew extra rfl rfl
  exact ⟨charged.1.data, charged.2.2⟩

end RoceProof.Witness
