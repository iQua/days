import Proof.Card.Expected
import Proof.Hpcc.Send

/-!
# The tick of an HPCC sender

`host::pair::tick` runs when the tick of a sender comes. For an HPCC sender it is `Sender.tick` of the specification: the sender
waits at the card, or it sets another tick, or it rests. No packet leaves with a tick.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran Due expected_spec)
open HpccSpec (Flow Sender)

variable {hops : Nat} {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

/-- **What a tick does.** -/
structure Ticks (context : scalar.host.pair.Context) (g : FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) (tick : Option U64) (g' : FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  due : Due context g q.pacer_armed q.pacing_timer_payload
  state : senderOf g' q' history = (senderOf g q history).tick (flowOf q) context.parent.key.time_ns.val context.stop_time_ns.val
  tick : tick.map (·.val) = (senderOf g' q' history).pacer.due
  moved : Moved g q g' q'

/-- **`host::pair::tick` is `Sender.tick`** for an HPCC sender, and the sender stands. The step writes no row of the trace.
It sets no timeout and replaces none, and the ends of the other transports stay as they were. -/
theorem tick_spec {context : scalar.host.pair.Context} {ends ends' : Option roce_selective.HostSelectiveRoceState × Option SwiftHostReceivers}
    {rows rows' : scalar.host.RoceRows} {timers : scalar.qp.Timers} (stands : Stands hops g q history)
    (run : scalar.host.pair.tick context g ends rows = ok (.Ok timers, g', ends', rows')) :
    ends' = ends ∧ rows' = rows ∧ timers.superseded_ns = none ∧ timers.timer_ns = none ∧
      ∃ q', Stands hops g' q' history ∧ Ticks context g q history timers.tick_ns g' q' := by
  unfold scalar.host.pair.tick scalar.card.release at run
  rw [stands.kind] at run
  dsimp only at run
  obtain ⟨_, expected, run⟩ := ran run
  pass run as u
  simp only [bind_ok] at run
  obtain ⟨⟨res, g₂, q₂⟩, decided, run⟩ := ran run
  pass run as tick
  cases CardProof.same run
  obtain ⟨stands', after, timer, settled⟩ := Stands.settled (g₁ := { g with next_emission := { g.next_emission with status := .Blocked }, kind := .Hpcc q })
    (q₁ := { q with pacer_armed := false }) (history := history) stands.flow (stands.valid.paced _)
    (by simp) decided
  exact ⟨rfl, rfl, rfl, rfl, q₂, stands', ⟨expected_spec expected, after, timer,
    ⟨by rw [settled.sender], by rw [settled.generator], settled.departure, fun quiet idle => by
      rw [settled.sender]; rw [settled.sender, settled.generator] at idle; exact quiet idle⟩⟩⟩

end HpccProof
