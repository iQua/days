import Proof.Card.Expected
import Proof.Swift.Send

/-!
# The tick of a Swift sender

`host::pair::tick` runs when the tick of a sender comes. For a Swift sender it is `SwiftSpec.onTick`: the sender waits at the card, or
it sets another tick, or it rests. No packet leaves with a tick.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran Due expected_spec)

variable {g g' : FlowGeneratorState} {q q' : SwiftGenerator}

/-- The rows of the trace after a step of a Swift sender. The step writes the row `made` if the trace is on. -/
def Traced (context : scalar.host.pair.Context) (rows : scalar.host.RoceRows)
    (made : Result mechanism_trace.MechanismTransitionRecord) (rows' : scalar.host.RoceRows) : Prop :=
  if context.full then ∃ row, made = ok row ∧ rows' = { rows with sender := some row } else rows' = rows

/-- **What a tick does.** -/
structure Ticks (context : scalar.host.pair.Context) (g : FlowGeneratorState) (q : SwiftGenerator) (tick : Option U64)
    (g' : FlowGeneratorState) (q' : SwiftGenerator) : Prop where
  due : Due context g q.pacer_armed q.pacing_timer_payload
  state : senderOf g' q' =
    SwiftSpec.onTick (senderConfigOf q) (senderOf g q) context.stop_time_ns.val context.parent.key.time_ns.val
  tick : tick.map (·.val) = (senderOf g' q').pacer.due
  moved : Moved g q g' q'
  arrivals : g'.feedback.arrivals = g.feedback.arrivals

/-- **`host::pair::tick` is `SwiftSpec.onTick`** for a Swift sender, and the sender stands. The step sets no timeout and replaces none.
The ends of the other transports stay as they were. -/
theorem tick_spec {context : scalar.host.pair.Context} {ends ends' : Option roce_selective.HostSelectiveRoceState × Option SwiftHostReceivers}
    {rows rows' : scalar.host.RoceRows} {timers : scalar.qp.Timers} (stands : Stands g q)
    (run : scalar.host.pair.tick context g ends rows = ok (.Ok timers, g', ends', rows')) :
    ends' = ends ∧ timers.superseded_ns = none ∧ timers.timer_ns = none ∧
      ∃ q', Stands g' q' ∧ Ticks context g q timers.tick_ns g' q' ∧
      Traced context rows (scalar.swift.sender_row context.parent.key context.node context.flow .Tick q q' none) rows' := by
  unfold scalar.host.pair.tick scalar.card.release at run
  rw [stands.kind] at run
  dsimp only at run
  obtain ⟨_, expected, run⟩ := ran run
  pass run as u
  simp only [bind_ok] at run
  obtain ⟨⟨res, g₂, q₂⟩, decided, run⟩ := ran run
  pass run as tick
  obtain ⟨stands', after, timer, settled⟩ := Stands.settled
    (g₁ := { g with next_emission := { g.next_emission with status := .Blocked }, kind := .Swift q })
    (q₁ := { q with pacer_armed := false }) { stands.bounds with } stands.sent (by simp) decided
  have does : Ticks context g q tick g₂ q₂ :=
    ⟨expected_spec expected, after, timer, ⟨by rw [settled.sender], by rw [settled.generator], settled.departure⟩,
      by rw [settled.generator]⟩
  split at run
  · rename_i full
    obtain ⟨row, made, run⟩ := ran run
    cases CardProof.same run
    exact ⟨rfl, rfl, rfl, q₂, stands', does, by rw [Traced, ite_eq_left full]; exact ⟨row, made, rfl⟩⟩
  · rename_i off
    cases CardProof.same run
    exact ⟨rfl, rfl, rfl, q₂, stands', does, by rw [Traced, ite_eq_right off]⟩

end SwiftProof
