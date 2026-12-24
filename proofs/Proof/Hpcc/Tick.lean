import Proof.Hpcc.Send

/-!
# The tick of an HPCC sender

`host::pair::tick` runs when the tick of a sender comes. For an HPCC sender it is `Sender.tick` of the specification: the sender
waits at the card, or it sets another tick, or it rests. No packet leaves with a tick.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran)
open HpccSpec (Flow Sender)

variable {hops : Nat} {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

/-- The event is the tick that the sender has set. -/
structure Due (context : scalar.host.pair.Context) (g : FlowGeneratorState) (armed : Bool) (token : PayloadId) : Prop where
  armed : armed = true
  token : token = context.parent.payload
  time : g.next_emission.departure_time_ns = context.parent.key.time_ns

/-- `host::pair::expected` -/
theorem expected_spec {context : scalar.host.pair.Context} {armed : Bool} {token : PayloadId}
    (run : scalar.host.pair.expected context g armed token = ok (.Ok ())) : Due context g armed token := by
  unfold scalar.host.pair.expected at run
  have never : ∀ e, scalar.host.pair.Context.unexpected context >>= (fun ee => ok (core.result.Result.Err ee)) ≠
      (ok (core.result.Result.Ok e) : Result (core.result.Result Unit scalar.ExecutionError)) := by
    intro e h
    obtain ⟨_, _, h⟩ := ran h
    cases CardProof.same h
  split at run
  · rename_i on
    simp only [PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, bind_ok] at run
    split at run
    · rename_i same
      split at run
      · rename_i time
        exact ⟨on, by simpa using same, time⟩
      · exact absurd run (never _)
    · exact absurd run (never _)
  · exact absurd run (never _)

/-- **What a tick does.** -/
structure Ticks (context : scalar.host.pair.Context) (g : FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) (tick : Option U64) (g' : FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  due : Due context g q.pacer_armed q.pacing_timer_payload
  state : senderOf g' q' history = (senderOf g q history).tick (flowOf q) context.parent.key.time_ns.val context.stop_time_ns.val
  tick : tick.map (·.val) = (senderOf g' q' history).pacer.due
  moved : Moved g q g' q'

/-- **`host::pair::tick` is `Sender.tick`** for an HPCC sender, and the sender stands. The step writes no row of the trace. -/
theorem tick_spec {context : scalar.host.pair.Context} {selective selective' : Option roce_selective.HostSelectiveRoceState}
    {rows rows' : scalar.host.RoceRows} {tick : Option U64} (stands : Stands hops g q history)
    (run : scalar.host.pair.tick context g selective rows = ok (.Ok tick, g', selective', rows')) :
    selective' = selective ∧ rows' = rows ∧ ∃ q', Stands hops g' q' history ∧ Ticks context g q history tick g' q' := by
  unfold scalar.host.pair.tick scalar.card.release at run
  rw [stands.kind] at run
  dsimp only at run
  obtain ⟨_, expected, run⟩ := ran run
  pass run as u
  simp only [bind_ok] at run
  obtain ⟨⟨res, g₂, q₂⟩, decided, run⟩ := ran run
  cases CardProof.same run
  obtain ⟨stands', after, timer, settled⟩ := Stands.settled (g₁ := { g with next_emission := { g.next_emission with status := .Blocked }, kind := .Hpcc q })
    (q₁ := { q with pacer_armed := false }) (history := history) stands.flow (stands.valid.paced _) (stands.whole.same rfl rfl rfl rfl)
    (by simp) decided
  exact ⟨rfl, rfl, q₂, stands', ⟨expected_spec expected, after, timer,
    ⟨by rw [settled.sender], by rw [settled.generator], settled.departure, fun quiet idle => by
      rw [settled.sender]; rw [settled.sender, settled.generator] at idle; exact quiet idle⟩⟩⟩

end HpccProof
