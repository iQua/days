import Proof.Hpcc.Tick

/-!
# The timeout of an HPCC sender

`hpcc::timeout` takes the sender back to its first byte that is not acknowledged. It is `Sender.timeout` of the specification.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran)
open HpccSpec (Flow Sender)

variable {hops : Nat} {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

/-- The timer of a timeout counts only at the present deadline of the sender. -/
def Live (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) (parent : Event) : Prop :=
  (senderOf g q history).deadline = some parent.key.time_ns.val ∧ q.pacing_timer_payload = parent.payload

/-- `hpcc::live_timeout` -/
theorem live_timeout_spec (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) (parent : Event) :
    ∃ b, scalar.hpcc.live_timeout g q parent = ok b ∧ (b = true ↔ Live g q history parent) := by
  have none_ : q.rto_ns != 0#u64 ↔ q.rto_ns.val ≠ 0 := by simp [UScalar.eq_equiv]
  unfold scalar.hpcc.live_timeout Live
  by_cases armed : q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val
  · have deadline : (senderOf g q history).deadline = some q.rto_deadline_ns.val := ite_eq_left armed
    rw [ite_eq_left (none_.mpr armed.1), ite_eq_left (show q.snd_una < g.bytes_emitted from armed.2), deadline]
    by_cases due : q.rto_deadline_ns = parent.key.time_ns
    · exact ⟨_, by rw [ite_eq_left due]; rfl, by simp [due]⟩
    · have : q.rto_deadline_ns.val ≠ parent.key.time_ns.val := fun h => due (UScalar.eq_of_val_eq h)
      exact ⟨_, by rw [ite_eq_right due], by simp [this]⟩
  · have deadline : (senderOf g q history).deadline = none := ite_eq_right armed
    rw [deadline]
    split
    · rename_i on
      exact ⟨_, by rw [ite_eq_right (show ¬q.snd_una < g.bytes_emitted from fun h => armed ⟨none_.mp on, h⟩)], by simp⟩
    · exact ⟨_, rfl, by simp⟩

/-- **What a timeout does.** `deadline` is the next one. -/
structure Expires (now stop : U64) (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry)
    (deadline : U64) (tick : Option U64) (g' : FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  state : senderOf g' q' history = (senderOf g q history).timeout (flowOf q) now.val stop.val
  deadline : deadline.val = now.val + q.rto_ns.val ∧ (senderOf g' q' history).deadline = some deadline.val
  tick : tick.map (·.val) = (senderOf g q history).pacer.scheduled (senderOf g' q' history).pacer
  moved : Moved g q g' q'

/-- **`hpcc::timeout` is `Sender.timeout`**, and the sender stands. `live` is the test that the handler makes before it
(`live_timeout_spec`). -/
theorem timeout_spec {parent : Event} {flow : FlowId} {stop deadline : U64} {tick : Option U64} (stands : Stands hops g q history)
    (live : scalar.hpcc.live_timeout g q parent = ok true)
    (run : scalar.hpcc.timeout g q flow parent.key.time_ns stop = ok (.Ok (deadline, tick), g', q')) :
    Live g q history parent ∧ Stands hops g' q' history ∧ Expires parent.key.time_ns stop g q history deadline tick g' q' := by
  obtain ⟨b, asked, means⟩ := live_timeout_spec g q history parent
  have live : Live g q history parent := means.mp (CardProof.same (asked.symm.trans live))
  have armed : q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val := by
    by_contra no
    have : (senderOf g q history).deadline = none := ite_eq_right no
    rw [Live, this] at live
    cases live.1
  unfold scalar.hpcc.timeout at run
  sum run as due value
  obtain ⟨⟨res, g₂, q₂⟩, decided, run⟩ := ran run
  pass run as found
  cases CardProof.same run
  let q₁ : hpcc.HpccGenerator := { q with next_psn := q.snd_una, rto_deadline_ns := deadline }
  have state : senderOf g q₁ history = { senderOf g q history with
      next := (senderOf g q history).una, deadline := some (parent.key.time_ns.val + (flowOf q).rto) } := by
    simp only [senderOf, q₁, armed, not_false_eq_true, ne_eq, and_self, ite_true, value]
    rfl
  have wait : (senderOf g q history).deadline.isSome := by rw [live.1]; rfl
  obtain ⟨stands', after, timer, settled⟩ := Stands.settled (g₁ := g) (q₁ := q₁) (history := history) (hops := hops) stands.flow
    (by rw [state]; exact (stands.valid.timed (now := parent.key.time_ns.val) (stop := stop.val) wait).paced _)
    (by rw [state]; exact (stands.whole.timed (now := parent.key.time_ns.val) (stop := stop.val) stands.valid).same rfl rfl rfl rfl)
    stands.live decided
  refine ⟨live, stands', ⟨?_, ⟨value, ?_⟩, ?_, ⟨?_, ?_, settled.departure, fun _ idle => ?_⟩⟩⟩
  · rw [after, state]; rfl
  · rw [after, state, value]; rfl
  · rw [timer, state]
  · rw [settled.sender]
  · rw [settled.generator]
  · rw [settled.sender, settled.generator] at idle
    exact absurd armed idle

end HpccProof
