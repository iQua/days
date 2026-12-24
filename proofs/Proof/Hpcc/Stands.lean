import Proof.Hpcc.Settle

/-!
# An HPCC sender between two of its steps

`Stands` holds for each HPCC sender in the first state of a run, and every step keeps it.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.image
open HpccSpec (Flow Sender)
open CardProof (needOf statusOf Kept)

/-- **What holds of an HPCC sender between two of its steps**, if its flow crosses `hops` switches: the sender of the specification is
valid, its status and its tick agree, and the generator has its outstanding bytes. -/
structure Stands (hops : Nat) (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) : Prop where
  kind : g.kind = .Hpcc q
  flow : (flowOf q).Valid
  valid : (senderOf g q history).Valid (flowOf q) hops
  whole : (senderOf g q history).Whole (flowOf q)
  kept : Kept ((senderOf g q history).need (flowOf q)) g.next_emission q.pacer_armed
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - q.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes

/-- **What a step can change.** All other fields stay as they were: the flow, the token of the timer, the configuration, and the
counters of the feedback. -/
structure Moved (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (g' : FlowGeneratorState) (q' : hpcc.HpccGenerator) : Prop where
  sender : q' = { q with
    pacer := { q.pacer with first_pacing_time_ns := q'.pacer.first_pacing_time_ns }
    window_bytes := q'.window_bytes, reference_window_bytes := q'.reference_window_bytes, current_rate_bps := q'.current_rate_bps
    last_update_seq := q'.last_update_seq, smoothed_u_q32 := q'.smoothed_u_q32, inc_stage := q'.inc_stage
    next_psn := q'.next_psn, snd_una := q'.snd_una, rto_deadline_ns := q'.rto_deadline_ns, pacer_armed := q'.pacer_armed }
  generator : g' = { g with
    packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := { g.feedback with
      outstanding_bytes := g'.feedback.outstanding_bytes, unacknowledged_bytes := g'.feedback.outstanding_bytes }
    kind := .Hpcc q' }
  departure : g'.next_emission.departure_time_ns.val =
    (senderOf g' q' []).pacer.departure g.next_emission.departure_time_ns.val
  quiet : Quiet g q → Quiet g' q'

variable {hops : Nat} {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

theorem Moved.same_flow (h : Moved g q g' q') : flowOf q' = flowOf q := by rw [h.sender]; rfl
theorem Moved.flow (h : Moved g q g' q') : g'.flow = g.flow := by rw [h.generator]
theorem Moved.token (h : Moved g q g' q') : q'.pacing_timer_payload = q.pacing_timer_payload := by rw [h.sender]
theorem Moved.payload (h : Moved g q g' q') : g'.next_emission.payload = g.next_emission.payload := by rw [h.generator]
theorem Moved.arrivals (h : Moved g q g' q') : g'.feedback.arrivals = g.feedback.arrivals := by rw [h.generator]

/-- **Whom the card takes for a waiting sender** (`card::waits`): the ones that wait in the specification. -/
theorem Stands.waits (h : Stands hops g q history) :
    scalar.card.waits g = ok (decide ((senderOf g q history).pacer = .waiting)) := by
  unfold scalar.card.waits
  rw [h.kind]
  cases armed : q.pacer_armed <;> cases status : g.next_emission.status <;>
    simp [senderOf, CardProof.pacerOf, armed, status, CardProof.status_eq, statusOf]

/-- The status that Rust shows is the status of the specification. -/
theorem Stands.status (h : Stands hops g q history) : statusOf g.next_emission.status = (senderOf g q history).status (flowOf q) := by
  have shown := h.kept.status
  have calm : (senderOf g q history).need (flowOf q) ≠ .exhausted := by
    unfold Sender.need
    split
    · simp
    · split <;> simp
  simp only [calm, decide_false] at shown
  exact shown

/-- A sender with a packet to send has not finished, and its tick shows in its status. -/
theorem Stands.live (h : Stands hops g q history) (more : q.snd_una.val < q.pacer.total_bytes.val) :
    g.next_emission.status ≠ .Finished ∧ (q.pacer_armed = true → g.next_emission.status = .Scheduled) := by
  apply h.kept.live
  simp only [Sender.need, show (flowOf q).total = q.pacer.total_bytes.val from rfl,
    show (senderOf g q history).una = q.snd_una.val from rfl, Nat.not_le.mpr more, ite_false]
  split <;> simp

/-- **A sender that waits has a packet to send**, and its window is open. So the card can always serve it. -/
theorem Stands.can_send (h : Stands hops g q history) (waits : (senderOf g q history).pacer = .waiting) :
    (senderOf g q history).need (flowOf q) = .send := by
  have fits := h.kept.fits
  simp only [senderOf] at waits
  generalize (senderOf g q history).need (flowOf q) = n at fits
  cases armed : q.pacer_armed <;> cases status : g.next_emission.status <;> cases n <;>
    simp_all [CardProof.pacerOf, LeanGuard.Days.Turn.Pacer.Fits]

theorem send_live {f : Flow} {s : Sender} (h : s.need f = .send) : s.una < f.total ∧ s.next < f.total ∧ s.closed = false := by
  unfold Sender.need at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i a b
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at b
      exact ⟨by omega, by omega, b.2⟩

/-- The end of each step: `hpcc::settle` on a generator and a sender that the step has changed. -/
theorem Stands.settled {g₁ : FlowGeneratorState} {q₁ : hpcc.HpccGenerator} (flow : (flowOf q₁).Valid)
    (valid : (senderOf g₁ q₁ history).Valid (flowOf q₁) hops) (whole : (senderOf g₁ q₁ history).Whole (flowOf q₁))
    {now by_ stop : U64} {tick : Option U64}
    (live : q₁.snd_una.val < q₁.pacer.total_bytes.val →
      g₁.next_emission.status ≠ .Finished ∧ (q₁.pacer_armed = true → g₁.next_emission.status = .Scheduled))
    (run : scalar.hpcc.settle g₁ q₁ now by_ stop = ok (.Ok tick, g', q')) :
    Stands hops g' q' history ∧
      senderOf g' q' history = (senderOf g₁ q₁ history).settle (flowOf q₁) now.val by_.val stop.val ∧
      tick.map (·.val) = (senderOf g₁ q₁ history).pacer.scheduled (senderOf g' q' history).pacer ∧ Settled g₁ q₁ g' q' := by
  obtain ⟨state, kept, timer, settled⟩ := settle_spec (history := history) live run
  have cfg : flowOf q' = flowOf q₁ := by rw [settled.sender]; rfl
  have una : q'.snd_una = q₁.snd_una := by rw [settled.sender]
  refine ⟨⟨by rw [settled.generator], by rw [cfg]; exact flow, ?_, ?_, ?_, ?_, by rw [settled.generator]⟩, state, timer, settled⟩
  · rw [state, cfg]; exact valid.settled
  · rw [state, cfg]; exact whole.settled
  · rw [state, cfg]; exact kept
  · rw [settled.outstanding, una, show g'.bytes_emitted = g₁.bytes_emitted by rw [settled.generator]]

end HpccProof
