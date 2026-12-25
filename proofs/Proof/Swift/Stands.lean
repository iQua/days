import Proof.Swift.Settle

/-!
# A Swift sender between two of its steps

`Stands` holds for each Swift sender in the first state of a run, and every step keeps it.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.image
open CardProof (needOf statusOf Kept)

/-- **What holds of a Swift sender between two of its steps**: its windows and positions are in their bounds, its status and its tick
agree, and the generator has its outstanding bytes. -/
structure Stands (g : FlowGeneratorState) (q : SwiftGenerator) : Prop where
  kind : g.kind = .Swift q
  bounds : SenderInv q
  sent : g.bytes_emitted.val ≤ q.total_bytes.val
  kept : Kept (SwiftSpec.need (senderConfigOf q) (senderOf g q)) g.next_emission q.pacer_armed
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - q.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes

/-- **What a step can change.** All other fields stay as they were: the flow, the token of the timer and the configuration. -/
structure Moved (g : FlowGeneratorState) (q : SwiftGenerator) (g' : FlowGeneratorState) (q' : SwiftGenerator) : Prop where
  sender : q' = { q with
    next_psn := q'.next_psn, snd_una := q'.snd_una, rto_ns := q'.rto_ns, rto_deadline_ns := q'.rto_deadline_ns
    smoothed_rtt_ns := q'.smoothed_rtt_ns, smoothed_delay_ns := q'.smoothed_delay_ns
    fcwnd_q16 := q'.fcwnd_q16, ncwnd_q16 := q'.ncwnd_q16, fabric_marker_ns := q'.fabric_marker_ns, nic_marker_ns := q'.nic_marker_ns
    inter_packet_gap_ns := q'.inter_packet_gap_ns, last_send_ns := q'.last_send_ns, retransmit_count := q'.retransmit_count
    ncwnd_direction := q'.ncwnd_direction, has_sample := q'.has_sample, has_sent := q'.has_sent
    in_retransmit := q'.in_retransmit, pacer_armed := q'.pacer_armed }
  generator : g' = { g with
    packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := ⟨g'.feedback.arrivals, g'.feedback.outstanding_bytes, g'.feedback.outstanding_bytes⟩
    kind := .Swift q' }
  departure : g'.next_emission.departure_time_ns.val =
    (senderOf g' q').pacer.departure g.next_emission.departure_time_ns.val

variable {g g' : FlowGeneratorState} {q q' : SwiftGenerator}

theorem Moved.same_config (h : Moved g q g' q') : senderConfigOf q' = senderConfigOf q := by rw [h.sender]; rfl
theorem Moved.flow (h : Moved g q g' q') : g'.flow = g.flow := by rw [h.generator]
theorem Moved.token (h : Moved g q g' q') : q'.pacing_timer_payload = q.pacing_timer_payload := by rw [h.sender]
theorem Moved.payload (h : Moved g q g' q') : g'.next_emission.payload = g.next_emission.payload := by rw [h.generator]
/-- The table of the delay target stays right, because it depends on the configuration alone. -/
theorem Moved.table (h : Moved g q g' q') {table : swift.SwiftScaleTable} (right : ScaleTableMatches q table) :
    ScaleTableMatches q' table := by rw [h.sender]; exact right

/-- **Whom the card takes for a waiting sender** (`card::waits`): the ones that wait in the specification. -/
theorem Stands.waits (h : Stands g q) : scalar.card.waits g = ok (decide ((senderOf g q).pacer = .waiting)) := by
  unfold scalar.card.waits
  rw [h.kind]
  cases armed : q.pacer_armed <;> cases status : g.next_emission.status <;>
    simp [senderOf, senderStateOf, CardProof.pacerOf, armed, status, CardProof.status_eq, statusOf]

/-- The status that Rust shows is the status of the specification. -/
theorem Stands.status (h : Stands g q) :
    statusOf g.next_emission.status = SwiftSpec.status (senderConfigOf q) (senderOf g q) := by
  have shown := h.kept.status
  simp only [never_exhausted, decide_false] at shown
  exact shown

/-- A sender with a packet to send has not finished, and its tick shows in its status. -/
theorem Stands.live (h : Stands g q) (more : q.snd_una.val < q.total_bytes.val) :
    g.next_emission.status ≠ .Finished ∧ (q.pacer_armed = true → g.next_emission.status = .Scheduled) := by
  apply h.kept.live
  simp only [SwiftSpec.need, show (senderConfigOf q).totalBytes = q.total_bytes.val from rfl,
    show (senderOf g q).sndUna = q.snd_una.val from rfl, Nat.not_le.mpr more, ite_false]
  split <;> simp

/-- **A sender that waits has a packet to send**, and its window is open. So the card can always serve it. -/
theorem Stands.can_send (h : Stands g q) (waits : (senderOf g q).pacer = .waiting) :
    SwiftSpec.need (senderConfigOf q) (senderOf g q) = .send := by
  have fits := h.kept.fits
  simp only [senderOf, senderStateOf] at waits
  generalize SwiftSpec.need (senderConfigOf q) (senderOf g q) = n at fits
  cases armed : q.pacer_armed <;> cases status : g.next_emission.status <;> cases n <;>
    simp_all [CardProof.pacerOf, LeanGuard.Days.Turn.Pacer.Fits]

theorem send_live {c : SwiftSpec.SenderConfig} {s : SwiftSpec.SenderState} (h : SwiftSpec.need c s = .send) :
    s.sndUna < c.totalBytes ∧ s.nextPsn < c.totalBytes ∧ SwiftSpec.windowOpen c s = true := by
  unfold SwiftSpec.need at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i a b
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_false'] at b
      exact ⟨by omega, by omega, b.2⟩

/-- The end of each step: `swift::settle` on a generator and a sender that the step has changed. -/
theorem Stands.settled {g₁ : FlowGeneratorState} {q₁ : SwiftGenerator} (bounds : SenderInv q₁)
    (sent : g₁.bytes_emitted.val ≤ q₁.total_bytes.val) {by_ stop : U64} {tick : Option U64}
    (live : q₁.snd_una.val < q₁.total_bytes.val →
      g₁.next_emission.status ≠ .Finished ∧ (q₁.pacer_armed = true → g₁.next_emission.status = .Scheduled))
    (run : scalar.swift.settle g₁ q₁ by_ stop = ok (.Ok tick, g', q')) :
    Stands g' q' ∧ senderOf g' q' = SwiftSpec.settle (senderConfigOf q₁) by_.val stop.val (senderOf g₁ q₁) ∧
      tick.map (·.val) = (senderOf g₁ q₁).pacer.scheduled (senderOf g' q').pacer ∧ Settled g₁ q₁ g' q' := by
  obtain ⟨state, kept, timer, settled⟩ := settle_spec live run
  have cfg : senderConfigOf q' = senderConfigOf q₁ := by rw [settled.sender]; rfl
  have una : q'.snd_una = q₁.snd_una := by rw [settled.sender]
  refine ⟨⟨by rw [settled.generator], by rw [settled.sender]; exact { bounds with }, ?_, ?_, ?_, by rw [settled.generator]⟩,
    state, timer, settled⟩
  · rw [settled.sender, settled.generator]; exact sent
  · rw [state, cfg]; exact kept
  · rw [settled.outstanding, una, show g'.bytes_emitted = g₁.bytes_emitted by rw [settled.generator]]

end SwiftProof
