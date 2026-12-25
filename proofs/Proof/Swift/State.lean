import Proof.Card.Status
import Proof.Swift.Served
import Proof.Swift.Stands
import Proof.Swift.Validate

/-!
# A Swift sender in the first state of a run

The validator accepts an image only if `validate_sender_config`, `validate_sender_state` and `validate_sender_timers` find nothing wrong
with each Swift sender. **`first_stands`**: then `Stands` holds of the sender. **`first_alive`**: something will call it again. Each step
is a step of `SwiftSpec` and keeps that (`SwiftSpec.Alive`).

No Swift sender waits for a stage of a collective: `scalar::stage::opening` has no way to start one, and `validate_sender_timers`
refuses one.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.image

variable {g : FlowGeneratorState} {q : SwiftGenerator} {hops : U32} {stop : U64} {gated : Bool} {token : Option PacketDescriptor}
  {ticks : Usize} {timeouts due : U64}

theorem need_same : RustSwift.swift.need = swift.need := by with_unfolding_all rfl
theorem card_status_same : RustSwift.validate.card.status = validate.card.status := by with_unfolding_all rfl

/-- **What the validator has checked about a Swift sender.** -/
structure Checked (g : FlowGeneratorState) (q : SwiftGenerator) (stop : U64) : Prop where
  config : SwiftSpec.validSenderConfig (senderConfigOf q) stop.val = true
  state : SwiftSpec.validSenderState (senderConfigOf q) (senderOf g q) = true
  bounds : SenderInv q
  sent : g.bytes_emitted.val ≤ q.total_bytes.val
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - q.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes
  token : g.next_emission.payload = q.pacing_timer_payload

theorem state_spec (config : RustSwift.validate.swift.validate_sender_config q hops stop = ok (.Ok ()))
    (state : RustSwift.validate.swift.validate_sender_state g q = ok (.Ok ()))
    (timers : RustSwift.validate.swift.validate_sender_timers g q gated token ticks timeouts due stop = ok (.Ok ())) :
    Checked g q stop := by
  have timed := validate_sender_timers_sound timers
  obtain ⟨valid, bounds, sent, out, ack⟩ := validate_sender_state_sound g q hops stop
    (CardProof.pacerOf false g.next_emission q.pacer_armed) config state fun off => (timed.deadline off).1
  exact ⟨(validate_sender_config_sound q hops stop config).1, valid, bounds, sent, out, ack, timed.payload⟩

/-- **Every Swift sender in the first state of a run stands.** A stopped sender has its next turn after the end of the run. -/
theorem first_stands (kind : g.kind = .Swift q)
    (config : RustSwift.validate.swift.validate_sender_config q hops stop = ok (.Ok ()))
    (state : RustSwift.validate.swift.validate_sender_state g q = ok (.Ok ()))
    (timers : RustSwift.validate.swift.validate_sender_timers g q false token ticks timeouts due stop = ok (.Ok ())) :
    Stands g q ∧ ∀ t, (senderOf g q).pacer = .stopped t → stop.val < t := by
  have checked := state_spec config state timers
  obtain ⟨need, asked, card⟩ := (validate_sender_timers_sound timers).card
  rw [need_same] at asked
  rw [card_status_same] at card
  obtain ⟨m, again, alike, _⟩ := need_refines g q
  obtain rfl : need = m := CardProof.same (asked.symm.trans again)
  obtain ⟨kept, stopped⟩ := CardProof.status_spec card
  rw [alike] at kept
  refine ⟨⟨kind, checked.bounds, checked.sent, kept, checked.outstanding, checked.unacknowledged⟩, fun t at_ => stopped t ?_⟩
  simp only [alike, never_exhausted, decide_false]
  exact at_

/-- **No Swift sender of an accepted image is left without a call.** `later`: a timeout that runs has not been set for 0 ns. It is set for
the time of a packet and the length of the timeout, so only an edited image can break this. -/
theorem first_alive (kind : g.kind = .Swift q)
    (config : RustSwift.validate.swift.validate_sender_config q hops stop = ok (.Ok ()))
    (state : RustSwift.validate.swift.validate_sender_state g q = ok (.Ok ()))
    (timers : RustSwift.validate.swift.validate_sender_timers g q false token ticks timeouts due stop = ok (.Ok ()))
    (later : q.rto_ns.val > 0 ∧ q.snd_una.val < q.next_psn.val → q.rto_deadline_ns.val ≠ 0) :
    SwiftSpec.Alive (senderConfigOf q) stop.val (senderOf g q) := by
  obtain ⟨stands, past⟩ := first_stands kind config state timers
  have checked := state_spec config state timers
  have timed := validate_sender_timers_sound timers
  refine ⟨stands.bounds.una_le_next, fun on => ?_, ⟨fun some_ => ?_, later⟩, past, fun left way => ?_⟩
  · have valid := checked.state
    simp only [SwiftSpec.validSenderState, Bool.and_eq_true, decide_eq_true_eq] at valid
    have both : (senderConfigOf q).minRtoNs = 0 ↔ (senderOf g q).rtoNs = 0 := by tauto
    omega
  · by_contra off
    exact some_ (timed.deadline off).1
  · have idle : (senderOf g q).nextPsn = (senderOf g q).sndUna :=
      Nat.le_antisymm (Nat.le_of_not_lt way) stands.bounds.una_le_next
    have fits := stands.kept.fits
    rw [SwiftSpec.need_send left idle] at fits
    change (senderOf g q).pacer.Fits .send at fits
    cases pacer : (senderOf g q).pacer with
    | armed t => exact .inr (.inl ⟨t, rfl⟩)
    | waiting => exact .inl rfl
    | resting => rw [pacer] at fits; exact absurd rfl fits
    | stopped t => exact .inr (.inr ⟨t, rfl, past t pacer⟩)

end SwiftProof
