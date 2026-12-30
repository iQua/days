import Proof.Roce.Rate
import Proof.Selective.Apply
import Proof.Selective.Send
import Proof.Selective.Settle

/-!
# A sender with selective recovery between two of its steps

`Stands` holds for each such sender in the first state of a run, and every step keeps it.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate Ready)
open CardProof (statusOf pacerOf Kept)
open LeanGuard.Days (Turn.Pacer Turn.Pacer.Fits)

/-- The configuration as the checker of the rows reads it. The size of an ACK is not in the state of a sender, and no step of a sender
uses it. -/
abbrev conf (r : RoceGenerator) (s : RoceSelectiveSenderState) : Config := selectiveConfig r s minAckSizeBytes

/-- **What holds of a sender with selective recovery between two of its steps.** Its ordinals, sets and timer are in order, its
controller is valid, its status and its tick agree, and the generator has the outstanding bytes of the sender. -/
structure Stands (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop where
  kind : g.kind = .Roce r
  inv : SenderInv g r s
  cursor : CursorLeMin s
  ready : Ready r
  kept : Kept (need (conf r s) (rate r) (selectiveSenderState g r s)) g.next_emission r.pacer_armed
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes

/-- **What a step can change.** All other fields stay as they were: the flow, the token of the timer, the configuration, and the
counters of the feedback. -/
structure Moved (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (g' : FlowGeneratorState)
    (r' : RoceGenerator) (s' : RoceSelectiveSenderState) : Prop where
  sender : r' = { r with
    pacer := { r.pacer with first_pacing_time_ns := r'.pacer.first_pacing_time_ns }
    controller := r'.controller, next_psn := r'.next_psn, snd_una := r'.snd_una
    rto_deadline_ns := r'.rto_deadline_ns, pacer_armed := r'.pacer_armed }
  config : r'.controller.config = r.controller.config
  generator : g' = { g with
    packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := { g.feedback with
      outstanding_bytes := g'.feedback.outstanding_bytes, unacknowledged_bytes := g'.feedback.outstanding_bytes }
    kind := .Roce r' }
  selective : s'.flow = s.flow ∧ s'.reorder_packets = s.reorder_packets ∧ s'.retry_limit = s.retry_limit
  departure : g'.next_emission.departure_time_ns.val =
    (selectiveSenderState g' r' s').pacer.departure g.next_emission.departure_time_ns.val

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}

theorem Moved.same_config (h : Moved g r s g' r' s') (ack : Nat) : selectiveConfig r' s' ack = selectiveConfig r s ack := by
  obtain ⟨-, same, same'⟩ := h.selective
  have pair : senderConfig r' = senderConfig r := by
    rw [h.sender]
    simp [senderConfig, h.config]
  simp only [selectiveConfig, same, same', pair]

theorem Moved.flow (h : Moved g r s g' r' s') : g'.flow = g.flow := by rw [h.generator]
theorem Moved.token (h : Moved g r s g' r' s') : r'.pacing_timer_payload = r.pacing_timer_payload := by rw [h.sender]
theorem Moved.payload (h : Moved g r s g' r' s') : g'.next_emission.payload = g.next_emission.payload := by rw [h.generator]
theorem Moved.arrivals (h : Moved g r s g' r' s') : g'.feedback.arrivals = g.feedback.arrivals := by rw [h.generator]

/-- Neither the pacer nor the time of the last frame is part of what a sender needs. -/
theorem need_of (c : Config) (rate_ : Nat) (x : SelectiveSenderState) (p : LeanGuard.Days.Turn.Pacer) :
    need c rate_ { x with pacer := p } = need c rate_ x := rfl

/-- **Whom the card takes for a waiting sender** (`card::waits`): the ones that wait in the specification. -/
theorem Stands.waits (h : Stands g r s) :
    scalar.card.waits g = ok (decide ((selectiveSenderState g r s).pacer = .waiting)) := by
  unfold scalar.card.waits
  rw [h.kind]
  cases armed : r.pacer_armed <;> cases status : g.next_emission.status <;> cases ended : s.exhausted <;>
    simp [selectiveSenderState, pacerOf, armed, status, ended, CardProof.status_eq, statusOf]

/-- The status that Rust shows is the status of the specification. -/
theorem Stands.status (h : Stands g r s) :
    statusOf g.next_emission.status = SelectiveSpec.status (conf r s) (rate r) (selectiveSenderState g r s) := by
  have shown := h.kept.status
  rw [show decide (need (conf r s) (rate r) (selectiveSenderState g r s) = .exhausted) = s.exhausted by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact need_exhausted h.inv] at shown
  exact shown

theorem need_live {c : Config} {rate_ : Nat} {x : SelectiveSenderState} (more : isComplete c x = false) (up : x.exhausted = false) :
    need c rate_ x = .rest ∨ need c rate_ x = .send := by
  unfold need
  rw [more, up]
  simp only [Bool.false_eq_true, ite_false]
  split <;> simp

/-- A sender that is not at its end has not finished, and its tick shows in its status. -/
theorem Stands.live (h : Stands g r s) (more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (up : s.exhausted = false) :
    g.next_emission.status ≠ .Finished ∧ (r.pacer_armed = true → g.next_emission.status = .Scheduled) :=
  h.kept.live (need_live (decide_eq_false (Nat.not_le.mpr more)) up)

/-- **A sender that waits has a packet to send**, and its window is open. So the card can always serve it. -/
theorem Stands.can_send (h : Stands g r s) (waits : (selectiveSenderState g r s).pacer = .waiting) :
    need (conf r s) (rate r) (selectiveSenderState g r s) = .send := by
  have fits := h.kept.fits
  simp only [selectiveSenderState] at waits
  generalize need (conf r s) (rate r) (selectiveSenderState g r s) = n at fits
  cases armed : r.pacer_armed <;> cases status : g.next_emission.status <;> cases ended : s.exhausted <;> cases n <;>
    simp_all [pacerOf, LeanGuard.Days.Turn.Pacer.Fits]

theorem send_live {c : Config} {rate_ : Nat} {x : SelectiveSenderState} (h : need c rate_ x = .send) :
    isComplete c x = false ∧ x.exhausted = false ∧ selectiveWindowBound c rate_ x = false := by
  unfold need at h
  split at h
  · cases h
  rename_i more
  split at h
  · cases h
  rename_i up
  split at h
  · cases h
  rename_i free
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at free
  exact ⟨Bool.eq_false_iff.mpr more, Bool.eq_false_iff.mpr up, free.2⟩

/-- The end of each step: `selective::settle` on a generator and a sender that the step has changed. `was`: the sender had given up
before the step. The pair has no NSCC. -/
theorem Stands.settled {g₁ : FlowGeneratorState} {r₁ : RoceGenerator} {was : Bool} (inv : SenderInv g₁ r₁ s) (cursor : CursorLeMin s)
    (ready : Ready r₁) {by_ stop : U64} {tick : Option U64} {control : Option nscc.NsccSender} (sticks : was = true → s.exhausted = true)
    (live : s.una_ord.val < totalPackets r₁.pacer.mtu_bytes.val r₁.pacer.total_bytes.val → s.exhausted = false →
      g₁.next_emission.status ≠ .Finished ∧ (r₁.pacer_armed = true → g₁.next_emission.status = .Scheduled))
    (run : scalar.selective.settle g₁ r₁ s none by_ stop = ok (.Ok tick, g', r', control)) :
    let before := { selectiveSenderState g₁ r₁ s with pacer := pacerOf was g₁.next_emission r₁.pacer_armed }
    control = none ∧ Stands g' r' s ∧ selectiveSenderState g' r' s = settle (conf r₁ s) (rate r₁) by_.val stop.val before ∧
      tick.map (·.val) = before.pacer.scheduled (selectiveSenderState g' r' s).pacer ∧ Settled g₁ r₁ s g' r' := by
  intro before
  obtain ⟨rfl, state, kept, timer, settled⟩ := settle_spec minAckSizeBytes inv sticks live run
  have cfg : conf r' s = conf r₁ s := by rw [settled.sender]; rfl
  have ctrl : r'.controller = r₁.controller := by rw [settled.sender]
  have una : r'.snd_una = r₁.snd_una := by rw [settled.sender]
  refine ⟨rfl, ⟨by rw [settled.generator], ?_, cursor, ?_, ?_, ?_, by rw [settled.generator]⟩, state, timer, settled⟩
  · rw [settled.sender, settled.generator]
    exact facts_iff.mpr {inv.facts with}
  · exact ready.follows (by rw [settled.sender]; rfl) ctrl rfl ready.alpha ready.dormant ready.fixed
  · rw [state, cfg, show rate r' = rate r₁ by simp only [rate, ctrl]]
    exact kept
  · rw [settled.outstanding, una, show g'.bytes_emitted = g₁.bytes_emitted by rw [settled.generator]]

end SelectiveProof
