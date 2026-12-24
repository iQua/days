import Proof.Roce.Boundary
import Proof.Roce.Rate
import Proof.Roce.Send

/-!
# A sender between two of its steps

`Stands` holds for each sender with Go-back-N in the first state of a run, and every step keeps it.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open CardProof (needOf statusOf pacerOf Kept)

/-- **What holds of a sender with Go-back-N between two of its steps.** Its positions are in order, its controller is valid, its
status and its tick agree, and the generator has the outstanding bytes of the sender. -/
structure Stands (g : FlowGeneratorState) (r : RoceGenerator) : Prop where
  kind : g.kind = .Roce r
  order : Prefix (senderConfig r) (senderState g r)
  ready : Ready r
  kept : Kept (need (senderConfig r) (rate r) (senderState g r)) g.next_emission r.pacer_armed
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes

/-- **What a step can change.** All other fields stay as they were: the flow, the token of the timer, the configuration, and the
counters of the feedback. -/
structure Moved (g : FlowGeneratorState) (r : RoceGenerator) (g' : FlowGeneratorState) (r' : RoceGenerator) : Prop where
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
  departure : g'.next_emission.departure_time_ns.val =
    (senderState g' r').pacer.departure g.next_emission.departure_time_ns.val
  quiet : Quiet g r → Quiet g' r'

variable {g g' : FlowGeneratorState} {r r' a : RoceGenerator} {d : dcqcn.DcqcnController}

theorem Moved.same_config (h : Moved g r g' r') : senderConfig r' = senderConfig r := by
  rw [h.sender]
  simp [senderConfig, h.config]

theorem Moved.flow (h : Moved g r g' r') : g'.flow = g.flow := by rw [h.generator]
theorem Moved.token (h : Moved g r g' r') : r'.pacing_timer_payload = r.pacing_timer_payload := by rw [h.sender]
theorem Moved.payload (h : Moved g r g' r') : g'.next_emission.payload = g.next_emission.payload := by rw [h.generator]
theorem Moved.arrivals (h : Moved g r g' r') : g'.feedback.arrivals = g.feedback.arrivals := by rw [h.generator]

/-- **Whom the card takes for a waiting sender** (`card::waits`): the ones that wait in the specification. -/
theorem Stands.waits (h : Stands g r) : scalar.card.waits g = ok (decide ((senderState g r).pacer = .waiting)) := by
  unfold scalar.card.waits
  rw [h.kind]
  cases armed : r.pacer_armed <;> cases status : g.next_emission.status <;>
    simp [senderState, pacerOf, armed, status, CardProof.status_eq, statusOf]

/-- A sender with a frame to send has not finished, and its tick shows in its status. -/
theorem Stands.live (h : Stands g r) (more : r.snd_una.val < r.pacer.total_bytes.val) :
    g.next_emission.status ≠ .Finished ∧ (r.pacer_armed = true → g.next_emission.status = .Scheduled) := by
  apply h.kept.live
  simp only [need, show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
    show (senderState g r).sndUna = r.snd_una.val from rfl, Nat.not_le.mpr more, ite_false]
  split <;> simp

/-- **A sender that waits has a frame to send**, and its window is open. So the card can always serve it. -/
theorem Stands.can_send (h : Stands g r) (waits : (senderState g r).pacer = .waiting) :
    need (senderConfig r) (rate r) (senderState g r) = .send := by
  have fits := h.kept.fits
  simp only [senderState] at waits
  generalize need (senderConfig r) (rate r) (senderState g r) = n at fits
  cases armed : r.pacer_armed <;> cases status : g.next_emission.status <;> cases n <;>
    simp_all [pacerOf, Turn.Pacer.Fits]

theorem send_live {c : SenderConfig} {rate : Nat} {s : SenderState} (h : need c rate s = .send) :
    s.sndUna < c.totalBytes ∧ s.nextPsn < c.totalBytes ∧ windowBound c rate s = false := by
  unfold need at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i a b
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at b
      exact ⟨by omega, by omega, b.2⟩

/-- The end of each step: `qp::settle` on a generator and a sender that the step has changed. -/
theorem Stands.settled {g₁ : FlowGeneratorState} {r₁ : RoceGenerator}
    (order : Prefix (senderConfig r₁) (senderState g₁ r₁)) (ready : Ready r₁)
    {by_ stop : U64} {tick : Option U64}
    (live : r₁.snd_una.val < r₁.pacer.total_bytes.val →
      g₁.next_emission.status ≠ .Finished ∧ (r₁.pacer_armed = true → g₁.next_emission.status = .Scheduled))
    (run : scalar.qp.settle g₁ r₁ by_ stop = ok (.Ok tick, g', r')) :
    Stands g' r' ∧ senderState g' r' = settle (senderConfig r₁) (rate r₁) by_.val stop.val (senderState g₁ r₁) ∧
      tick.map (·.val) = (senderState g₁ r₁).pacer.scheduled (senderState g' r').pacer ∧ Settled g₁ r₁ g' r' := by
  obtain ⟨state, kept, timer, settled⟩ := settle_spec ready.scaled live run
  have cfg : senderConfig r' = senderConfig r₁ := by rw [settled.sender]; rfl
  have ctrl : r'.controller = r₁.controller := by rw [settled.sender]
  have una : r'.snd_una = r₁.snd_una := by rw [settled.sender]
  refine ⟨⟨by rw [settled.generator], ?_, ?_, ?_, ?_, by rw [settled.generator]⟩, state, timer, settled⟩
  · rw [state, cfg]; exact order.settled
  · exact ready.follows cfg ctrl rfl ready.alpha ready.dormant ready.fixed
  · rw [state, cfg, show rate r' = rate r₁ by simp only [rate, ctrl]]
    exact kept
  · rw [settled.outstanding, una, show g'.bytes_emitted = g₁.bytes_emitted by rw [settled.generator]]

end RoceProof
