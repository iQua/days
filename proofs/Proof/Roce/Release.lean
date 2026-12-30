import Proof.Roce.Schedule

/-!
# A sender whose stage has not started

A collective stage waits for others before it. The validator asks that a sender of such a stage has sent nothing, has a fresh
controller, and has neither a tick nor a deadline. Its status is `Blocked`, although it has a frame to send, and so `Stands`
does not hold of it. The event that starts the stage sets its first tick, and from then on it is a sender that starts at
this time.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open LeanGuard.Days LeanGuard.Days.Roce
open CardProof (needOf statusOf pacerOf Kept)

/-- A sender whose stage has not started: it has sent nothing and has no tick. -/
structure Fresh (g : FlowGeneratorState) (r : RoceGenerator) : Prop where
  packets : g.packets_emitted.val = 0
  bytes : g.bytes_emitted.val = 0
  arrivals : g.feedback.arrivals.val = 0
  next : r.next_psn.val = 0
  una : r.snd_una.val = 0
  deadline : r.rto_deadline_ns.val = 0
  armed : r.pacer_armed = false
  status : g.next_emission.status = .Blocked
  departure : g.next_emission.departure_time_ns.val = 0
  last : r.pacer.first_pacing_time_ns.val = 0
  controller : DcqcnProof.state r.controller = Dcqcn.pristine (DcqcnProof.cfg r.controller.config)

theorem unreleased_refines (g : FlowGeneratorState) (r : RoceGenerator) :
    qp.unreleased g r = ok (.Ok ()) ↔ Fresh g r := by
  obtain ⟨d, hd, config, value⟩ := pristine_refines r.controller.config
  obtain ⟨b, hb, vb⟩ := controller_diff r.controller d
  simp only [qp.unreleased, hd, hb, CardProof.status_ne, bind_ok, rejectL, CardProof.statusOf_inj, ne_eq,
    decide_eq_true_eq, not_not, bne_iff_ne, UScalar.eq_equiv, show (0#u64).val = 0 from rfl, Bool.not_eq_true]
  simp only [vb, value, config, and_true]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · intro h
    exact ⟨h.packets, h.bytes, h.arrivals, h.next, h.una, h.deadline, h.armed, h.status, h.departure, h.last,
      h.controller⟩

/-- **A stage that starts makes its sender the sender of the specification that starts now.** The tables of selective recovery
(`pairs`) play no part here. A pair with NSCC also gets a new controller in them. -/
theorem release_refines {g g' : FlowGeneratorState} {r : RoceGenerator} {host : event.NodeId} {now : U64}
    {pairs pairs' : Option roce_selective.HostSelectiveRoceState} {child : Option scalar.ChildEmission} (kind : g.kind = .Roce r) (checked : StateOk g r) (ready : Ready r) (fresh : Fresh g r)
    (run : scalar.stage.start_roce g pairs host now = ok (child, g', pairs')) :
    ∃ r', g'.kind = .Roce r' ∧ Stands g' r' ∧ senderState g' r' = initialSender now.val ∧
      senderConfig r' = senderConfig r ∧ rate r' = rate r ∧
      child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ := by
  simp only [scalar.stage.start_roce, kind] at run
  obtain ⟨⟨found, back⟩, -, run⟩ := CardProof.ran run
  have run : child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ ∧ g' = { g with
      next_emission := ⟨.Scheduled, now, r.pacing_timer_payload⟩
      kind := .Roce { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } } := by
    simp only [uncurry_apply_pair] at run
    rcases found with _ | ⟨_, _ | _⟩ <;> simp only [uncurry_apply_pair] at run
    · cases CardProof.same run; exact ⟨rfl, rfl⟩
    · cases CardProof.same run; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, run⟩ := CardProof.ran run
      cases CardProof.same run; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := run
  have view : senderState { g with
      next_emission := ⟨.Scheduled, now, r.pacing_timer_payload⟩
      kind := .Roce { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } }
      { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } = initialSender now.val := by
    simp [senderState, initialSender, pacerOf, fresh.packets, fresh.bytes, fresh.next, fresh.una]
  refine ⟨_, rfl, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, view, rfl, rfl, rfl⟩
  · have old := checked.order
    exact ⟨old.mtu, old.una, old.high, old.total, old.left, old.cursor, old.right, old.count⟩
  · exact ready.follows rfl rfl rfl ready.alpha ready.dormant ready.fixed
  · rw [view]
    have more : 0 < (senderConfig r).totalBytes := checked.paced.total
    have some_ : need (senderConfig r) (rate r) (initialSender now.val) = .rest ∨
        need (senderConfig r) (rate r) (initialSender now.val) = .send := by
      simp only [need, initialSender, Nat.not_le.mpr more, ite_false]
      split <;> simp
    change Kept (need (senderConfig r) (rate r) (initialSender now.val)) ⟨.Scheduled, now, r.pacing_timer_payload⟩ true
    rcases some_ with h | h <;> rw [h] <;>
      exact ⟨by simp [pacerOf, statusOf, Turn.Pacer.status], by simp [pacerOf, Turn.Pacer.Fits]⟩
  · exact checked.outstanding
  · exact checked.unacknowledged

end RoceProof
