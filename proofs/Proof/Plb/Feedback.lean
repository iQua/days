import Proof.Swift.Plb

/-!
# Swift feedback followed by the optional PLB step

The reply that advances Swift also defines the sample used by PLB. The
combined step preserves Swift's timer changes and completion flag.
-/

namespace PlbProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open SwiftProof

def follow (c : plb.PlbConfig) (s : plb.PlbState) : Option plb.AckEvent → Result (plb.PlbState × Bool)
  | none => ok (s, false)
  | some e => plb.compute_plb c s e

/-- Compose the extracted sender, event selection and counter update, including
the resource NACK, stale and final cases in which there is no PLB event. -/
theorem feedback_refines {node : NodeId} {ev : Event} {packet : PacketDescriptor}
    {kind : swift.SwiftFeedbackKind} {header : SwiftAckHeader} {stop : U64} {full : Bool}
    {table : swift.SwiftScaleTable} {out : scalar.swift.FeedbackOut}
    {g g' : FlowGeneratorState} {q q' : SwiftGenerator} (c : plb.PlbConfig) (s : plb.PlbState)
    (stands : Stands g q) (right : ScaleTableMatches q table)
    (run : scalar.swift.feedback node ev packet kind header stop full table g q = ok (.Ok out, g', q'))
    (valid : (stateOf s).valid (configOf c) = true) (room : s.moves.val + 1 < 2 ^ 64) :
    ∃ event next moved completed,
      swift.plb_event q q' table kind header = ok event ∧ follow c s event = ok (next, moved) ∧
      PlbSpec.onFeedback (senderConfigOf q) (configOf c) ⟨senderOf g q, stateOf s⟩
          stop.val ev.key.time_ns.val (feedbackHeaderOf kind header) =
        .ok ⟨⟨senderOf g' q', stateOf next⟩,
          ⟨senderOf g' q', out.superseded_rto_ns.map (·.val), out.new_rto_ns.map (·.val), completed⟩, moved⟩ := by
  obtain ⟨_, reply⟩ := feedback_spec stands right run
  obtain ⟨done, step⟩ := reply.state
  obtain ⟨event, selected, view⟩ :=
    plb_event_refines g g' q q' table kind header stands.bounds right (reply_frontier step)
  unfold PlbSpec.onFeedback
  simp only [step, Except.map]
  split at view
  · rename_i take
    cases event with
    | none => contradiction
    | some e =>
      have eventEq := Option.some.inj view
      have window : e.old_window_q16.val ≤ 2 ^ 48 := by
        change (eventOf e).oldWindowQ16 ≤ _
        rw [eventEq]
        exact plb_window_bound g q stands.bounds
      obtain ⟨⟨next, moved⟩, computed, spec⟩ := compute_plb_refines c s e valid window room
      refine ⟨some e, next, moved, done, selected, computed, ?_⟩
      rw [ite_eq_left take, ← eventEq, ← spec]
  · rename_i skip
    have empty := Option.map_eq_none_iff.mp view
    subst event
    refine ⟨none, s, false, done, selected, rfl, ?_⟩
    rw [ite_eq_right skip]

end PlbProof
