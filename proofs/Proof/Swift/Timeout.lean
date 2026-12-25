import Proof.Swift.Tick

/-!
# The timeout of a Swift sender

`swift::timeout` takes the sender back to its first byte that is not acknowledged, and it may cut the window. It is
`SwiftSpec.onTimeout`. Nothing is on its way after it. So no timeout runs until the next packet has left.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran)

variable {g g' : FlowGeneratorState} {q q' : SwiftGenerator}

theorem on_timeout_same : RustSwift.swift.on_timeout = swift.on_timeout := by with_unfolding_all rfl
theorem live_timeout_same : RustSwift.swift.live_timeout = swift.live_timeout := by with_unfolding_all rfl

/-- `swift::live_timeout` -/
theorem live_timeout_spec (g : FlowGeneratorState) (q : SwiftGenerator) (now : U64) :
    swift.live_timeout q now = ok (SwiftSpec.liveTimeout (senderOf g q) now.val) := by
  rw [← live_timeout_same]
  exact live_timeout_refines ..

/-- **What a timeout does.** -/
structure Expires (now stop : U64) (g : FlowGeneratorState) (q : SwiftGenerator) (tick : Option U64) (g' : FlowGeneratorState)
    (q' : SwiftGenerator) : Prop where
  state : SwiftSpec.onTimeout (senderConfigOf q) (senderOf g q) stop.val now.val = .ok (senderOf g' q')
  tick : tick.map (·.val) = (senderOf g q).pacer.scheduled (senderOf g' q').pacer
  moved : Moved g q g' q'
  arrivals : g'.feedback.arrivals = g.feedback.arrivals

/-- What a reply or a timeout leaves as it was: all that a tick needs. -/
theorem Steady.moved {q₁ : SwiftGenerator} (same : Steady q q₁) (settled : Settled g q₁ g' q') : Moved g q g' q' := by
  refine ⟨?_, ?_, settled.departure⟩
  · rw [settled.sender, same]
  · rw [settled.generator]

/-- **`swift::timeout` is `SwiftSpec.onTimeout`**, and the sender stands. A timer that is not at the present deadline is refused, but the
handler does not call the function for it (`live_timeout_spec`). -/
theorem timeout_spec {node : NodeId} {parent : Event} {flow : FlowId} {stop : U64} {tick : Option U64} (stands : Stands g q)
    (run : scalar.swift.timeout node parent flow stop g q = ok (.Ok tick, g', q')) :
    Stands g' q' ∧ Expires parent.key.time_ns stop g q tick g' q' := by
  unfold scalar.swift.timeout at run
  obtain ⟨⟨res, q₁⟩, expired, run⟩ := ran run
  obtain ⟨res', q₁', again, means⟩ := on_timeout_refines q g.bytes_emitted g.packets_emitted
    (CardProof.pacerOf false g.next_emission q.pacer_armed) parent.key.time_ns stands.bounds
  rw [on_timeout_same] at again
  cases CardProof.same (expired.symm.trans again)
  cases res with
  | Err e =>
    obtain ⟨_, _, run⟩ := ran run
    cases CardProof.same run
  | Ok u =>
  split at means
  · rename_i new ok_ spec
    obtain ⟨steady, state, una, bounds⟩ := means
    have armed : q₁.pacer_armed = q.pacer_armed := by rw [steady]
    have cfg : senderConfigOf q₁ = senderConfigOf q := by rw [steady]; rfl
    have view : senderOf g q₁ = new := by rw [← state, senderOf, armed]
    have total : q₁.total_bytes = q.total_bytes := by rw [steady]
    obtain ⟨stands', after, timer, settled⟩ := Stands.settled (g₁ := g) (q₁ := q₁) bounds (by rw [total]; exact stands.sent)
      (fun more => by rw [armed]; exact stands.live (by rw [← una, ← total]; exact more)) run
    refine ⟨stands', ⟨?_, ?_, steady.moved settled, by rw [settled.generator]⟩⟩
    · rw [SwiftSpec.onTimeout]
      change (SwiftSpec.applyTimeout _ (senderStateOf q _ _ _) _).map _ = _
      rw [spec, after, view, cfg]
      rfl
    · rw [timer]
      simp only [senderOf, senderStateOf, armed]
  · rename_i no _; cases no
  · exact means.elim

end SwiftProof
