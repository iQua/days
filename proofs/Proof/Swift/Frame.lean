import Proof.Swift.Tick
import Proof.Roce.Frame

/-!
# The frame of a Swift sender

`host::pair::frame` runs when the card of the host has chosen the sender. For a Swift sender it is `SwiftSpec.onFrame`: the next packet
leaves, and the sender decides about its next turn as of the end of the packet.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran)
open RoceProof (freshPayload)

variable {g g' : FlowGeneratorState} {q q' : SwiftGenerator}

/-- **What a frame does.** `end_` is when it has left the card. -/
structure Frames (context : scalar.host.pair.Context) (link : LinkDescriptor) (g : FlowGeneratorState) (q : SwiftGenerator)
    (next sourced : U64) (frame : scalar.host.pair.Frame) (g' : FlowGeneratorState) (q' : SwiftGenerator)
    (next' sourced' end_ : U64) (packet : swift.SwiftEmission) : Prop where
  filled : 0 < packet.bytes.val
  leaves : end_.val = context.parent.key.time_ns.val + DaysExecutor.serializationTimeNs packet.bytes.val link.rate_bps.val
  step : SwiftSpec.onFrame (senderConfigOf q) (senderOf g q) context.stop_time_ns.val context.parent.key.time_ns.val end_.val =
    .ok (senderOf g' q', emissionOf packet, frame.timer_ns.map (·.val))
  data : frame.data = ⟨frame.data.id, context.flow, packet.bytes, false,
    .SwiftData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission, false⟩⟩
  fresh : freshPayload context.node context.node_count next sourced frame.data.id next' sourced'
  tick : frame.tick_ns.map (·.val) = (senderOf g' q').pacer.due
  moved : Moved g q g' q'
  arrivals : g'.feedback.arrivals = g.feedback.arrivals

theorem allocate_same : scalar.swift.allocate = scalar.qp.allocate := rfl

/-- **`host::pair::frame` is `SwiftSpec.onFrame`** for a Swift sender, and the sender stands. `chosen`: the card chooses only a sender
that waits (`CardProof.choose_spec`). A timeout that the frame sets replaces none. -/
theorem frame_spec {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' : U64}
    {ends ends' : Option roce_selective.HostSelectiveRoceState × Option SwiftHostReceivers}
    {rows rows' : scalar.host.RoceRows}
    {frame : scalar.host.pair.Frame} (stands : Stands g q) (chosen : (senderOf g q).pacer = .waiting)
    (run : scalar.host.pair.frame context g ends next sourced link rows =
      ok (.Ok frame, g', ends', next', sourced', rows')) :
    ends' = ends ∧ frame.superseded_ns = none ∧ ∃ q' end_ packet, Stands g' q' ∧
      Frames context link g q next sourced frame g' q' next' sourced' end_ packet ∧
      Traced context rows (scalar.swift.sender_row context.parent.key context.node context.flow .Frame q q' (some frame.data.id))
        rows' := by
  unfold scalar.host.pair.frame scalar.card.release at run
  rw [stands.kind] at run
  dsimp only at run
  obtain ⟨⟨res, g₁, q₁, n₁, s₁⟩, built, run⟩ := ran run
  pass run as both
  obtain ⟨data, timer⟩ := both
  simp only [bind_ok] at run
  obtain ⟨res, ends, run⟩ := ran run
  pass run as end_
  obtain ⟨⟨res, g₂, q₂⟩, decided, run⟩ := ran run
  pass run as found
  have last := run
  obtain ⟨_, left, _⟩ := send_live (stands.can_send chosen)
  unfold scalar.swift.frame at built
  obtain ⟨⟨res, q₀, sent, packets⟩, emitted, built⟩ := ran built
  cases res with
  | Err e =>
    obtain ⟨_, _, built⟩ := ran built
    cases CardProof.same built
  | Ok both =>
  obtain ⟨packet, timer₀⟩ := both
  obtain ⟨⟨res, n₀, s₀⟩, taken, built⟩ := ran built
  pass built as id
  rw [scalar.swift.data_packet, bind_ok] at built
  cases CardProof.same built
  obtain ⟨sends, filled, changed⟩ := emit_spec stands.bounds stands.sent left emitted
  rw [allocate_same] at taken
  have fresh := RoceProof.allocated taken
  have cfg₁ : senderConfigOf q₁ = senderConfigOf q := by rw [changed.sender]; rfl
  obtain ⟨stands', after, tick, settled⟩ := Stands.settled
    (g₁ := { g with packets_emitted := packets, bytes_emitted := sent, next_emission := { g.next_emission with status := .Blocked } })
    (q₁ := { q₁ with pacer_armed := false }) { changed.bounds with } changed.sent (by simp) decided
  have does : Frames context link g q next sourced
      ⟨⟨id, context.flow, packet.bytes, false, .SwiftData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission, false⟩⟩,
        timer, none, found⟩ g₂ q₂ n₁ s₁ end_ packet := by
    refine ⟨filled, RoceProof.end_ns_spec ends, ?_, rfl, fresh, tick, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [SwiftSpec.onFrame, sends, after]
      show Except.ok (SwiftSpec.settle _ _ _ _, _, _) = Except.ok (SwiftSpec.settle (senderConfigOf q₁) _ _ _, _, _)
      rw [cfg₁]
      rfl
    · rw [settled.sender, changed.sender]
    · rw [settled.generator]
    · rw [settled.departure]
    · rw [settled.generator]
  split at last
  · rename_i full
    obtain ⟨row, made, last⟩ := ran last
    cases CardProof.same last
    exact ⟨rfl, rfl, q₂, end_, packet, stands', does, by rw [Traced, ite_eq_left full]; exact ⟨row, made, rfl⟩⟩
  · rename_i off
    cases CardProof.same last
    exact ⟨rfl, rfl, q₂, end_, packet, stands', does, by rw [Traced, ite_eq_right off]⟩

end SwiftProof
