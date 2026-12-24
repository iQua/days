import Proof.Hpcc.Tick
import Proof.Roce.Frame

/-!
# The frame of an HPCC sender

`host::pair::frame` runs when the card of the host has chosen the sender. For an HPCC sender it is `Sender.frame` of the
specification: the next packet leaves, and the sender decides about its next turn as of the end of the packet.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran)
open HpccSpec (Flow Sender)
open RoceProof (freshPayload)

variable {hops : Nat} {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

/-- **What a frame does.** `end_` is when it has left the card, `packet` is the packet with its new identity, and `wire` its bytes with
the telemetry. -/
structure Frames (context : scalar.host.pair.Context) (link : LinkDescriptor) (g : FlowGeneratorState) (q : hpcc.HpccGenerator)
    (history : List hpcc.HpccHistoryEntry) (next sourced : U64) (frame : scalar.host.pair.Frame) (g' : FlowGeneratorState)
    (q' : hpcc.HpccGenerator) (next' sourced' end_ : U64) (packet : roce.RoceEmission) (wire : U64) : Prop where
  filled : 0 < packet.bytes.val
  leaves : end_.val = context.parent.key.time_ns.val + DaysExecutor.serializationTimeNs wire.val link.rate_bps.val
  step : (senderOf g' q' history, dataOf packet wire) =
    (senderOf g q history).frame (flowOf q) context.parent.key.time_ns.val end_.val context.stop_time_ns.val
  data : ∃ bytes : U32, bytes.val = packet.bytes.val ∧ frame.data = ⟨packet.payload, context.flow, wire, false,
    .HpccData ⟨packet.psn, context.parent.key.time_ns, bytes, packet.retransmission⟩⟩
  fresh : freshPayload context.node context.node_count next sourced packet.payload next' sourced'
  tick : frame.tick_ns.map (·.val) = (senderOf g' q' history).pacer.due
  timer : frame.timer_ns.map (·.val) = sendTimer (flowOf q) (senderOf g q history) context.parent.key.time_ns.val
  moved : Moved g q g' q'

/-- `hpcc::data_packet` -/
theorem data_spec {flow : FlowId} {now wire : U64} {e : roce.RoceEmission} {data : PacketDescriptor}
    (run : scalar.hpcc.data_packet flow now e wire = ok (.Ok data)) : ∃ bytes : U32, bytes.val = e.bytes.val ∧
      data = ⟨e.payload, flow, wire, false, .HpccData ⟨e.psn, now, bytes, e.retransmission⟩⟩ := by
  unfold scalar.hpcc.data_packet at run
  simp only [lift, bind_ok] at run
  split at run
  · cases CardProof.same run
  · rename_i small
    cases CardProof.same run
    refine ⟨_, ?_, rfl⟩
    have small : e.bytes.val ≤ 4294967295 := Nat.le_of_not_lt small
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)

/-- **`host::pair::frame` is `Sender.frame`** for an HPCC sender, and the sender stands. `chosen`: the card chooses only a sender that
waits (`CardProof.choose_spec`). The step writes no row of the trace. -/
theorem frame_spec {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' : U64}
    {selective selective' : Option roce_selective.HostSelectiveRoceState} {rows rows' : scalar.host.RoceRows}
    {frame : scalar.host.pair.Frame} (stands : Stands hops g q history) (chosen : (senderOf g q history).pacer = .waiting)
    (run : scalar.host.pair.frame context g selective next sourced link rows =
      ok (.Ok frame, g', selective', next', sourced', rows')) :
    selective' = selective ∧ rows' = rows ∧ ∃ q' end_ packet wire, Stands hops g' q' history ∧
      Frames context link g q history next sourced frame g' q' next' sourced' end_ packet wire := by
  unfold scalar.host.pair.frame scalar.card.release at run
  rw [stands.kind] at run
  dsimp only at run
  obtain ⟨⟨res, g₁, q₁, n₁, s₁⟩, built, run⟩ := ran run
  pass run as both
  obtain ⟨⟨packet, wire⟩, timer⟩ := both
  obtain ⟨res, made, run⟩ := ran run
  pass run as data
  simp only [bind_ok] at run
  obtain ⟨res, ends, run⟩ := ran run
  pass run as end_
  obtain ⟨⟨res, g₂, q₂⟩, decided, run⟩ := ran run
  pass run as found
  cases CardProof.same run
  obtain ⟨_, left, _⟩ := send_live (stands.can_send chosen)
  obtain ⟨sent, starts, filled, fresh, changed⟩ := emit_spec (history := history) stands.flow.mtu stands.valid.una_next left built
  have cfg₁ : flowOf q₁ = flowOf q := by rw [changed.sender]; rfl
  have state : senderOf { g₁ with next_emission := { g₁.next_emission with status := .Blocked } } { q₁ with pacer_armed := false } history =
      ((senderOf g q history).send (flowOf q) context.parent.key.time_ns.val).1 := by
    rw [← sent]
    simp [senderOf, controlOf, CardProof.pacerOf]
  have cfg₂ : flowOf { q₁ with pacer_armed := false } = flowOf q := cfg₁
  obtain ⟨stands', after, tick, settled⟩ := Stands.settled (history := history) (hops := hops) (by rw [cfg₂]; exact stands.flow)
    (by rw [state, cfg₂]; exact stands.valid.sends stands.flow left)
    (by rw [state, cfg₂]; exact stands.whole.sends stands.flow stands.valid.sent_total left) (by simp) decided
  obtain ⟨bytes, small, what⟩ := data_spec made
  refine ⟨rfl, rfl, q₂, end_, packet, wire, stands', ⟨filled, ?_, ?_, ⟨bytes, small, what⟩, fresh, ?_, starts, ⟨?_, ?_, ?_, fun quiet => ?_⟩⟩⟩
  · have := RoceProof.end_ns_spec ends
    rw [what] at this
    exact this
  · have made : dataOf packet wire = ((senderOf g q history).send (flowOf q) context.parent.key.time_ns.val).2 :=
      congrArg Prod.snd sent
    rw [after, state, cfg₂, Sender.frame, made]
  · rw [tick, state]; rfl
  · rw [settled.sender, changed.sender]
  · rw [settled.generator, changed.generator]
  · rw [settled.departure, changed.generator]
  · have quiet := changed.quiet quiet
    intro idle
    rw [settled.sender]
    rw [settled.sender, settled.generator] at idle
    exact quiet idle

end HpccProof
