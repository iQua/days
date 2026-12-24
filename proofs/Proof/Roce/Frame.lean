import Proof.Roce.Tick
import Proof.Time.Link

/-!
# The frame of a sender with Go-back-N

`host::pair::go_back_n_frame` runs when the card has chosen a sender. It is `onFrame` of the specification: one packet leaves, and
the sender looks at its next turn, with the end of this frame as the present.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

/-- A frame that is not empty leaves later than it starts. -/
theorem time_pos {bytes rate : Nat} (some_ : 0 < bytes) (link : 0 < rate) : 0 < DaysExecutor.serializationTimeNs bytes rate := by
  unfold DaysExecutor.serializationTimeNs DaysExecutor.ceilDiv
  have whole := Nat.div_add_mod (8 * bytes * 1000000000) rate
  split
  · rename_i even
    rw [even] at whole
    rcases Nat.eq_zero_or_pos (8 * bytes * 1000000000 / rate) with none_ | more
    · rw [none_] at whole; omega
    · exact more
  · exact Nat.succ_pos _

/-- `host::pair::end_ns`: when a frame of `bytes` has left. -/
theorem end_ns_spec {link : LinkDescriptor} {now bytes end_ : U64} (run : scalar.host.pair.end_ns link now bytes = ok (.Ok end_)) :
    end_.val = now.val + DaysExecutor.serializationTimeNs bytes.val link.rate_bps.val := by
  unfold scalar.host.pair.end_ns at run
  obtain ⟨res, arrives, run⟩ := ran run
  have both := CardProof.passed run
  clear run
  rcases both with ⟨arrival, rfl, run⟩ | ⟨e, rfl, run⟩
  · obtain ⟨departure, sub, value, _⟩ := TimeProof.departure_refines link now bytes arrival arrives
    simp only [lift, bind_ok, sub, core.option.Option.ok_or] at run
    cases CardProof.same run
    exact value
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      scalar.ExecutionError.Insts.CoreConvertFromTimeError.from] at run

/-- **What a frame does.** `end_` is when it has left the card, and `packet` is the packet with its new identity. -/
structure Frames (context : scalar.host.pair.Context) (link : LinkDescriptor) (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (frame : scalar.host.pair.Frame) (g' : FlowGeneratorState) (r' : RoceGenerator) (next' sourced' : U64)
    (rows : scalar.host.RoceRows) (end_ : U64) (packet : roce.RoceEmission) : Prop where
  controller : Advanced context.parent context.flow context.full false r.controller r'.controller rows.controller
  leaves : end_.val = context.parent.key.time_ns.val + DaysExecutor.serializationTimeNs packet.bytes.val link.rate_bps.val
  step : (senderState g' r', emission packet) = onFrame (senderConfig r) (rate r') context.parent.key.time_ns.val end_.val
    context.stop_time_ns.val (senderState g r)
  data : frame.data = ⟨packet.payload, context.flow, packet.bytes, false,
    .RoceData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission⟩⟩
  fresh : freshPayload context.node context.node_count next sourced packet.payload next' sourced'
  tick : frame.tick_ns.map (·.val) = (senderState g' r').pacer.due
  timer : frame.timer_ns.map (·.val) = sendTimer (senderConfig r) (senderState g r) context.parent.key.time_ns.val
  moved : Moved g r g' r'
  row : Rowed context.full rows.sender fun x => Shows x context.parent.key context.node context.flow .Frame context.class
    g r g' r' none (some packet) (some end_)

/-- **`go_back_n_frame` is `onFrame`**, and the sender stands. `chosen`: the card chooses only a sender that waits
(`CardProof.choose_spec`). -/
theorem frame_spec {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' : U64}
    {rows rows' : scalar.host.RoceRows} {frame : scalar.host.pair.Frame} (stands : Stands g r)
    (chosen : (senderState g r).pacer = .waiting)
    (run : scalar.host.pair.go_back_n_frame context g r next sourced link rows = ok (.Ok frame, g', r', next', sourced', rows')) :
    Stands g' r' ∧ ∃ end_ packet, Frames context link g r next sourced frame g' r' next' sourced' rows' end_ packet := by
  unfold scalar.host.pair.go_back_n_frame scalar.card.release at run
  obtain ⟨before, seen, run⟩ := ran run
  obtain ⟨⟨res, g₁, r₁, n₁, s₁⟩, built, run⟩ := ran run
  pass run as both
  obtain ⟨packet, timer⟩ := both
  simp only [bind_ok] at run
  obtain ⟨⟨row, d⟩, phase, run⟩ := ran run
  obtain ⟨res, ends, run⟩ := ran run
  pass run as end_
  obtain ⟨⟨res, g₂, r₂⟩, decided, run⟩ := ran run
  pass run as found
  obtain ⟨line, written, run⟩ := ran run
  simp only [scalar.qp.data, bind_ok] at run
  cases CardProof.same run
  have order := stands.order
  obtain ⟨_, left, _⟩ := send_live (stands.can_send chosen)
  obtain ⟨sent, made, starts, fresh, changed⟩ := emit_spec order.mtu order.una left built
  have cfg₁ : senderConfig r₁ = senderConfig r := by rw [changed.sender]; rfl
  have ctrl₁ : r₁.controller = r.controller := by rw [changed.sender]
  have ready₁ : Ready r₁ := stands.ready.follows cfg₁ ctrl₁ rfl stands.ready.alpha stands.ready.dormant stands.ready.fixed
  have advanced := phase_one_spec ready₁ phase
  obtain ⟨state, cfg, pace, live⟩ := released g₁ r₁ d advanced.config
  have ready : Ready { r₁ with controller := d, pacer_armed := false } := ready₁.advance advanced cfg rfl
  obtain ⟨stands', after, tick, settled⟩ := Stands.settled (by rw [state, cfg, sent, cfg₁]; exact order.sent left) ready
    (fun _ => live) decided
  have same : r'.controller = d := by rw [settled.sender]
  refine ⟨stands', end_, packet, ⟨?_, end_ns_spec ends, ?_, rfl, fresh, ?_, starts, ⟨?_, ?_, ?_, ?_, fun q => ?_⟩, record_spec seen written⟩⟩
  · rw [same, ← ctrl₁]; exact advanced
  · rw [after, state, sent, cfg, cfg₁, pace, made, rate, same]; rfl
  · rw [tick, state]; rfl
  · rw [settled.sender, changed.sender]
  · rw [same, advanced.config, ctrl₁]
  · rw [settled.generator, changed.generator]
  · rw [settled.departure, changed.generator]
  · have q := changed.quiet q
    rw [settled.sender, settled.generator]
    exact q

end RoceProof
