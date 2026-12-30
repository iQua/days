import Proof.Roce.Frame
import Proof.Selective.Tick

/-!
# The frame of a sender with selective recovery

`host::pair::selective_frame` runs when the card has chosen a sender. It is `onFrame` of the specification: one packet leaves, a
repair or a new one, and the sender looks at its next turn, with the end of this frame as the present.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate Ready Advanced phase_one_spec emission freshPayload end_ns_spec)
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}

/-- **What a frame does.** `end_` is when it has left the card, and `packet` is the packet with its new identity. -/
structure Frames (context : scalar.host.pair.Context) (link : LinkDescriptor) (g : FlowGeneratorState) (r : RoceGenerator)
    (s : RoceSelectiveSenderState) (next sourced : U64) (frame : scalar.host.pair.Frame) (g' : FlowGeneratorState)
    (r' : RoceGenerator) (s' : RoceSelectiveSenderState) (next' sourced' : U64) (rows : scalar.host.RoceRows) (end_ : U64)
    (packet : RoceEmission) : Prop where
  controller : Advanced context.parent context.flow context.full false r.controller r'.controller rows.controller
  filled : 0 < packet.bytes.val
  leaves : end_.val = context.parent.key.time_ns.val + DaysExecutor.serializationTimeNs packet.bytes.val link.rate_bps.val
  step : onFrame (conf r s) (rate r') context.parent.key.time_ns.val end_.val context.stop_time_ns.val (selectiveSenderState g r s) =
    some (selectiveSenderState g' r' s', emission packet, frame.timer_ns.map (·.val))
  data : frame.data = ⟨packet.payload, context.flow, packet.bytes, false,
    .RoceData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission⟩⟩
  fresh : freshPayload context.node context.node_count next sourced packet.payload next' sourced'
  tick : frame.tick_ns.map (·.val) = (selectiveSenderState g' r' s').pacer.due
  moved : Moved g r s g' r' s'
  row : Rowed context.full rows.sender fun x => Shows x context.parent.key context.node context.flow .Frame context.class
    g r s g' r' s' none none none (some packet) (some end_)

/-- A pair without NSCC has no controller to tell. -/
theorem framed_none (mtu : U64) (packet : RoceEmission) :
    scalar.selective.framed none mtu packet = ok (none, fun _ => none) := rfl

/-- **`selective_frame` is `onFrame`**, and the sender stands. `chosen`: the card chooses only a sender that waits
(`CardProof.choose_spec`). `none_`: the step gets no row of a sender (`host::pair::frame` starts with none). The pair has no NSCC. -/
theorem frame_spec {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' : U64}
    {rows rows' : scalar.host.RoceRows} {frame : scalar.host.pair.Frame} {control : Option nscc.NsccSender} (stands : Stands g r s)
    (chosen : (selectiveSenderState g r s).pacer = .waiting) (none_ : rows.sender = none)
    (run : scalar.host.pair.selective_frame context g r s none next sourced link rows =
      ok (.Ok frame, g', r', s', control, next', sourced', rows')) :
    control = none ∧ Stands g' r' s' ∧ ∃ end_ packet, Frames context link g r s next sourced frame g' r' s' next' sourced' rows' end_ packet := by
  unfold scalar.host.pair.selective_frame scalar.card.release at run
  obtain ⟨before, seen, run⟩ := ran run
  have seen := seen_spec stands seen
  obtain ⟨⟨res, g₁, r₁, s₁, n₁, o₁⟩, built, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as both
  obtain ⟨packet, timer⟩ := both
  simp only [bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨row, d⟩, phase, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨res, ends, run⟩ := ran run
  pass run as end_
  rw [framed_none] at run
  simp only [bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨res, g₂, r₂, k₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  obtain ⟨-, up, window⟩ := send_live (stands.can_send chosen)
  obtain ⟨sent, inv₁, cursor₁, fresh, filled, changed⟩ := emit_spec minAckSizeBytes stands.inv stands.cursor window built
  obtain ⟨⟨_, _, gen₁⟩, ⟨_, _, send₁⟩, ⟨_, _, _, _, _, _, _, sel₁⟩⟩ := changed
  have cfg₁ : conf r₁ s₁ = conf r s := by rw [send₁, sel₁]; rfl
  have ctrl₁ : r₁.controller = r.controller := by rw [send₁]
  have ready₁ : Ready r₁ := stands.ready.follows (by rw [send₁]; rfl) ctrl₁ rfl stands.ready.alpha stands.ready.dormant
    stands.ready.fixed
  have advanced := phase_one_spec ready₁ phase
  obtain ⟨inv, state, cfg, pace, live⟩ := released inv₁ advanced.config
  have ready : Ready { r₁ with controller := d, pacer_armed := false } :=
    ready₁.advance advanced (congrArg (fun c : Config => c.sender) (cfg 0)) rfl
  obtain ⟨-, stands', after, tick, settled⟩ := Stands.settled (was := false) inv cursor₁ ready (by simp) (fun _ _ => live) decided
  have same : r₂.controller = d := by rw [settled.sender]
  have ends' : control = none ∧ frame.timer_ns = timer ∧ frame.tick_ns = found ∧ frame.data = ⟨packet.payload, context.flow, packet.bytes, false,
        .RoceData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission⟩⟩ ∧
      g' = g₂ ∧ r' = r₂ ∧ s' = s₁ ∧ next' = n₁ ∧ sourced' = o₁ ∧ rows'.controller = row ∧
      Rowed context.full rows'.sender fun x => Shows x context.parent.key context.node context.flow .Frame context.class
        g r s g₂ r₂ s₁ none none none (some packet) (some end_) := by
    cases full : context.full <;> simp only [full, Bool.false_eq_true, ite_true, ite_false] at seen
    · subst seen
      simp only [bind_ok, scalar.qp.data] at run
      cases CardProof.same run
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, none_⟩
    · obtain ⟨v, rfl, view⟩ := seen
      simp only [scalar.qp.data] at run
      obtain ⟨o, line, run⟩ := ran run
      simp only [bind_ok] at run
      cases CardProof.same run
      obtain ⟨w, made, line⟩ := ran line
      obtain ⟨m, wrote, line⟩ := ran line
      cases CardProof.same line
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      obtain ⟨x, rfl, shows⟩ := written_spec (row := m) stands' view (by rw [made, bind_ok]; exact wrote)
      exact ⟨x, rfl, shows⟩
  obtain ⟨away, time, tick', data, rfl, rfl, rfl, rfl, rfl, line, shown⟩ := ends'
  refine ⟨away, stands', end_, packet, ⟨?_, filled, end_ns_spec ends, ?_, data, fresh, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, shown⟩⟩
  · rw [same, line, ← ctrl₁]; exact advanced
  · rw [onFrame, sent, Option.map_some, time, after, state, show conf _ s' = conf r₁ s' from cfg _, cfg₁, pace, rate, same]
  · rw [tick', tick, state]; rfl
  · rw [settled.sender, send₁]
  · rw [same, advanced.config, ctrl₁]
  · rw [settled.generator, gen₁]
  · rw [sel₁]; exact ⟨rfl, rfl, rfl⟩
  · rw [settled.departure, gen₁]

end SelectiveProof
