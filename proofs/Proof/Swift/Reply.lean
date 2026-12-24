import Proof.Swift.Served
import Proof.Swift.Timeout

/-!
# The replies to a Swift sender

`scalar::swift::feedback` counts the reply, applies `swift::on_feedback` and decides what the sender does next. It is
`SwiftSpec.onFeedback`.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open CardProof (ran)

variable {g g' : FlowGeneratorState} {q q' : SwiftGenerator}

theorem on_feedback_same : RustSwift.swift.on_feedback = swift.on_feedback := by with_unfolding_all rfl

def rowKind : swift.SwiftFeedbackKind → swift.SwiftTransitionKind
  | .Ack => .Ack
  | .Nack => .Nack
  | .ResourceNack => .ResourceNack

/-- The row that a reply adds to a full trace. `rtt` and `delay` are what the reply has measured, and `level` is the filling of the
receiver that it reports. -/
def replyRow (node : NodeId) (event : Event) (packet : PacketDescriptor) (kind : swift.SwiftFeedbackKind) (before after : SwiftGenerator)
    (rtt delay : Option U64) (level : U8) : mechanism_trace.MechanismTransitionRecord :=
  .Swift
    { key := event.key, node, flow := packet.flow, kind := rowKind kind
      fcwnd_before_q16 := before.fcwnd_q16, fcwnd_after_q16 := after.fcwnd_q16
      ncwnd_before_q16 := before.ncwnd_q16, ncwnd_after_q16 := after.ncwnd_q16
      rtt_ns := rtt, fabric_delay_ns := delay
      smoothed_rtt_ns := after.smoothed_rtt_ns, smoothed_delay_ns := after.smoothed_delay_ns
      inter_packet_gap_ns := after.inter_packet_gap_ns, rx_buffer_level := level
      used_packets := 0#u64, used_bytes := 0#u64, payload := some packet.id }

/-- **What a reply does.** `superseded_rto_ns` is the timeout that it stops, and `new_rto_ns` the one that it starts. -/
structure Replies (node : NodeId) (event : Event) (packet : PacketDescriptor) (kind : swift.SwiftFeedbackKind) (header : SwiftAckHeader)
    (stop : U64) (full : Bool) (g : FlowGeneratorState) (q : SwiftGenerator) (out : scalar.swift.FeedbackOut) (g' : FlowGeneratorState)
    (q' : SwiftGenerator) : Prop where
  /-- A header with a set bit outside its fields is refused. -/
  meta_ : ackMetaValidNat header.meta.val = true
  state : ∃ completed, SwiftSpec.onFeedback (senderConfigOf q) (senderOf g q) stop.val event.key.time_ns.val (feedbackHeaderOf kind header) =
    .ok ⟨senderOf g' q', out.superseded_rto_ns.map (·.val), out.new_rto_ns.map (·.val), completed⟩
  tick : out.tick_ns.map (·.val) = (senderOf g q).pacer.scheduled (senderOf g' q').pacer
  moved : Moved g q g' q'
  arrivals : g'.feedback.arrivals.val = g.feedback.arrivals.val + 1
  row : if full then ∃ rtt delay level, swift.ack_meta_level header.meta = ok level ∧
    out.record = some (replyRow node event packet kind q q' rtt delay level) else out.record = none

/-- `map_err` leaves an error an error. -/
private theorem refused {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {e : E} {c : O} {r : core.result.Result T F}
    (h : core.result.Result.map_err inst (.Err e) c = ok r) : ∃ e', r = .Err e' := by
  unfold core.result.Result.map_err at h
  obtain ⟨e', _, h⟩ := ran h
  exact ⟨e', (CardProof.same h).symm⟩

/-- **`scalar::swift::feedback` is `SwiftSpec.onFeedback`**, and the sender stands. `right`: the host has the table of the delay target that
belongs to the configuration of the sender. -/
theorem feedback_spec {node : NodeId} {event : Event} {packet : PacketDescriptor} {kind : swift.SwiftFeedbackKind}
    {header : SwiftAckHeader} {stop : U64} {full : Bool} {table : swift.SwiftScaleTable} {out : scalar.swift.FeedbackOut}
    (stands : Stands g q) (right : ScaleTableMatches q table)
    (run : scalar.swift.feedback node event packet kind header stop full table g q = ok (.Ok out, g', q')) :
    Stands g' q' ∧ Replies node event packet kind header stop full g q out g' q' := by
  unfold scalar.swift.feedback at run
  sum run as count counted
  have counted : count.val = g.feedback.arrivals.val + 1 := counted
  obtain ⟨⟨res, q₁⟩, reacted, run⟩ := ran run
  have means := on_feedback_refines q g.bytes_emitted g.packets_emitted (CardProof.pacerOf false g.next_emission q.pacer_armed) table kind
    header event.key.time_ns stands.bounds right stands.sent
  rw [on_feedback_same] at means
  split at means
  swap
  · obtain ⟨_, no⟩ := means
    cases CardProof.same (reacted.symm.trans no)
    obtain ⟨_, mapped, run⟩ := ran run
    obtain ⟨e', rfl⟩ := refused mapped
    pass run as nothing
    rename_i no
    cases no
  rename_i valid
  obtain ⟨res', q₁', again, means⟩ := means
  cases CardProof.same (reacted.symm.trans again)
  cases res with
  | Err e =>
    obtain ⟨_, mapped, run⟩ := ran run
    obtain ⟨e', rfl⟩ := refused mapped
    pass run as nothing
    rename_i no
    cases no
  | Ok done =>
  obtain ⟨_, mapped, run⟩ := ran run
  cases CardProof.same mapped
  pass run as same_
  rename_i eq
  cases eq
  obtain ⟨⟨res, g₂, q₂⟩, decided, run⟩ := ran run
  pass run as tick
  split at means
  · rename_i done' new ok_ spec
    cases ok_
    obtain ⟨steady, state, old, fresh, completed, bounds⟩ := means
    have armed : q₁.pacer_armed = q.pacer_armed := by rw [steady]
    have cfg : senderConfigOf q₁ = senderConfigOf q := by rw [steady]; rfl
    have total : q₁.total_bytes = q.total_bytes := by rw [steady]
    let g₁ : FlowGeneratorState := { g with feedback := { g.feedback with arrivals := count } }
    have view : senderOf g₁ q₁ = new.state := by rw [← state, senderOf, armed]
    have later : q.snd_una.val ≤ q₁.snd_una.val := by
      have := SwiftSpec.feedback_una spec
      rw [← state] at this
      exact this
    obtain ⟨stands', after, timer, settled⟩ := Stands.settled (g₁ := g₁) (q₁ := q₁) bounds (by rw [total]; exact stands.sent)
      (fun more => by rw [armed]; exact stands.live (by rw [← total]; omega)) decided
    have spec' : SwiftSpec.onFeedback (senderConfigOf q) (senderOf g q) stop.val event.key.time_ns.val (feedbackHeaderOf kind header) =
        .ok ⟨senderOf g₂ q₂, done.superseded_rto_ns.map (·.val), done.new_rto_ns.map (·.val), done.completed_now⟩ := by
      rw [SwiftSpec.onFeedback]
      change (SwiftSpec.applyFeedback _ (senderStateOf q _ _ _) _ _).map _ = _
      rw [spec, after, view, cfg, old, fresh, completed]
      rfl
    have moved : Moved g q g₂ q₂ := ⟨by rw [settled.sender, steady], by rw [settled.generator], settled.departure⟩
    have arrivals : g₂.feedback.arrivals = count := by rw [settled.generator]
    have tick_ : tick.map (·.val) = (senderOf g q).pacer.scheduled (senderOf g₂ q₂).pacer := by
      rw [timer]
      simp only [senderOf, senderStateOf, armed, g₁]
    split at run
    · rename_i full_
      obtain ⟨kind_, named, run⟩ := ran run
      obtain ⟨level, read, run⟩ := ran run
      cases CardProof.same run
      refine ⟨stands', ⟨valid, ⟨_, spec'⟩, tick_, moved, by rw [arrivals]; exact counted, ?_⟩⟩
      rw [ite_eq_left full_]
      refine ⟨done.rtt_ns, done.fabric_delay_ns, level, read, ?_⟩
      cases kind <;> cases CardProof.same named <;> rfl
    · rename_i off
      cases CardProof.same run
      exact ⟨stands', ⟨valid, ⟨_, spec'⟩, tick_, moved, by rw [arrivals]; exact counted, by rw [ite_eq_right off]⟩⟩
  · rename_i no _; cases no
  · exact means.elim

end SwiftProof
