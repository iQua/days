import Proof.Roce.Late
import Proof.Roce.Peer

/-! The reply path supplies all inputs of the common PFC response.
The peer bound follows from packet validation, including stale replies. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (expected)

theorem admitted_ack {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceReceiverState}
    {p : PacketDescriptor} {h : RoceAckHeader}
    (peer : peerOk g r s)
    (input : p.kind = .RoceAck h ∨ p.kind = .RoceNack h)
    (packet : packetOk p g r (some (s.expected_psn, s.ack_size_bytes))) :
    h.acknowledgment.val ≤ g.bytes_emitted.val ∧
      boundary (senderConfig r) h.acknowledgment.val = true := by
  have upper : s.expected_psn.val ≤ g.bytes_emitted.val :=
    of_decide_eq_true ((Bool.and_eq_true_iff.mp peer.1).2)
  rcases input with kind | kind <;>
    simp [packetOk, kind, RoceSpec.replyAllowed, RoceSpec.aligned, senderConfig, boundary]
      at packet ⊢ <;> grind

theorem feedback_stages (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64) (d : DcqcnController)
    (floor : floorOk g r) (maximum : variableOk r)
    (bound : h.acknowledgment.val ≤ g.bytes_emitted.val)
    (fits : feedbackFits g r h nack now) (fixed : d.config = r.controller.config)
    (update : frontier r h < r.pacer.total_bytes.val → EchoUpdate r d (feed r h)) :
    ∃ j a t u b k, BeforeEcho g r p h nack now stop j a t ∧
      retest j a t d (feed r h) now stop = ok (k, u, b) ∧ Reacted g r h nack now stop d u b k := by
  by_cases fresh : freshAck (senderState g r) h.acknowledgment.val nack
  · exact fresh_refines g r p h nack now stop d floor maximum bound fresh fits fixed update
  · obtain ⟨u, b, k, stage⟩ := stale_refines g r p h nack now stop d floor bound fresh fixed
    exact ⟨g, r, none, u, b, k, stage⟩

variable {g j : FlowGeneratorState} {r a : RoceGenerator} {parent : Event}
  {n stop : U64} {h : RoceAckHeader} {nack : Bool} {c d : DcqcnController} {t : Option U64}

theorem feedback_response
    (result : Reacted (note g n) (controlled r c) h nack parent.key.time_ns stop d j a t)
    (same : c.config = r.controller.config)
    (maximum : variableOk r) (ho : r.snd_una.val ≤ g.bytes_emitted.val)
    (bound : h.acknowledgment.val ≤ g.bytes_emitted.val) :
    Response parent (some (nack, h)) g j r a (clockAnswer g r h nack parent.key.time_ns stop) := by
  have cfg := result.config.trans (same_config r c same)
  let answer := expected parent (some (nack, h)) g r a
    (clockAnswer g r h nack parent.key.time_ns stop)
  have view : responseView j a = answer.1 := by
    rw [result.view, intended, same_config r c same]
    unfold answer expected
    rw [result.control]
    rfl
  have floor : a.window_parked = answer.2 := by
    rw [result.floor.1, waiting_view, view, cfg]
    change (r.window_parked && (_ == _ && decide (_ < _))) =
      ((PfcControl.HostRole.floor g r).isSome && (_ == _) && decide (_ < _))
    cases hw : r.window_parked <;> simp [answer, expected, PfcControl.HostRole.interpretation,
      PfcControl.HostRole.Response.outcome, PfcControl.HostRole.floor, hw]
  have frame : writes g j := by unfold writes; rw [result.frame]; rfl
  refine ⟨transport_of_view frame cfg view floor, ?_, ?_, view, cfg, result.token⟩
  · rw [result.una, result.frame]
    exact max_le ho bound
  · intro var
    have vw : a.variable_window = r.variable_window := congrArg SenderConfig.variableWindow cfg
    have mx : a.controller.config.maximum_rate_bps.val = r.controller.config.maximum_rate_bps.val :=
      congrArg SenderConfig.maximumRateBps cfg
    rw [mx]
    exact maximum (vw.symm.trans var)

theorem reply_effects
    (result : Reacted (note g n) (controlled r c) h nack parent.key.time_ns stop d j a t)
    (same : c.config = r.controller.config)
    (fits : ackFits g r h.acknowledgment nack parent.key.time_ns) :
    let timers := changes g r h.acknowledgment nack parent.key.time_ns t
    let output := intended g r h nack parent.key.time_ns stop d
    delta timers = RoceSpec.replace (senderConfig r) (senderState g r)
      h.acknowledgment.val parent.key.time_ns.val nack ∧
    RoceSpec.consistentStop stop.val (clockAnswer g r h nack parent.key.time_ns stop) output ∧
    (∀ (seq : U64) (children : Children),
      qp.timers parent.target parent a.pacing_timer_payload timers.tick_ns timers.timer_ns seq
          children =
        emitAll parent parent.target r.pacing_timer_payload seq children (RoceSpec.children
          (output.stopQuery.filter (· ≤ stop.val))
          (RoceSpec.replace (senderConfig r) (senderState g r)
            h.acknowledgment.val parent.key.time_ns.val nack).install)) := by
  intro timers output
  have diff := changes_refine g r h.acknowledgment nack parent.key.time_ns t fits
  have out : intended (note g n) (controlled r c) h nack parent.key.time_ns stop d = output := by
    rw [intended, same_config r c same]
    rfl
  have hc := result.stopQuery
  have ht := result.timer
  rw [out] at hc ht
  refine ⟨diff, hc, ?_⟩
  intro seq children
  rw [timers_refines, result.token, ← diff, ← ht]
  rfl

end RoceProof
