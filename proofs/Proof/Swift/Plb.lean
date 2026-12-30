import Proof.Swift.Reply
import Proof.Plb.Step

/-!
# What Swift supplies to Protective Load Balancing

The accepted reply advances the byte frontier before the event is made.
The new delay includes that reply. Both windows and the target belong to
the sender that received it, before either window changed.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image

private theorem divide_same : RustSwift.swift.div_ceil_u64 = swift.div_ceil_u64 := by with_unfolding_all rfl
private theorem target_same : RustSwift.swift.fabric_delay_target = swift.fabric_delay_target := by with_unfolding_all rfl
private theorem effective_same : RustSwift.swift.effective_cwnd_q16 = swift.effective_cwnd_q16 := by with_unfolding_all rfl

/-- Settling a sender after an accepted reply preserves its new frontier. -/
theorem reply_frontier {c : SwiftSpec.SenderConfig} {s : SwiftSpec.SenderState} {stop now : Nat}
    {header : SwiftSpec.FeedbackHeader} {r : SwiftSpec.FeedbackStepResult}
    (step : SwiftSpec.onFeedback c s stop now header = .ok r) :
    s.sndUna ≤ r.state.sndUna := by
  unfold SwiftSpec.onFeedback at step
  cases h : SwiftSpec.applyFeedback c s now header with
  | error e => rw [h] at step; cases step
  | ok a =>
    rw [h] at step
    cases step
    have front := SwiftSpec.feedback_una h
    exact front

/-- The old effective window of every admitted Swift sender satisfies the
bound used by the Rust PLB arithmetic proof. -/
theorem plb_window_bound (g : FlowGeneratorState) (q : SwiftGenerator) (inv : SenderInv q) :
    SwiftSpec.effectiveCwndQ16 (senderOf g q) ≤ 2 ^ 48 := by
  refine Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans inv.fcwnd_hi ?_)
  have h := inv.max_cwnd_bound
  unfold SwiftSpec.maxCwndPacketsBound at h
  change q.max_cwnd_packets.val * 65536 ≤ 281474976710656
  omega

/-- The event exists exactly for a non-final, non-stale ACK or sequence NACK.
The frontier premise follows from `reply_frontier` for a successful Swift step. -/
theorem plb_event_refines (g g' : FlowGeneratorState) (q q' : SwiftGenerator)
    (table : swift.SwiftScaleTable) (kind : swift.SwiftFeedbackKind) (header : SwiftAckHeader)
    (inv : SenderInv q) (right : ScaleTableMatches q table) (later : q.snd_una.val ≤ q'.snd_una.val) :
    ∃ event, swift.plb_event q q' table kind header = ok event ∧
      event.map PlbProof.eventOf =
        if PlbSpec.runsPlb (senderConfigOf q) (senderOf g q) (feedbackHeaderOf kind header)
        then some (PlbSpec.ackEvent (senderConfigOf q) (senderOf g q) (senderOf g' q'))
        else none := by
  obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := q'.snd_una) (y := q.snd_una) later)
  obtain ⟨n, hn, vn⟩ := div_ceil_u64_refines d q.mtu_bytes
  obtain ⟨t, ht, vt⟩ := fabric_delay_target_refines q table inv.max_cwnd_bound inv.min_cwnd_pos inv.target_sum right
  obtain ⟨w, hw, vw⟩ := effective_cwnd_q16_refines q g.bytes_emitted g.packets_emitted
    (CardProof.pacerOf false g.next_emission q.pacer_armed)
  rw [divide_same] at hn
  rw [target_same] at ht
  rw [effective_same] at hw
  let sample : plb.AckEvent :=
    { packets_acked := n, smoothed_delay_ns := q'.smoothed_delay_ns, delay_target_ns := t, old_window_q16 := w }
  have view : PlbProof.eventOf sample =
      PlbSpec.ackEvent (senderConfigOf q) (senderOf g q) (senderOf g' q') := by
    simp only [PlbProof.eventOf, sample, vn, vd, vt, vw]
    rfl
  let take := PlbSpec.runsPlb (senderConfigOf q) (senderOf g q) (feedbackHeaderOf kind header)
  refine ⟨if take then some sample else none, ?_, ?_⟩
  · have before : (senderOf g q).sndUna = q.snd_una.val := rfl
    have total : (senderConfigOf q).totalBytes = q.total_bytes.val := rfl
    cases kind <;>
      simp [swift.plb_event, take, PlbSpec.runsPlb, feedbackHeaderOf, feedbackKindOf, before, total,
        ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, hd, hn, ht, hw, sample] <;>
      split_ifs <;> first | rfl | omega
  · dsimp only [take]
    split <;> simp only [Option.map_some, Option.map_none, view]

end SwiftProof
