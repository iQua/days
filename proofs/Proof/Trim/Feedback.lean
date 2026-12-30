import Proof.Trim.Reply
import Proof.Selective.Nack
import Proof.Spray.Feedback

/-! The selective sender processes the same ordinal that the receiver
named. Path feedback uses the state before that repair. -/

namespace TrimProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.roce_selective
open SelectiveProof

theorem target_of_header {r : RoceGenerator} {hdr : RoceSelectiveNackHeader} {n : TrimSpec.Nack}
    (told : Says r.pacer.mtu_bytes.val hdr n) : nackOf r hdr = n.target := by
  unfold nackOf
  rw [told.ord, told.psn, told.ce]

/-- This is the shipped sender step for both trim reasons at a pair without
NSCC. It can add only the named repair and does not consume a retry or
complete a stage. For a pair with NSCC the step is `NsccProof.nack_spec`. -/
theorem targeted_repair {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}
    {node : NodeId} {parent : Event} {pkt : PacketDescriptor} {hdr : RoceSelectiveNackHeader} {priority : U8}
    {stop : U64} {full : Bool} {out : scalar.selective.SelectiveFeedbackResult} {n : TrimSpec.Nack}
    {control : Option nscc.NsccSender} (told : Says r.pacer.mtu_bytes.val hdr n) (stands : Stands g r s)
    (run : scalar.selective.feedback_nack g r s none node parent pkt hdr priority stop full =
      ok (.Ok out, g', r', s', control)) :
    let before := selectiveSenderState g r s
    let after := selectiveSenderState g' r' s'
    (TrimSpec.onNack (conf r s) (RoceProof.rate r') parent.key.time_ns.val stop.val n before).map onClock =
      some (after, ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩) ∧
    Stands g' r' s' ∧ out.completed_stage = none ∧
    s'.retry_count = s.retry_count ∧ s'.exhausted = s.exhausted ∧
    after.acked = before.acked ∧
    ∀ x, SelectiveSpec.mem x after.pendingRepairs = true →
      x = n.target.targetOrd ∨ SelectiveSpec.mem x before.pendingRepairs = true := by
  intro before after
  obtain ⟨-, count, _, ready, _, reaction⟩ := nack_spec stands run
  have step := reaction.step
  rw [target_of_header told] at step
  refine ⟨step, ready, reaction.stage, ?_⟩
  change (SelectiveSpec.onNack _ _ _ _ n.target before).map onClock = some (after, _) at step
  rw [clock_nack] at step
  cases applied : SelectiveSpec.applyNack (conf r s) parent.key.time_ns.val n.target before with
  | none => simp [applied] at step
  | some pair =>
    obtain ⟨updated, timers⟩ := pair
    obtain ⟨same, live, _⟩ := applyNack_no_retry applied
    obtain ⟨_, _, acked, _, one⟩ := applyNack_one applied
    simp only [applied, Option.map_some, Option.some.injEq, Prod.mk.injEq] at step
    constructor
    · apply UScalar.eq_of_val_eq
      change after.retryCount = before.retryCount
      rw [← step.1]
      exact same
    · change after.exhausted = before.exhausted ∧ _
      rw [← step.1]
      exact ⟨live, acked, one⟩

open SprayProof SpraySpec

/-- The entropy FIFO is penalized only when `blames_path` and the
packet's saved entropy agree. For a last-hop cut without CE or a stale
reply, the operation is the identity. -/
theorem path_feedback {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}
    {hdr : RoceSelectiveNackHeader} {n : TrimSpec.Nack} {E : Nat} {fb : spray.SprayFeedbackState}
    {q : List FifoEntry} (hold now : U64) (ev : U32) (choice : n.choice = some ev.val)
    (told : Says r.pacer.mtu_bytes.val hdr n) (mtu : r.pacer.mtu_bytes.val ≠ 0)
    (words : 0 < s.acked.length ∧ s.acked.length ≤ 510)
    (fifo : ConcreteFifoInv E fb q) (mono : ∀ e ∈ q, e.untilNs ≤ now.val + hold.val) :
    let before := selectiveSenderState g r s
    let state : FeedbackState := { sendOrdinal := 0, cursor := fb.cursor.val, blockedUntil := fifoLookup q }
    let result := TrimSpec.onPathFeedback E hold.val now.val before n state
    ∃ b, trim.blames_path r.pacer.mtu_bytes s hdr = ok b ∧
      if b then
        match result with
        | none => spray.feedback_penalize fb hold now ev = ok (false, fb)
        | some updated => ∃ fb' q', spray.feedback_penalize fb hold now ev = ok (true, fb') ∧
            fb'.cursor = fb.cursor ∧ ConcreteFifoInv E fb' q' ∧
            (∀ x, fifoLookup q' x = updated.blockedUntil x) ∧
            (∀ e ∈ q', e.untilNs ≤ now.val + hold.val)
      else result = some state := by
  obtain ⟨b, call, spec⟩ := blames_refines g r s hdr n told mtu words
  refine ⟨b, call, ?_⟩
  cases b
  · simp [TrimSpec.onPathFeedback, spec]
  · have law := feedback_penalize_refines fifo hold now ev mono
    simp only [TrimSpec.onPathFeedback, spec, choice, ite_true] at *
    cases result : SpraySpec.onMarkedFeedback E hold.val now.val ev.val
        { sendOrdinal := 0, cursor := fb.cursor.val, blockedUntil := fifoLookup q } <;>
      rw [result] at law <;> exact law

end TrimProof
