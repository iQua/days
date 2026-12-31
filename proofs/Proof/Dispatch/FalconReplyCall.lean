import Proof.Dispatch.FalconReply
import Proof.Dispatch.OnSpec.FalconLabels

/-! # The order of operations in `host_falcon_reply`

First the packet gives up its bitmap. The packet is delivered, the sender
reacts and PLB may use the result. Only then are timers retired, the card
consulted and any newly ready stages started. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm OnSpec
open CardProof (ran)

def LabelledAt (spray : Bool) (n : event.FlowId) (out : scalar.host.falcon.Replied) (x y : Rust) : Prop :=
  if spray then
    match out.outcome.plb with
    | none => y = x
    | some p => scalar.TransitionState.plb_ack x n
        ⟨p.packets_acked, p.smoothed_delay_ns, p.delay_target_ns, p.old_window_q16⟩ = ok (.Ok (), y)
  else y = x

def FalReplyCall (spray : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw)
    (p : image.PacketDescriptor) (k : falcon.FalconReplyKind) (h : image.SwiftAckHeader)
    (blank children : Children) : Prop :=
  ∃ x₀ bitmap z z' out first z₁ z₂ w mid,
    FalconOption x node p x₀ bitmap ∧
    scalar.host.TransitionState.deliver spray x₀ node.id a p .Feedback = ok (.Ok (), z) ∧
    scalar.host.falcon.TransitionState.falcon_replied spray z node a p ⟨k, h, bitmap⟩ blank = ok (.Ok out, z', first) ∧
    LabelledAt spray p.flow out z' z₁ ∧
    scalar.host.TransitionState.supersede z₁ node.id out.token out.superseded_ns = ok z₂ ∧
    scalar.host.TransitionState.ask_card z₂ node a first = ok (.Ok (), w, mid) ∧
    AfterPair spray w y node a p (ending out.outcome.completed out.total_bytes h.t1_ns out.last_bytes) mid children

set_option maxHeartbeats 2000000 in
theorem falcon_reply_call {spray : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {p : image.PacketDescriptor} {k : falcon.FalconReplyKind} {h : image.SwiftAckHeader}
    {blank children : Children}
    (run : scalar.host.falcon.TransitionState.host_falcon_reply spray x node a p (k,h) blank = ok (.Ok (), y, children)) :
    FalReplyCall spray x y node a p k h blank children := by
  unfold scalar.host.falcon.TransitionState.host_falcon_reply at run
  obtain ⟨r, _, run⟩ := ran run
  pass run as flow
  obtain ⟨b, _, run⟩ := ran run
  split at run
  · cases same run
  obtain ⟨bit, carries, run⟩ := ran run
  cases bit
  case' false =>
    have picked := FalconOption.empty (node := node) (x := x) carries
    simp only [Bool.false_eq_true, ite_false] at run
    revert picked
  case' true =>
    simp only [ite_true] at run
    obtain ⟨⟨r, x₀⟩, take, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as row
    obtain ⟨bitmap, bits, run⟩ := ran run
    have picked := FalconOption.took carries take bits
    revert picked
  all_goals
    intro picked
    obtain ⟨⟨r, z⟩, delivered, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as u
    obtain ⟨⟨r, z', first⟩, acted, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as out
    split at run
    case' isTrue on =>
      split at run
      case' h_1 off =>
        have label : LabelledAt spray p.flow out z' z' := by simp only [LabelledAt, on, ite_true, off]
        revert label
      case' h_2 plb ack =>
        obtain ⟨⟨r, z₁⟩, marked, run⟩ := ran run
        try simp only [uncurry_apply_pair] at run
        pass run as u'
        have label : LabelledAt spray p.flow out z' z₁ := by
          simp only [LabelledAt, on, ite_true, ack]
          exact marked
        revert label
    case' isFalse off =>
      have label : LabelledAt spray p.flow out z' z' := by simp only [LabelledAt, off, Bool.false_eq_true, ite_false]
      revert label
  all_goals
    intro label
    obtain ⟨z₂, retired, run⟩ := ran run
    obtain ⟨⟨r, w, mid⟩, asked, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as u''
    refine ⟨_, _, z, z', out, first, _, z₂, w, mid, picked, delivered, acted, label, retired, asked, ?_⟩
    split at run
    · rename_i done
      obtain ⟨initial, causes, run⟩ := ran run
      obtain ⟨⟨r, w₁, final⟩, complete, run⟩ := ran run
      try simp only [uncurry_apply_pair] at run
      pass run as u₃
      rw [ending, ite_eq_left done]
      exact ⟨initial, w₁, final, causes, complete, run⟩
    · rename_i no
      cases same run
      rw [ending, ite_eq_right no]
      exact ⟨rfl, rfl⟩

end DispatchProof.HostArm
