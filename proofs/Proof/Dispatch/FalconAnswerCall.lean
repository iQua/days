import Proof.Dispatch.FalconReplyCall
import Proof.Dispatch.StageReceive
import Proof.Dispatch.Route

/-! # Falcon replies from data and from the ACK timer

Both branches use the same code for the optional bitmap, the PLB label,
the send and the subsequent check for a new ACK timer. The arrival alone
updates inbound progress and runs any stages that are now ready. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

abbrev Ack := scalar.host.falcon.Answer

def PutBits (x y : Rust) (n : image.NodeDescriptor) (p : event.PayloadId) : Option image.SackReply → Prop
  | none => y = x
  | some row => scalar.sack.TransitionState.put_sack x n p row = ok (.Ok (), y)

def LabelFor (s : Bool) (x : Rust) (ack : Ack) (value : Option U32) : Prop :=
  if s then ∃ b, scalar.TransitionState.has_label x ack.packet.flow = ok b ∧
    value = if b then some ack.label else none
  else value = none

def AnswerCall (s : Bool) (x y : Rust) (n : image.NodeDescriptor) (a : Raw) (blank mid : Children) :
    Option Ack → Prop
  | none => y = x ∧ mid = blank
  | some ack => ∃ w value, PutBits x w n ack.packet.id ack.row ∧ LabelFor s w ack value ∧
      scalar.host.TransitionState.send_reply s w n a ack.packet value ack.ready blank = ok (.Ok (), y, mid)

variable {s : Bool} {x y : Rust} {n : image.NodeDescriptor} {a : Raw} {blank out : Children}
  {p : image.PacketDescriptor} {h : falcon.FalconDataHeader} {flow : event.FlowId}

theorem falcon_answer_call {ack : Option Ack}
    (run : scalar.host.falcon.TransitionState.falcon_answer s x n a ack blank = ok (.Ok (), y, out)) :
    AnswerCall s x y n a blank out ack := by
  unfold scalar.host.falcon.TransitionState.falcon_answer at run
  cases ack with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some ack =>
  dsimp only at run
  rw [AnswerCall]
  cases row : ack.row
  case' none =>
    rw [row] at run
    have put : PutBits x x n ack.packet.id ack.row := by rw [row]; rfl
    rw [row] at put
    revert put
  case' some b =>
    rw [row] at run
    obtain ⟨⟨r, w⟩, wrote, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as u
    have put : PutBits x w n ack.packet.id ack.row := by rw [row]; exact wrote
    rw [row] at put
    revert put
  all_goals
    intro put
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair] at run
      exact ⟨_, none, put, rfl, run⟩
    | true =>
      simp only [ite_true] at run
      obtain ⟨⟨_, value⟩, label, run⟩ := ran run
      obtain ⟨b, has, label⟩ := ran label
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok] at label <;>
        cases same label <;> exact ⟨_, _, put, ⟨_, has, rfl⟩, run⟩

theorem falcon_data_call
    (run : scalar.host.falcon.TransitionState.host_falcon_data s x n a p h blank = ok (.Ok (), y, out)) :
    ∃ f label ack u causes w z mid z' mid',
      flowOf x.image p.flow = some f ∧ n.id = f.target ∧
      scalar.host.TransitionState.echoed_choice s x p.id = ok label ∧
      scalar.host.falcon.TransitionState.falcon_receive x n a p h label noCauses = ok (.Ok ack, u, causes) ∧
      scalar.host.TransitionState.deliver s u n.id a p .Delivered = ok (.Ok (), w) ∧
      AnswerCall s w z n a blank mid ack ∧
      scalar.host.falcon.TransitionState.falcon_ack_timer z n a p.flow mid = ok (.Ok (), z', mid') ∧
      scalar.host.TransitionState.activate_causes s z' n a causes mid' = ok (.Ok (), y, out) := by
  unfold scalar.host.falcon.TransitionState.host_falcon_data at run
  obtain ⟨r, read, run⟩ := ran run
  pass run as f
  obtain ⟨b, target, run⟩ := ran run
  cases b
  case true => cases same run
  obtain ⟨label, echo, run⟩ := ran run
  obtain ⟨initial, empty, run⟩ := ran run
  obtain rfl := no_causes empty
  obtain ⟨⟨r, u, causes⟩, received, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as ack
  obtain ⟨⟨r, w⟩, delivered, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as d
  obtain ⟨⟨r, z, mid⟩, sent, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as v
  obtain ⟨⟨r, z', mid'⟩, timer, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as i
  refine ⟨f, label, ack, u, causes, w, z, mid, z', mid', ?_, (Route.same_node target).symm,
    echo, received, delivered, falcon_answer_call sent, timer, run⟩
  unfold scalar.TransitionState.flow at read
  unfold flowOf; rw [read]; rfl

theorem falcon_held_call
    (run : scalar.host.falcon.TransitionState.host_falcon_ack_due s x n a flow blank = ok (.Ok (), y, out)) :
    ∃ ack w z mid, scalar.host.falcon.TransitionState.falcon_held_ack x n a flow = ok (.Ok ack, w) ∧
      AnswerCall s w z n a blank mid ack ∧
      scalar.host.falcon.TransitionState.falcon_ack_timer z n a flow mid = ok (.Ok (), y, out) := by
  unfold scalar.host.falcon.TransitionState.host_falcon_ack_due at run
  obtain ⟨⟨r, w⟩, held, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as ack
  obtain ⟨⟨r, z, mid⟩, sent, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as v
  exact ⟨ack, w, z, mid, held, falcon_answer_call sent, run⟩

end DispatchProof.HostArm
