import Proof.Dispatch.OnSpec.FalconOutbox

/-! # Appending a receiver answer to the host queue

A new payload comes from the next sequence number at this host. Issuance
bounds the payloads already in the queue strictly below that counter. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}


open Protocols
variable {tx tx' : falcon.FalconSender} {ends ends' : Option image.SwiftHostReceivers}
  {k stop : Nat} {h' : image.FalconHandle} {f : event.FlowId} {time : U64}
  {owner : NodeDescriptor} {node : event.NodeId}


variable {rx rx' : falcon.FalconReceiver} {T at_ : Nat} {cfg : FalconSpec.Config}
  {sender sender' : FalconSpec.Sender} {receiver receiver' : FalconSpec.Receiver} {pending : Option Nat}
  {P Q : Nat → Prop} {awake awake' : Prop} {row row' : Option image.SackReply}
  {reply : FalconSpec.Reply} {e : DaysExecutor.Event} {hdr : falcon.FalconDataHeader}
  {bits : Nat → Option image.SackReply}

variable {p : Pair} {o : Option Ack} {ack : Ack} {bits' : Nat → Option image.SackReply}
  {j : event.PayloadId} {ready : Bool} {stamp : Option Nat}

open FalconProof (AnswerIs)

theorem queued_before (step : Crossing run m (hostFrame id slot a mark input res) u)
    (small : id < run.image.nodes.length) (mem : some (stamp, d) ∈ input.privateState.waiting) :
    d.id.val ≠ idOf run.image.nodes.length a.target.val input.privateState.rest.state.next_payload_seq.val := by
  obtain ⟨x, sync⟩ := step.source
  obtain ⟨i, waits⟩ := List.mem_iff_getElem?.mp mem
  have eq : input = m.localState ⟨id, .host, slot⟩ := step.input
  rw [eq] at waits
  have holds := List.mem_of_getElem? (queued_id sync step.member waits)
  have below := sync.valid.2.2.2.2.2.2.2.1.held _ step.member _ (List.mem_append_left _ holds)
  have owner : a.target.val = id := step.owner
  rw [owner, eq]
  intro same
  rw [same] at below
  have bad := below _ step.member (idOf_mod small).symm
  rw [idOf_div small] at bad
  exact Nat.lt_irrefl _ bad

def Answers (p : Pair) (awake : Prop) (T : Nat) (f : event.FlowId) (o : Option Ack) : Prop :=
  ∀ ack ∈ o, f = p.flow → awake ∧ ∃ j ready e, AnswerIs ack j p.flow ready e ∧ Made T e

/-- The optional answer is present exactly when the specification replies. -/
def Responds (p : Pair) (T : Nat) (ready : Bool) : Option Ack → Option FalconSpec.Reply → Prop
  | none, none => True
  | some a, some e => Made T e ∧ ∃ j, AnswerIs a j p.flow ready e
  | _, _ => False

theorem Responds.answers {out : Option FalconSpec.Reply} (step : Responds p T ready o out) (on : awake) :
    Answers p awake T p.flow o := by
  intro ack mem _
  cases o <;> cases mem
  cases out with
  | none => contradiction
  | some e =>
    obtain ⟨made, j, answer⟩ := step
    exact ⟨on, j, ready, e, answer, made⟩

theorem responds {busy wait wake : Bool} {label : U32} {b : Option falcon.FalconReply}
    {sourced next next' sourced' : U64} {out : Option FalconSpec.Reply}
    (issued : IssuesAck node k p.flow busy wait next sourced label b next' sourced' wake o)
    (built : FalconProof.ReplyMaybe b out)
    (said : ∀ e ∈ out, e.label = label.val) (made : ∀ e ∈ out, Made T e) :
    Responds p T (FalconProof.wakes busy wait) o out := by
  cases b with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := issued
    cases out <;> first | trivial | contradiction
  | some b =>
    obtain ⟨j, z, -, -, -, -, rfl, run⟩ := issued
    cases out with
    | none => contradiction
    | some e => exact ⟨made e rfl, j, FalconProof.packet_spec built (said e rfl).symm run⟩

theorem Outbox.answered {busy wait wake : Bool} {label : U32} {b : Option falcon.FalconReply}
    {sourced next' sourced' : U64} {ids : List Nat}
    (old : Outbox p awake u bits input.privateState.waiting)
    (step : Crossing run m (hostFrame id slot a mark input res) u)
    (small : id < run.image.nodes.length)
    (issued : IssuesAck a.target run.image.nodes.length f busy wait
      input.privateState.rest.state.next_payload_seq sourced label b next' sourced' wake o)
    (answers : Answers p awake a.key.time_ns.val f o) :
    Outbox p awake u (moved bits ((ackPacket o).toList.map (·.id.val)) (ackBits o))
      (line a.key.time_ns (ids, input.privateState.waiting) (ackPacket o).toList).2 := by
  cases o with
  | none => exact old
  | some ack =>
    have facts := (issued.fields.2 ack rfl).1
    have clear : Outbox p awake u (moved bits [ack.packet.id.val] ack.row) input.privateState.waiting := by
      apply old.other
      intro t d mem
      have diff := (queued_before step small mem).trans_eq facts.id.symm
      cases r : ack.row <;> simp [moved, diff]
    intro t d mem
    change some (t, d) ∈ input.privateState.waiting.insertIdx (TcpTimeout.spot ack.packet a.key.time_ns input.privateState.waiting)
        (some (some a.key.time_ns.val, { ack.packet with ecn_marked := false })) at mem
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
    · have clean : { ack.packet with ecn_marked := false } = ack.packet := by rw [← facts.unmarked]
      rw [clean] at eq
      cases eq
      intro flow watched
      obtain ⟨on, j, ready, e, answer, new⟩ := answers ack rfl (facts.sent.symm.trans flow)
      refine Awaiting.new answer facts.tag step.later new ?_ on flow watched
      intro v r
      change ack.row = some v at r
      change moved bits [ack.packet.id.val] ack.row ack.packet.id.val = some v
      simp [r, moved]
    · exact clear _ _ was

end DispatchProof.OnSpec.Falcon
