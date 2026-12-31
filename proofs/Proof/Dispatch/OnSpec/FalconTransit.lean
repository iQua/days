import Proof.Dispatch.OnSpec.FalconSteps
import Proof.Dispatch.OnSpec.HistorySwitch
import Proof.Dispatch.OnSpec.FalconInitialRows

/-! # The packet of a pair at each hop

Only data sent by the source and replies made by the receiver need an
origin. On a link the stamp is bounded by the arrival. In a switch queue
it is bounded by the remaining events. An extended ACK also names the
actual row read at the next hop. -/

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

structure Pair where
  source : NodeDescriptor
  target : NodeDescriptor
  place : Nat
  flow : event.FlowId
  config : FalconSpec.Config
  power : Nat
  path : PlbSpec.Pair

variable {p : Pair}

structure Copy where
  past : Nat → Prop
  packet : image.PacketDescriptor
  bitmap : Option image.SackReply

def withRows : WireView := { Item := Copy, read := Copy.mk }

def Watched : image.PacketKind → Prop
  | .FalconData _ | .FalconAck _ | .FalconExtendedAck _ | .FalconNack _ => True
  | _ => False

theorem Watched.carrying {k : image.PacketKind} (w : Watched k) : Carrying (kindOf k) := by
  cases k <;> first | contradiction | exact .inl rfl | exact .inr (.inl rfl)

theorem Watched.falcon {k : image.PacketKind} (w : Watched k) : falconPacket k = true := by
  cases k <;> first | contradiction | rfl

/-- The receiver uses the label from the path selected for this packet. -/
def segment (hdr : falcon.FalconDataHeader) (bytes : U64) (label : U32) : FalconSpec.DataPacket :=
  ⟨hdr.psn.val, bytes.val, hdr.t1_ns.val, hdr.ack_request, hdr.eack_request, label.val⟩

theorem segment_is (hdr : falcon.FalconDataHeader) (bytes : U64) (label : U32) :
    FalconProof.DataIs hdr bytes label (segment hdr bytes label) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def Tagged (kind : image.PacketKind) (row : Option image.SackReply) : Prop :=
  SackTable.bitmap kind = true → ∃ v, row = some v ∧ SackTable.tagged v = true

structure Flight (p : Pair) (P : Nat → Prop) (k : image.PacketKind) (bytes : U64)
    (row : Option image.SackReply) : Prop where
  data : ∀ hdr, k = .FalconData hdr → ∃ last, P last ∧ ∀ label, Left p.config last (segment hdr bytes label)
  tag : Tagged k row
  reply : ∀ said header, Into.FalconSays k said header →
    ∃ made t3 e, P t3 ∧ Made made e ∧ made ≤ t3 ∧
      ∀ b, FalconBits k row b → FalconProof.ReplyIs ⟨said, header, b⟩ t3 e

def Travels (p : Pair) (awake : Prop) (P : Nat → Prop) (d : image.PacketDescriptor)
    (row : Option image.SackReply) : Prop :=
  d.flow = p.flow → Watched d.kind → awake ∧ Flight p P d.kind d.size_bytes row

theorem Travels.later (old : Travels p awake P d row) (more : awake → awake') (later : ∀ t, P t → Q t) :
    Travels p awake' Q d row := by
  intro flow kind
  obtain ⟨on, data, tag, reply⟩ := old flow kind
  refine ⟨more on, ?_, tag, ?_⟩
  · intro hdr eq
    obtain ⟨t, past, left⟩ := data hdr eq
    exact ⟨t, later _ past, left⟩
  · intro said header tells
    obtain ⟨made, t3, e, past, sent⟩ := reply said header tells
    exact ⟨made, t3, e, later _ past, sent⟩

theorem Travels.control (off : ¬Carrying (kindOf d.kind)) : Travels p awake P d row :=
  fun _ watched => (off watched.carrying).elim

theorem Travels.untagged (old : Travels p awake P d row)
    (same : SackTable.bitmap d.kind = true → row' = row) : Travels p awake P d row' := by
  intro eq watched
  have was := old eq watched
  by_cases tag : SackTable.bitmap d.kind = true
  · rw [same tag]; exact was
  refine ⟨was.1, was.2.data, fun yes => (tag yes).elim, ?_⟩
  have plain : SackTable.carries d.kind = false := by
    cases kind : d.kind <;> rw [kind] at watched tag <;> first | rfl | contradiction
  have bits : FalconBits d.kind row' = FalconBits d.kind row := by
    funext b; simp [FalconBits, plain]
  rw [bits]
  exact was.2.reply

theorem Travels.relay {target : SideRecords} (old : Travels p awake P d row)
    (sent : SackTable.carries d.kind = true → SackTable.Delivered target row) :
    Travels p awake P d target.bitmap := by
  intro eq watched
  apply old.untagged _ eq watched
  intro tag
  obtain ⟨v, was, bit⟩ := (old eq watched).2.tag tag
  obtain ⟨w, also, next⟩ := sent (by cases k : d.kind <;> rw [k] at tag <;> first | rfl | contradiction)
  cases was.symm.trans also
  rw [bit] at next
  exact next.trans was.symm

theorem Travels.transmitted {y : Rust} {j : Nat}
    (old : Travels p awake P (unmarked (SwitchArm.transmitted y j d)) row) : Travels p awake P d row := by
  unfold SwitchArm.transmitted StoreProof.sent at old
  split at old
  · rename_i _ hdr _ kind
    split at old
    · exact old
    · intro _ watched
      rw [kind] at watched
      contradiction
  · exact old

theorem queued (p : Pair) (awake : Prop) (P : Nat → Prop) (row : Option image.SackReply) :
    History.AtQueue (fun d => Travels p awake P d row) where
  plain old := old
  cut {d} net link size old := by
    unfold SwitchArrive.reshaped
    split
    · intro _ watched; contradiction
    · exact old

theorem Travels.whole (old : Travels p awake P d row)
    (flow : d.flow = p.flow) (kind : d.kind = .FalconData hdr) (label : U32) :
    awake ∧ ∃ last, P last ∧ Left p.config last (segment hdr d.size_bytes label) := by
  obtain ⟨on, sent⟩ := old flow (by rw [kind]; trivial)
  obtain ⟨t, past, left⟩ := sent.data hdr kind
  exact ⟨on, t, past, left label⟩

theorem Travels.feedback {said header b} (old : Travels p awake P d row)
    (flow : d.flow = p.flow) (tells : Into.FalconSays d.kind said header) (option : FalconBits d.kind row b) :
    awake ∧ ∃ made t3 e, P t3 ∧ Made made e ∧ made ≤ t3 ∧ FalconProof.ReplyIs ⟨said, header, b⟩ t3 e := by
  have watched : Watched d.kind := by
    cases k : d.kind <;> rw [k] at tells <;> cases said <;> trivial
  obtain ⟨on, sent⟩ := old flow watched
  obtain ⟨made, t3, e, past, madeAt, waits, reads⟩ := sent.reply said header tells
  exact ⟨on, made, t3, e, past, madeAt, waits, reads b option⟩

end DispatchProof.OnSpec.Falcon
