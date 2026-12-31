import Proof.Dispatch.OnSpec.FalconSwitch

/-! # An answer between its creation and its service

The answer still carries T2. The extended ACK has a live row at its
payload. Stamp it at service and pass that exact row to the next LP. -/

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

open FalconProof (AnswerIs packetKind)

/-- The receiver queues only answers for this pair. Pair data uses a
    sender turn and goes directly into service. -/
def Awaiting (p : Pair) (awake : Prop) (m : MachineState Rows) (d : image.PacketDescriptor)
    (row : Option image.SackReply) : Prop :=
  d.flow = p.flow → Watched d.kind → awake ∧
    ∃ a : Ack, ∃ j ready e made, d = a.packet ∧ AnswerIs a j p.flow ready e ∧ Made made e ∧ Since m made ∧
      Tagged d.kind row ∧ (SackTable.bitmap d.kind = true → row = a.row)

def Outbox (p : Pair) (awake : Prop) (m : MachineState Rows) (bits : Nat → Option image.SackReply)
    (q : List Seen) : Prop :=
  ∀ t d, some (t, d) ∈ q → Awaiting p awake m d (bits d.id.val)

theorem Outbox.later (old : Outbox p awake m bits q) (step : Crossing run m frame u)
    (more : awake → awake') : Outbox p awake' u bits q := by
  intro t d mem flow watched
  obtain ⟨on, a, j, r, e, made, eq, is, fresh, past, rest⟩ := old _ d mem flow watched
  exact ⟨more on, a, j, r, e, made, eq, is, fresh, past.moves step, rest⟩

theorem Outbox.subset (old : Outbox p awake m bits q) (same : Preserved q q') :
    Outbox p awake m bits q' :=
  fun t d mem flow watched => old t d (same _ _ mem watched.falcon) flow watched

theorem Outbox.other (old : Outbox p awake m bits q)
    (same : ∀ t d, some (t, d) ∈ q → bits' d.id.val = bits d.id.val) :
    Outbox p awake m bits' q := by
  intro t d mem
  rw [same t d mem]
  exact old t d mem

theorem Awaiting.new (answer : AnswerIs ack j p.flow ready reply)
    (tag : ∀ v ∈ ack.row, v.acknowledged_bytes = 0#u64) (past : Since m T) (was : Made T reply)
    (written : ∀ v ∈ ack.row, row = some v) (on : awake) : Awaiting p awake m ack.packet row := by
  intro _ _
  refine ⟨on, ack, j, ready, reply, T, rfl, answer, was, past, ?_⟩
  have present : SackTable.bitmap ack.packet.kind = true → ∃ v, ack.row = some v := by
    obtain ⟨b, _, kind, bits⟩ := answer.carries
    rw [kind]
    cases k : b.kind <;> simp [packetKind, k, SackTable.bitmap]
    rw [k] at bits
    obtain ⟨v, is, _⟩ := bits
    exact ⟨v, is⟩
  constructor
  · intro is
    obtain ⟨v, mem⟩ := present is
    exact ⟨v, written v mem, by simp [SackTable.tagged, tag v mem]⟩
  · intro is
    obtain ⟨v, mem⟩ := present is
    exact (written v mem).trans mem.symm

theorem watched_departed {kind : image.PacketKind} (watched : Watched (departedAt now kind)) :
    Watched kind := by
  cases kind <;> first | trivial | (simp only [departedAt] at watched; split at watched <;> contradiction)

theorem says_packet (b : falcon.FalconReply) : Into.FalconSays (packetKind b) b.kind b.header := by
  cases b with | mk kind header bits => cases kind <;> rfl

theorem stamped_reply {b : falcon.FalconReply} {header : image.SwiftAckHeader}
    (sent : swift.stamp_feedback_departure b.header now = ok (.Ok header)) :
    departedAt now (packetKind b) = packetKind { b with header := header } := by
  cases b with
  | mk kind h bits =>
    change swift.stamp_feedback_departure h now = _ at sent
    cases kind <;> simp [packetKind, departedAt, sent]

theorem Awaiting.departs (old : Awaiting p awake m d row)
    (step : Crossing run m frame u) (same : frame.parent.key.timeNs = now.val)
    (early : run.net.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs)
    (time : P now.val) : Travels p awake P (stamped now d) row := by
  intro flow watch
  obtain ⟨on, a, j, r, e, made, rfl, answer, fresh, past, tagged, kept⟩ :=
    old flow (watched_departed watch)
  have waits := (past _ step.live).trans_eq same
  obtain ⟨b, header, kind, left, _, real⟩ := travels answer fresh waits (same ▸ step.early.trans early)
  have stamp : (stamped now a.packet).kind = packetKind { b with header := header } := by
    unfold HostArm.stamped; dsimp only; rw [kind, stamped_reply left]
  refine ⟨on, ?_⟩
  rw [stamp]
  constructor
  · intro hdr k
    cases t : b.kind <;> simp [packetKind, t] at k
  · rw [kind] at tagged
    cases t : b.kind <;> simp [Tagged, packetKind, SackTable.bitmap, t] at tagged ⊢
    exact tagged
  · intro said hdr k
    obtain ⟨rfl, rfl⟩ := falcon_says_once k (says_packet { b with header := header })
    refine ⟨made, now.val, e, time, fresh, waits, ?_⟩
    intro z bits
    apply real
    cases t : b.kind <;> simp only [t]
    have marked : SackTable.bitmap a.packet.kind = true := by simp [kind, packetKind, t, SackTable.bitmap]
    rw [kept marked] at bits
    simpa [FalconBits, packetKind, t, SackTable.carries] using bits

end DispatchProof.OnSpec.Falcon
