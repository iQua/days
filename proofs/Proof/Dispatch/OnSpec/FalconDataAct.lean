import Proof.Dispatch.OnSpec.FalconAtCall

/-! # A data arrival at this pair

Read the actual segment on the incoming link. The result covers the
verdict, completion bit, optional answer and the next pulse of the
receiver. No test of the sender's completion occurs here. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}
variable {id slot i : Nat} {b b' : Book} {x x' : Phase} {l l' : Listening}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {f : event.FlowId} {d : image.PacketDescriptor}
  {s s' : image.HostState} {k : HostArm.Kept} {owner : NodeDescriptor} {now : U64}

variable {o : Option Ack} {hdr : falcon.FalconDataHeader} {label : U32}
  {arrival : falcon.FalconArrival} {reply : Option falcon.FalconReply}
  {sourced next count : U64} {wake : Bool}

def DataEffect (p : Pair) (b : Book) (stop now : Nat) (rx rx' : falcon.FalconReceiver)
    (packet : FalconSpec.DataPacket) (arrival : falcon.FalconArrival) (ready : Bool) (o : Option Ack) : Prop :=
  b.source.awake ∧ ∃ last d, Left p.config last packet ∧ last ≤ now ∧
    FalconSpec.onData p.config (FalconProof.Receiver.before p.config now b.target.state) now packet = .ok d ∧
    FalconProof.verdictOf arrival.verdict = d.verdict ∧
    (arrival.completed = true ↔ d.verdict = .accept ∧ d.receiver.base = p.config.packets) ∧
    FalconProof.ackTimer rx' = FalconProof.ackTimer rx ∧
    Hears now stop (armedReceiver rx' stop) p.config d.receiver (pendingAck stop rx' b.target.due) ∧
    Responds p now ready o d.reply

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem listener (read : receiverAt input.privateState.rest.state.swift_receivers p.flow = some rx) :
    (⟨id, .host, slot⟩ : NodeDescriptor) = p.target ∧ ListeningAt run p b.source.awake m b.target rx := by
  have home := c.pos.targetOf c.pr c.initial c.step.member c.localFacts.now read
  obtain ⟨r, eq, now⟩ := c.old.receiving home
  cases read.symm.trans eq
  exact ⟨home, now⟩

theorem data_effect (remote : a.kind = .RemoteArrival) (came : Brings run.values.content a d)
    (flow : d.flow = p.flow) (kind : d.kind = .FalconData hdr)
    (read : receiverAt input.privateState.rest.state.swift_receivers d.flow = some rx)
    (called : falcon.on_data rx a.key.time_ns d.size_bytes hdr label = ok (.Ok arrival, rx'))
    (issued : IssuesAck a.target run.net.nodes.val.length d.flow (HostArm.occupied input) input.privateState.wake
      input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets label
      arrival.reply next sourced wake o) :
    DataEffect p b run.net.stop_time_ns.val a.key.time_ns.val rx rx' (segment hdr d.size_bytes label) arrival
      (FalconProof.wakes (HostArm.occupied input) input.privateState.wake) o := by
  rw [flow] at read issued
  have old := (c.listener read).2
  obtain ⟨on, last, past, left⟩ := (c.incoming remote came).whole flow kind label
  have time : b.target.time ≤ a.key.time_ns.val := old.since _ c.step.live
  have early : a.key.time_ns.val ≤ SwiftSpec.maxSwiftTimeNs := c.step.early.trans old.hears.early
  obtain ⟨out, spec⟩ := left.taken past (FalconProof.Receiver.before p.config a.key.time_ns.val b.target.state)
  obtain ⟨value, again, result⟩ := Protocols.success (FalconProof.on_data_spec old.hears.config
    old.hears.waits.receives a.key.time_ns d.size_bytes hdr label _ (segment_is ..) time early)
  cases CardProof.same (called.symm.trans again)
  rw [spec] at result
  obtain ⟨_, eq, verdict, built, completed, is, same⟩ := result
  cases eq
  obtain ⟨after, made⟩ := old.hears.data time left past spec is same
  exact ⟨on, last, out, left, past, spec, verdict, completed, same, after,
    responds issued built (FalconProof.data_label spec) made⟩

theorem data_step {packet ready}
    (remote : a.kind = .RemoteArrival)
    (read : receiverAt input.privateState.rest.state.swift_receivers p.flow = some rx)
    (done : DataEffect p b run.net.stop_time_ns.val a.key.time_ns.val rx rx' packet arrival ready o)
    (pulse : PulseSent a rx'.ack_timer_payload (ackDue rx' run.net.stop_time_ns.val) res)
    (written : receiverAt ends p.flow = some (armedReceiver rx' run.net.stop_time_ns.val)) :
    HeardStep run p u b id slot a ends ∧ Answers p b.source.awake a.key.time_ns.val p.flow o := by
  obtain ⟨on, last, d, left, past, spec, _, _, timer, after, response⟩ := done
  have token : rx'.ack_timer_payload = rx.ack_timer_payload := congrArg Prod.fst timer
  obtain ⟨home, old⟩ := c.listener read
  have off : Other run p (wire a mark) := .notPacing (by change EventProof.kind a.kind ≠ _; rw [remote]; decide)
  have home' : a.target.val = p.target.id :=
    Eq.trans (show a.target.val = id from c.step.owner) (congrArg NodeDescriptor.id home)
  refine ⟨fun _ => ⟨_, .data left past spec, _, written, after, c.step.later, ?_, ?_⟩, response.answers on⟩
  · rw [armedReceiver.token, token]; exact old.token
  · intro t mem
    refine ⟨on, pulse_pending c.step home' pulse ?_ t mem⟩
    intro v was
    rw [token]
    exact (old.event v was).2.moves old.token c.step off

end AtCall

end DispatchProof.OnSpec.Falcon
