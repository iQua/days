import Proof.Dispatch.OnSpec.FalconReacted

/-! # The rows of a Falcon pair in the trace

The host case records which handler ran. The laws below apply to its
individual calls at this cut, including the index, packet, live bitmap,
clock and actual outputs. A stale timeout has no sender update. -/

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

open ServiceProof

structure SenderSteps (run : Setting HeapT M A Y) (p : Pair) (m : MachineState Rows) (b : Book)
    (a : Raw) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  turn : ∀ {write seq place cls link g count token o port hop target h},
    SenderTurn run write a seq input res place cls link g count token o port hop target →
    g.flow = p.flow → g.kind = .Falcon h →
    Acts run p m b input.privateState.rest g h (Built p run.net input.privateState.rest a cls count link g h o)
  alarm : ∀ {i : Nat} {g h change}, input.privateState.rest.state.generators.val[i]? = some g →
    g.flow = p.flow → g.kind = .Falcon h → FalconAlarm input.privateState.rest a g h (some change) →
    Acts run p m b input.privateState.rest g h
      (AlarmEffect p run.net.stop_time_ns.val a g h input.privateState.rest.state.swift_receivers change)
  stale : ∀ {g h}, FalconAlarm input.privateState.rest a g h none → a.kind = .RetransmissionTimeout ∧ ¬OnTime a h
  reply : ∀ {d} {position : Usize} {g ends hops sel link out}, a.kind = .RemoteArrival → Brings run.values.content a d →
    input.privateState.rest.state.generators.val[position.val]? = some g → g.flow = d.flow → g.flow = p.flow →
    falconHears run.image.nodes run.SPRAY (run.values.carried a.payload.val a.target.val).bitmap
      input.privateState.rest.state.swift_receivers ends run.net d hops sel link position g a out →
    ∃ h, g.kind = .Falcon h ∧ Acts run p m b input.privateState.rest g h
      (ReplyEffect run p a d position g h input.privateState.rest.state.swift_receivers ends out)

structure ReceiverSteps (run : Setting HeapT M A Y) (p : Pair) (b : Book)
    (a : Raw) (input : RoleState Rows .host) : Prop where
  data : ∀ {d hdr rx label arrival rx' next sourced wake o}, a.kind = .RemoteArrival → Brings run.values.content a d →
    d.flow = p.flow → d.kind = .FalconData hdr → receiverAt input.privateState.rest.state.swift_receivers d.flow = some rx →
    falcon.on_data rx a.key.time_ns d.size_bytes hdr label = ok (.Ok arrival, rx') →
    IssuesAck a.target run.net.nodes.val.length d.flow (HostArm.occupied input) input.privateState.wake
      input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets label
      arrival.reply next sourced wake o →
    DataEffect p b run.net.stop_time_ns.val a.key.time_ns.val rx rx' (segment hdr d.size_bytes label) arrival
      (FalconProof.wakes (HostArm.occupied input) input.privateState.wake) o
  pulse : ∀ {rx reply rx' next sourced wake o}, receiverAt input.privateState.rest.state.swift_receivers p.flow = some rx →
    rx.ack_timer_armed = true → falcon.on_ack_timer rx a.key.time_ns = ok (reply, rx') →
    IssuesAck a.target run.net.nodes.val.length p.flow (HostArm.occupied input) input.privateState.wake
      input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets rx'.label
      reply next sourced wake o →
    PulseEffect p b run.net.stop_time_ns.val a.key.time_ns.val rx rx'
      (FalconProof.wakes (HostArm.occupied input) input.privateState.wake) o

inductive Actions (run : Setting HeapT M A Y) (p : Pair) (m : MachineState Rows) (b : Book) (seq : U64) :
    Frame Rows → Prop where
  | host {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
      (call : Interaction run id slot a mark seq input res) (sender : SenderSteps run p m b a input res)
      (receiver : ReceiverSteps run p b a input) : Actions run p m b seq (hostFrame id slot a mark input res)
  | switch {id slot : Nat} {parent : DaysExecutor.Event} {input : RoleState Rows .switch}
      {res : TransitionResult Rows .switch} : Actions run p m b seq ⟨⟨id, .switch, slot⟩, parent, input, res⟩

theorem AtCall.actions (c : AtCall run p m u b id slot a mark input res)
    (call : Interaction run id slot a mark seq input res) :
    Actions run p m b seq (hostFrame id slot a mark input res) := by
  refine .host call ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ turn flow kind
    exact c.built turn flow kind
  · intro _ _ _ _ get flow kind alarm
    exact c.alarmed get flow kind alarm
  · intro _ _ alarm
    cases alarm with | stale time off => exact ⟨time, off⟩
  · intro _ _ _ _ _ _ _ _ remote came get own flow heard
    exact c.reacted remote came get own flow heard
  · intro _ _ _ _ _ _ _ _ _ _ remote came flow kind read called issued
    exact c.data_effect remote came flow kind read called issued
  · intro _ _ _ _ _ _ _ read armed called issued
    exact c.pulse_effect read armed called issued

end DispatchProof.OnSpec.Falcon
