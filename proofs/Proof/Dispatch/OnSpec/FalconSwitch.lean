import Proof.Dispatch.OnSpec.HistoryWire

/-! # The handoff of a Falcon reply across a switch

The discipline chooses an index. All policies remove the live row for
that index, and each extended ACK takes its own row to the next LP. -/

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

open SwitchArrive SwitchReady History
variable {p : Pair} {l : Landing SwitchArm.Kept} {via : Paths} {kept : SwitchArm.Kept}
  {wake idle : Bool} {waiting : List Seen} {where_ : Option Content}
  {port : RoleState Rows .switch} {out : TransitionResult Rows .switch}
  {stamp : Option Nat}

def AcrossLink (p : Pair) (awake : Prop) (r : Setting HeapT M A Y) (e : DaysExecutor.Event) (d : image.PacketDescriptor) : Prop :=
  Travels p awake (· ≤ e.key.timeNs) d (r.values.carried e.payload e.target).bitmap

theorem AtPort.step (step : Crossing run m (switchFrame id slot a mark port out) u)
    (before : AtPort p awake m (blocks port.privateState.layout port.privateState.rest) port.privateState.waiting)
    (came : ∀ e ∈ m.pending, e.kind = .remoteArrival → ∀ d, Carries run e d → AcrossLink p awake run e d)
    (listed : Listed run.image run.values.identity) (options : run.TRIM = true)
    (call : bodies run arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark port seq rows req out) :
    AtPort p awake u (blocks out.nextState.privateState.layout out.nextState.privateState.rest) out.nextState.privateState.waiting ∧
      ∀ e ∈ out.children, e.kind = .remoteArrival → ∀ d, Carries run e d → AcrossLink p awake run e d := by
  refine transfers (W := Travels p awake) (read := SideRecords.bitmap)
    ⟨?_, queued .., Travels.control, Travels.transmitted, ?_, fun _ h => h⟩ step before came listed options call
  · exact fun later old => old.later (fun a => a) later
  · exact fun old hand => old.relay hand

end DispatchProof.OnSpec.Falcon
