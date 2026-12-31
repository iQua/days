import Proof.Dispatch.OnSpec.FalconBuilt
import Proof.Dispatch.OnSpec.WrongSteps

/-! # The data header at the beginning of the frame and at the remote child -/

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
variable {o : Shipment} {link : image.LinkDescriptor} {place : Usize} {token : event.PayloadId}
  {class' : U8} {count : U64} {port : Option image.HostPfcState} {hop : TimeProof.Hop} {target : U64}
  {write : U64 → image.PacketDescriptor → image.PacketDescriptor}

def FrameOut (p : Pair) (b : Book) (d : image.PacketDescriptor) (now : U64) (due : Nat) : Prop :=
  ∀ later row, due ≤ later → Travels p b.source.awake (· ≤ later) (stamped now d) row

theorem frame_out {hdr : falcon.FalconDataHeader} {data : FalconSpec.DataPacket}
    (on : b.source.awake) (left : Left p.config T data) (kind : d.kind = .FalconData hdr)
    (psn : hdr.psn.val = data.psn) (stamp : hdr.t1_ns.val = data.t1Ns) (size : d.size_bytes.val = data.bytes) :
    FrameOut p b d now T := by
  intro later row time _ _
  have tag : (stamped now d).kind = .FalconData hdr := by unfold HostArm.stamped; dsimp; rw [kind]; rfl
  refine ⟨on, ?_⟩
  rw [tag]
  constructor
  · intro h eq
    cases eq
    refine ⟨_, time, fun label => ?_⟩
    change Left _ _ (segment hdr d.size_bytes label)
    constructor
    · change hdr.psn.val < _; rw [psn]; exact left.psn
    · change d.size_bytes.val = p.config.bytesOf hdr.psn.val; rw [size, psn]; exact left.bytes
    · change hdr.t1_ns.val < _; rw [stamp]; exact left.before
  · intro eq; cases eq
  · intro said _ k; cases said <;> cases k

theorem other_frame (early : a.key.time_ns.val ≤ input.privateState.rest.net.stop_time_ns.val)
    (turn : SenderTurn run write a seq input res place class' link g count token o port hop target)
    (effect : AfterFrame g input.privateState.rest.state o)
    (off : g.flow ≠ p.flow) :
    senderAt o.ends p.flow = senderAt input.privateState.rest.state.swift_receivers p.flow ∧
    receiverAt o.ends p.flow = receiverAt input.privateState.rest.state.swift_receivers p.flow ∧
    FrameOut p b o.packet a.key.time_ns T := by
  have out : FrameOut p b o.packet a.key.time_ns T :=
    fun _ _ _ flow => (off (turn.frame.flow.symm.trans flow)).elim
  cases effect with
  | ordinary _ _ same => exact ⟨by rw [same.2], by rw [same.2], out⟩
  | falcon kind =>
    obtain ⟨_, call⟩ := turn.builds
    obtain ⟨_, _, _, _, _, put, _⟩ := (frame_endpoint (o := o) kind early call).emits
    exact ⟨(put.changed.2.senders _).trans (ite_eq_right (Ne.symm off)), put.changed.2.receivers _, out⟩

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem own_frame (turn : SenderTurn run write a seq input res place class' link g count token o port hop target)
    (flow : g.flow = p.flow) (busy : Occupied u id T)
    (time : T = a.key.time_ns.val + serializationTimeNs o.packet.size_bytes.val link.rate_bps.val) :
    (∃ y, SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source y ∧ Sending p run.net.stop_time_ns.val u y
      (input.privateState.rest.state.generators.val.set place.val o.new.generator) input.privateState.rest.state.stages.val o.ends) ∧
    receiverAt o.ends p.flow = receiverAt input.privateState.rest.state.swift_receivers p.flow ∧
    FrameOut p b o.packet a.key.time_ns T := by
  obtain ⟨home, placeEq⟩ := c.loc.unique turn.sender flow
  obtain ⟨z, h, get, _, tag⟩ := c.loc.has home
  rw [← placeEq, turn.sender] at get
  cases get
  obtain ⟨t, last, s, tx, start, _, live, _, free, h', tx', s', data, end_, put, built, known, left⟩ :=
    c.built turn flow tag
  have size : o.packet.size_bytes.val = data.bytes := built.packet.2.1
  have eq : end_.val = T := by rw [time, size]; exact built.leaves
  have occupied : Occupied u p.source.id end_.val := by rw [eq, ← home]; exact busy
  have rule : SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source (.active a.key.time_ns.val end_.val s') := by
    rw [start]
    exact .frame free left built.step
  have next := sent_by rule flow built.moved put known c.step.later occupied
  refine ⟨?_, put.receivers p.flow, ?_⟩
  · have at' := turn.sender
    rw [placeEq] at at' ⊢
    exact next.row at' live
  · rw [← eq]
    obtain ⟨hdr, kind, psn, t1, _⟩ := built.data
    exact frame_out (by rw [start]; exact nofun) left kind psn t1 size

end AtCall

end DispatchProof.OnSpec.Falcon
