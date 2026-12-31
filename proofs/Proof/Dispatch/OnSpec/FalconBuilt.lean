import Proof.Dispatch.OnSpec.FalconAct

/-! # The frame at the selected card position

The stage guard comes from card selection and the blocked status of a
waiting stage. The service clock proves the frame budget, including on
retransmission. The scale and the rate come from the image. -/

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

def Built (p : Pair) (net : image.SimulationImage) (k : HostArm.Kept)
    (a : Raw) (class' : U8) (count : U64) (link : image.LinkDescriptor)
    (g : image.FlowGeneratorState) (h : image.FalconHandle) (o : Shipment)
    (_ last : Nat) (s : FalconSpec.Sender) (_ : falcon.FalconSender) : Prop :=
  last ≤ a.key.time_ns.val ∧ ∃ h' tx' s' data end_,
    FalconProof.PutSender g.flow tx' k.state.swift_receivers o.ends ∧
    FalconProof.Frames (untraced (asking net count a.target a g.flow class' false)) link g h p.config p.power p.path s
      k.state.next_payload_seq k.state.sourced_packets o.frame o.new.generator h' tx' s' data o.next o.sourced end_ ∧
    Known a.key.time_ns.val net.stop_time_ns.val end_.val o.new.generator h' tx' p.config p.power s' ∧
    Left p.config end_.val data

theorem Sending.taken (old : Sending p stop m x gs stages ends)
    (get : gs[p.place]? = some g) (waits : scalar.card.waits g = ok true) : x.awake := by
  obtain ⟨z, h, _, was, _, tag, _, phase⟩ := old
  cases get.symm.trans was
  cases phase with
  | active => exact nofun
  | waiting _ ready =>
    have blocked : scalar.card.waits g = ok false := by
      unfold scalar.card.waits
      simp only [tag, ready.quiet, ready.blocked]
      rfl
    cases CardProof.same (waits.symm.trans blocked)

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem built (turn : SenderTurn run write a seq input res place class' link g count token o port hop target)
    (flow : g.flow = p.flow) (kind : g.kind = .Falcon h) :
    Acts run p m b input.privateState.rest g h (Built p run.net input.privateState.rest a class' count link g h o) := by
  obtain ⟨home, at'⟩ := c.loc.unique turn.sender flow
  have seats := c.localFacts.now.attended
  rw [← c.localFacts.now.occurs.image] at seats
  have waits := taken_waits seats turn.taken turn.sender
  have get := turn.sender
  rw [at'] at get
  have awake := (c.old.sending home).taken get waits
  apply c.acts turn.sender flow kind (.inl awake)
  intro T last s tx _ _ read current
  have free := current.card
  rw [← home] at free
  have order : last ≤ a.key.time_ns.val := free.free c.step turn.state.1
  have early : a.key.time_ns.val ≤ run.net.stop_time_ns.val := c.step.early
  have was := current.known
  obtain ⟨_, call⟩ := turn.builds
  have egress := turn.egress
  rw [c.localFacts.now.occurs.image] at egress call
  obtain ⟨_, mapped⟩ := c.pr.mapped
  have line := mapped.tabled.rates _ (Wiring.link_known egress).1
  obtain ⟨_, _, h', tx', s', data, end_, put, built⟩ := FalconProof.frame_spec p.path
    was.stands was.config read (current.since _ c.step.live) early was.early (was.few order early) call
  exact ⟨order, h', tx', s', data, end_, put, built, was.frame order line built⟩

end AtCall

end DispatchProof.OnSpec.Falcon
