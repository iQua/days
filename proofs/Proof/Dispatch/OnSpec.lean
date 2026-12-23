import Proof.Dispatch.HostMoves
import Proof.Dispatch.OnSpec.HostService
import Proof.Dispatch.OnSpec.TcpAck
import Proof.Dispatch.OnSpec.TcpTimeout
import Proof.Dispatch.OnSpec.TcpFirst
import Proof.Dispatch.OnSpec.TcpReceiver
import Proof.Dispatch.OnSpec.DcqcnReceiver
import Proof.Dispatch.OnSpec.DcqcnSender
import Proof.Dispatch.OnSpec.RoceAck
import Proof.Dispatch.OnSpec.RoceTimeout
import Proof.Dispatch.OnSpec.RoceTick
import Proof.Dispatch.OnSpec.RoceReceiver
import Proof.Dispatch.OnSpec.SwitchSound
import Proof.Dispatch.OnSpec.HostControl
import Proof.Dispatch.OnSpec.SelectiveRows
import Proof.Dispatch.OnSpec.Tally
import Proof.Dispatch.OnSpec.StageRate
import Proof.Dispatch.OnSpec.StageRoce
import Proof.Dispatch.OnSpec.StageRows
import Proof.Dispatch.OnSpec.StageSelective
import Proof.Dispatch.OnSpec.MeteredTakes
import Proof.Dispatch.OnSpec.MeteredHost
import Proof.Dispatch.OnSpec.SourceStep
import Proof.Dispatch.OnSpec.Checked

/-! # Each step of a run and the specification of its protocol

`OnSpec` has one constructor for each protocol and role: the step is the one of the specification. `Unlinked` lists
the steps whose link to a specification is not yet proved. `steps_on_spec` says that every step of a run is one of the
two, so `Unlinked` is the open part of the claim, and nothing else is open.

A step without protocol work is `hostIdle` or `switchIdle`. Both ask that the protocol state is the same after it, so a
step that changes protocol state cannot be one of them.

No concrete run is checked for this theorem yet: its hypotheses are those of `whole_run`, and `CompleteWitness` checks
the ones about the image. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type}

/-- **The step is the step of its specification.** -/
inductive OnSpec (r : Setting HeapT M A Y) : Frame Rows → Prop
  /-- Reno, CUBIC or DCTCP takes an acknowledgment. -/
  | tcpAck {id slot a mark seq input res} (row : TcpAck r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A TCP sender sends its first segment. -/
  | tcpFirst {id slot a mark seq input res} (row : TcpFirst r.net r.brings a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A segment arrives at a TCP receiver. -/
  | tcpSegment {id slot a mark seq input res} (row : TcpSegment r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timer of a TCP sender is due. -/
  | tcpTimeout {id slot a mark seq input res} (row : TcpTimeout a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Data arrives at the notification point of DCQCN. -/
  | dcqcnData {id slot a mark seq input res} (row : DcqcnData r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A congestion notification arrives at a DCQCN source. -/
  | dcqcnCnp {id slot a mark seq input res} (row : DcqcnCnp r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a DCQCN source is due. -/
  | dcqcnTick {id slot a mark seq input res} (row : DcqcnTick r.net a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a Go-back-N receiver. -/
  | roceData {id slot a mark seq input res} (row : RoceData r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A Go-back-N sender takes an acknowledgment or a NACK. -/
  | roceAck {id slot a mark seq input res} (row : RoceAck r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Go-back-N sender is due. -/
  | roceTimeout {id slot a mark seq input res} (row : RoceTimeout r.net a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Go-back-N sender is out of date. -/
  | roceExpired {id slot a mark input res} (why : Expired r.image a input)
      (same : res.nextState.privateState.rest = input.privateState.rest) : OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a Go-back-N sender is due. -/
  | roceTick {id slot a mark seq input res} (row : RoceTick r.HPCC r.net a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An ACK or a NACK arrives at a sender with selective recovery. -/
  | selectiveReply {id slot a mark seq input res} (row : SelectiveReply r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a sender with selective recovery is due. -/
  | selectiveTimeout {id slot a mark seq input res} (row : SelectiveTimeout r.net a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a sender with selective recovery is out of date. -/
  | selectiveExpired {id slot a mark input res} (why : SelectiveExpired r.image a input)
      (same : res.nextState.privateState.rest = input.privateState.rest) : OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a sender with selective recovery is due. -/
  | selectiveTick {id slot a mark seq input res} (row : SelectiveTick r.net a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a receiver with selective recovery. -/
  | selectiveData {id slot a mark seq input res} (row : SelectiveSegment r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A source with a constant rate sends a packet. -/
  | constantSends {id slot a mark seq input res} (row : ConstantSends r.net r.brings r.values.marks r.values.carried a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a token bucket source is due. -/
  | rateTick {id slot a mark seq input res} (row : RateTick r.net a seq input res) : OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A segment arrives at a TCP receiver of a host with stages. Its bytes may count for a stage. -/
  | stagedSegment {id slot a mark seq input res} (row : StagedSegment r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The last acknowledgment of a TCP flow arrives at a host with stages, and counts at the stages that list the flow. -/
  | stagedAck {id slot a mark seq input res} (row : StagedAck r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a Go-back-N receiver of a host with stages. Its bytes may count for a stage. -/
  | stagedRoce {id slot a mark seq input res} (row : StagedRoce r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A Go-back-N sender of a host with stages takes an acknowledgment or a NACK. The end of its flow counts at the stages that
      list it. -/
  | stagedRoceAck {id slot a mark seq input res} (row : StagedRoceAck r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a receiver with selective recovery of a host with stages. Its bytes may count for a stage. -/
  | stagedSelectiveData {id slot a mark seq input res} (row : StagedSelectiveSegment r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An ACK or a NACK arrives at a sender with selective recovery of a host with stages. The end of its flow counts at the stages
      that list it. -/
  | stagedSelectiveReply {id slot a mark seq input res} (row : StagedSelectiveReply r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A notice of another rank in the server arrives, and counts at the stages that list its flow. -/
  | stageNotice {id slot a mark seq input res} (row : StageNotice r.net r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timer of a compute stage or of a message inside a server is due. -/
  | stageTimer {id slot a mark seq input res} (row : StageTimer r.net r.values.timed a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Feedback arrives that no transport of the host reads. The host counts it. -/
  | tally {id slot a mark input res} (row : Tally r.HPCC r.values.content a input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A host sends a packet. -/
  | hostSends {id slot parent input res} (row : HostSends r.HPCC input res) : OnSpec r ⟨⟨id, .host, slot⟩, parent, input, res⟩
  /-- A host with credits sends a packet and pays for it. -/
  | hostPays {id slot parent input res} (row : HostPays input res) : OnSpec r ⟨⟨id, .host, slot⟩, parent, input, res⟩
  /-- The same in a run with HPCC, where a reply takes its record along. -/
  | recordedPays {id slot parent input res} (row : RecordedPays r.values.carried input res) : OnSpec r ⟨⟨id, .host, slot⟩, parent, input, res⟩
  /-- A pause or resume frame arrives at a host, and pairs that waited for the link may start again. -/
  | hostCommand {id slot a mark seq input res} (row : HostCommanded r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A credit return arrives at a host, and pairs that waited for credits may start again. -/
  | hostRefund {id slot a mark seq input res} (row : HostRefunded r.values.content a seq input res) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- FIFO, static priority, WFQ, DRR or WRR serves a packet at a switch. -/
  | switchSends {id slot parent input res} (row : SwitchSends input res) : OnSpec r ⟨⟨id, .switch, slot⟩, parent, input, res⟩
  /-- TailDrop or ECN decides on an arriving packet, and the discipline gives it its place. -/
  | switchTakes {id slot a mark input res} (row : SwitchTakes r.values.content a mark input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A packet arrives at a port with pause frames. The monitor of its incoming link counts it and may ask for a pause frame. -/
  | meteredTakes {id slot a mark input res} (row : MeteredTakes (pathsOf r.values.chosen) r.values.content a mark input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A port with pause frames serves a packet of an open class. Its monitor may ask for a resume frame. -/
  | meteredSends {id slot a mark input res} (row : MeteredSends (pathsOf r.values.chosen) a input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A pause or resume frame arrives at a switch. -/
  | switchCommand {id slot a mark input res} (row : Commanded r.values.content a input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A packet arrives at a port with credits and reserves its units. -/
  | creditTakes {id slot a mark input res} (row : CreditTakes (pathsOf r.values.chosen) r.values.content a mark input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A port with credits serves a packet and pays for it, and may return the credits of the packet. -/
  | creditSends {id slot a mark input res} (row : CreditSends (pathsOf r.values.chosen) a input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A credit return arrives at a switch. -/
  | switchRefund {id slot a mark input res} (row : Refunded r.values.content a input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A switch serves a packet in a run with HPCC. A port with telemetry on a forward HPCC route counts and stamps it (`Counts`). -/
  | stampedSends {id slot a mark input res} (row : StampedSends (pathsOf r.values.chosen) r.values.carried a input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A packet arrives at a switch in a run with HPCC, with its record. -/
  | recordedTakes {id slot a mark input res} (row : RecordedTakes (pathsOf r.values.chosen) r.values.content r.values.carried a mark input res) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- WFQ completes a packet at a switch. -/
  | switchEnds {id slot a mark input res} (row : SwitchEnds a input res) : OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A step of a host without protocol work. -/
  | hostIdle {id slot a mark input res} (why : Rests r.HPCC r.values.content r.brings a input)
      (same : protocol res.nextState.privateState.rest = protocol input.privateState.rest) :
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A step of a switch without protocol work. -/
  | switchIdle {id slot a mark input res} (why : SwitchRests a input)
      (same : res.nextState.privateState.rest = input.privateState.rest) :
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩

/-- The kinds of arriving packets whose handlers have no row yet. The rows of the control frames are proved for an image without
    stages. If `S` is false, the other rows are proved for each image. -/
def Open (S : Prop) (HPCC : Bool) (net : image.SimulationImage) : HostArm.Kind → Prop
  | .plain | .dcqcn | .tcpAck | .plainFeedback => False
  | .tcpData | .roceData | .roceFeedback | .cnp | .selectiveData | .selectiveFeedback => S ∧ ¬Unstaged net
  | .notice => S
  | .pause | .credit => ¬(Unstaged net ∧ HPCC = false)
  | _ => True

/-- The pacing timers whose handlers have no row yet. -/
inductive OpenTick (S : Prop) (net : image.SimulationImage) (image : SimulationImage Rows) (timed : Nat → Option Content) (a : Raw)
    (input : RoleState Rows .host) : Prop
  /-- The image has stages. -/
  | staged (open' : S) (some' : ¬Unstaged net)
  /-- The timer is for a sender with HPCC or Swift. -/
  | pair (other : OtherSender input.privateState.rest (tokenFlow image a))
  /-- The timer is for a stage of a collective. -/
  | stage {u b mark lead} (open' : S) (known : timed a.payload.val = some u)
      (does : StageTicks lead u.2.flow input.privateState.rest (portIn input) a b mark)

/-- **The steps whose link to a specification is not yet proved.** `S` says that the rows of the stages are open. It is false for a
    run without Swift. A run with Swift has `S`, because the state of its senders with stages is not proved yet. -/
inductive Unlinked (S : Prop) (r : Setting HeapT M A Y) : Frame Rows → Prop
  /-- A packet of one of the kinds in `Open` arrives at a host. -/
  | arrives {id slot a mark input res plan timer} (remote : a.kind = .RemoteArrival) (kind : HostArm.Kind) (open' : Open S r.HPCC r.net kind)
      (does : kind.replies r.HPCC r.values.content r.values.carried .host input a plan timer) :
      Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A pause frame or a credit return arrives at a host, where a sender with HPCC waits for the link. -/
  | restarts {id slot a mark input res} (remote : a.kind = .RemoteArrival) (other : OtherWaits input.privateState.rest) :
      Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An acknowledgment ends the stage of a collective, and may start other senders. `first` is the step of its own
      sender, which is on its specification. -/
  | stageAck {id slot a mark input res first timer} (open' : S) (packet : image.PacketDescriptor) (header : image.TcpAckHeader)
      (note : scalar.tcp.Feedback) (spec : AckSpec (Brings r.values.content) input a packet header note first timer)
      (ends : lastAck note header ≠ none) (staged : Staged input.privateState.rest.state.stages.val) :
      Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A pacing timer without a row fires. -/
  | paces {id slot a mark input res} (kind : a.kind = .PacingTimer)
      (open' : OpenTick S r.net r.image r.values.timed a input) : Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A retransmission timer of a sender with HPCC or Swift fires, or one in an image with stages. -/
  | pairTimeout {id slot a mark input res} (kind : a.kind = .RetransmissionTimeout) (ticks : Ticks r.image a)
      (open' : S ∧ ¬Unstaged r.net ∨ OtherSender input.privateState.rest (tokenFlow r.image a)) : Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A packet of a source with a constant rate arrives at its host, in an image with stages. -/
  | begins {id slot a mark input res} (staged : ¬Unstaged r.net) (kind : a.kind = .PacketArrival) (time : Option Nat) (packet : image.PacketDescriptor)
      (brought : r.brings a = some (time, packet)) (position : Usize)
      (sender : input.privateState.rest.finds packet.flow (some position)) (plain : ∀ header, packet.kind ≠ .TcpData header) :
      Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {h : model.TransitionHandler} {S : Prop}

/-- The model has each kind of event of the engine. -/
theorem raised {k k' : event.EventKind} (same : EventProof.kind k' = EventProof.kind k) : k = k' := by
  cases k <;> cases k' <;> simp_all [EventProof.kind]

/-- **The state of a host with stages**, as each run without Swift keeps it (`shipped_sided`, `shipped_meters`). -/
def StagedState (net : image.SimulationImage) (id slot : Nat) (input : RoleState Rows .host) : Prop :=
  Joined net ∧ Staffed net ∧ Meters net ⟨id, .host, slot⟩ input ∧
    ∃ s₀, net.host_states.val[slot]? = some s₀ ∧ Sided net s₀ input.privateState.rest

/-- **Each call at a host.** -/
theorem host_step {input : RoleState Rows .host} {res : TransitionResult Rows .host} (one : OneSender r.net) (all : Controlled r.net)
    (separate : Edges.Separate r.net) (now : OccursAt r.net slot input.privateState.rest) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (hears : Listens r.net input.privateState.rest.state.tcp_receivers)
    (sound : Unstaged r.net → Senders r.net ⟨id, .host, slot⟩ input)
    (recovers : Unstaged r.net → Recovering r.HPCC r.net ⟨id, .host, slot⟩ input)
    (staged : ¬S → StagedState r.net id slot input)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (sources : Unstaged r.net → Emitters r.net ⟨id, .host, slot⟩ input ∧ Meters r.net ⟨id, .host, slot⟩ input) (constants : Constants r.net)
    (sized : a.kind = .PacketArrival → ∀ time d, r.brings a = some (time, d) → kindOf d.kind = .data ∧ (Given r.net (factsOf d) ∨ Edges.Fits r.net (factsOf d)))
    (linked : Unstaged r.net → r.HPCC = false → Linked r.net ⟨id, .host, slot⟩ input) (classes : SwitchArrive.Classed r.net)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := fun call => by
    have kind : a.kind = .TxReady := by obtain ⟨_, _, _, _, _, ready, _⟩ := call; exact ready
    by_cases free : Creditless r.HPCC input.privateState.rest
    · rcases host_sends free call with row | ⟨why, same⟩
      exacts [.inl (.hostSends row), .inl (.hostIdle why same)]
    · cases telemetry : r.HPCC with
      | true =>
        rcases recorded_pays telemetry free call with row | ⟨why, same⟩
        exacts [.inl (.recordedPays row), .inl (.hostIdle why same)]
      | false =>
        rcases host_pays telemetry free call with row | ⟨why, same⟩
        exacts [.inl (.hostPays row), .inl (.hostIdle why same)]
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ Unlinked S r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
    rintro ⟨p, q, marks, next, reserve, _, _, kind, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact .inl (.hostIdle (.sent kind) rfl)
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    have result := call.result
    obtain ⟨t, d, b, came, source, planned⟩ := call.does
    have kind := raised (k := a.kind) (k' := .PacketArrival) (congrArg Prod.snd call.branch)
    have does := source
    cases source with
    | preloaded alone _ => exact .inl (.hostIdle (.preloaded kind t d came alone) (by rw [result, planned]; rfl))
    | constant found plain =>
      by_cases flat : Unstaged r.net
      · exact .inl (.constantSends (constant_sends constants one flat now (sources flat).1 came (sized kind t d came) does found plain planned
          ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩))
      · exact .inr (.begins flat kind t d came _ found plain)
    | tcp found is =>
      exact .inl (.tcpFirst (tcp_first now.occurs came does is found planned ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩))
  | HostRetransmissionTimeout =>
    rcases call with ⟨ticks, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · by_cases flat : Unstaged r.net
      case neg =>
        by_cases s : S
        case pos => exact .inr (.pairTimeout call.2.2.1 ticks (.inl ⟨s, flat⟩))
        obtain ⟨_, _, _, s₀, first, all'⟩ := staged s
        rcases roce_timeout now (all'.senders (id := id) first) call with row | ⟨why, same⟩ | other
        · exact .inl (.roceTimeout row)
        · exact .inl (.roceExpired why same)
        · rcases selective_timeout_row one now (all'.recovering (id := id)) call other with row | ⟨why, same⟩ | other
          exacts [.inl (.selectiveTimeout row), .inl (.selectiveExpired why same), .inr (.pairTimeout call.2.2.1 ticks (.inr other))]
      rcases roce_timeout now (sound flat) call with row | ⟨why, same⟩ | other
      exacts [.inl (.roceTimeout row), .inl (.roceExpired why same), by
        rcases selective_timeout_row one now (recovers flat) call other with row | ⟨why, same⟩ | other
        exacts [.inl (.selectiveTimeout row), .inl (.selectiveExpired why same), .inr (.pairTimeout call.2.2.1 ticks (.inr other))]]
    · have result := call.result
      rcases tcp_timeout (seq := seq) (res := res) now.occurs one call.does ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩
        with row | ⟨none', same⟩
      · exact .inl (.tcpTimeout row)
      · exact .inl (.hostIdle (.stale (raised (congrArg Prod.snd call.branch)) none') (by rw [same]))
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    have result := call.result
    have follows : Follows a seq plan res := ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩
    obtain ⟨kind, does⟩ : hostReplies r.HPCC r.values.content r.values.carried .host input a plan timer := call.does
    by_cases open' : Open S r.HPCC r.net kind
    · exact .inr (.arrives call.remote kind open' does)
    cases kind with
    | plain =>
      obtain ⟨packet, count, brings, plain, _, _, rfl, _⟩ := does
      exact .inl (.hostIdle (.delivered call.remote packet brings plain) (by rw [follows.rest]; rfl))
    | plainFeedback => exact .inl (.tally (tally now does follows))
    | dcqcn => exact .inl (.dcqcnData (dcqcn_data does follows))
    | tcpAck =>
      by_cases s : S
      · rcases tcp_ack now.occurs all does follows with row | ⟨packet, header, note, first, spec, ends, some'⟩
        exacts [.inl (.tcpAck row), .inr (.stageAck s packet header note spec ends some')]
      · obtain ⟨joined, _, _, _, _, all'⟩ := staged s
        rcases staged_ack now one joined all all'.within does follows with row | row
        exacts [.inl (.tcpAck row), .inl (.stagedAck row)]
    | tcpData =>
      by_cases flat : Unstaged r.net
      · exact .inl (.tcpSegment (tcp_segment now (told call.remote) hears does follows (now.unstaged flat)))
      by_cases s : S
      · exact absurd ⟨s, flat⟩ open'
      obtain ⟨joined, _, _, s₀, first, all'⟩ := staged s
      exact .inl (.stagedSegment (staged_segment now one joined (told call.remote) hears does follows))
    | roceData =>
      by_cases flat : Unstaged r.net
      · exact .inl (.roceData (roce_data flat now does follows))
      by_cases s : S
      · exact absurd ⟨s, flat⟩ open'
      obtain ⟨joined, _, _, s₀, first, all'⟩ := staged s
      exact .inl (.stagedRoce (staged_roce now one joined does follows))
    | roceFeedback =>
      by_cases flat : Unstaged r.net
      · exact .inl (.roceAck (roce_ack flat separate now (told call.remote) (sound flat) does follows))
      by_cases s : S
      · exact absurd ⟨s, flat⟩ open'
      obtain ⟨joined, _, _, s₀, first, all'⟩ := staged s
      exact .inl (.stagedRoceAck (staged_roce_ack one joined separate now first (told call.remote) all' does follows))
    | cnp =>
      by_cases flat : Unstaged r.net
      · exact .inl (.dcqcnCnp (dcqcn_cnp now (sound flat) does follows))
      by_cases s : S
      · exact absurd ⟨s, flat⟩ open'
      obtain ⟨joined, _, _, s₀, first, all'⟩ := staged s
      exact .inl (.dcqcnCnp (dcqcn_cnp now (all'.senders (id := id) first) does follows))
    | selectiveData =>
      by_cases flat : Unstaged r.net
      · exact .inl (.selectiveData (selective_segment flat now (recovers flat).receivers does follows))
      by_cases s : S
      · exact absurd ⟨s, flat⟩ open'
      obtain ⟨joined, _, _, s₀, first, all'⟩ := staged s
      exact .inl (.stagedSelectiveData (staged_selective_segment now one joined all' does follows))
    | selectiveFeedback =>
      by_cases flat : Unstaged r.net
      · exact .inl (.selectiveReply (selective_reply flat now (recovers flat) does follows))
      by_cases s : S
      · exact absurd ⟨s, flat⟩ open'
      obtain ⟨joined, _, _, s₀, first, all'⟩ := staged s
      exact .inl (.stagedSelectiveReply (staged_selective_reply one joined now all' does follows))
    | notice => exact .inl (.stageNotice (stage_notice now one (staged open').1 does follows))
    | pause =>
      obtain ⟨flat, off⟩ := not_not.mp open'
      exact (host_commanded flat (linked flat off) (sound flat) (off ▸ recovers flat) now call.remote (by rw [phase, call.remote]; rfl) does follows
        (by rw [result]; rfl) (by rw [result]; exact call.read ▸ rfl) (by rw [result]; rfl)).imp .hostCommand (.restarts call.remote)
    | credit =>
      obtain ⟨flat, off⟩ := not_not.mp open'
      exact (host_refunded flat classes flowed (linked flat off) (sound flat) (off ▸ recovers flat) now does follows
        (by rw [result]; rfl) (by rw [result]; exact call.read ▸ rfl) (by rw [result]; rfl)).imp .hostRefund (.restarts call.remote)
    | _ => exact absurd trivial open'
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    have result := call.result
    have follows : Follows a seq plan res := ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩
    have kind := raised (k := a.kind) (k' := .PacingTimer) (congrArg Prod.snd call.branch)
    by_cases both : ¬Unstaged r.net ∧ S
    · exact .inr (.paces kind (.staged both.2 both.1))
    have state : Senders r.net ⟨id, .host, slot⟩ input ∧ Meters r.net ⟨id, .host, slot⟩ input ∧ ∃ H, Recovering H r.net ⟨id, .host, slot⟩ input := by
      by_cases flat : Unstaged r.net
      · exact ⟨sound flat, (sources flat).2, _, recovers flat⟩
      · obtain ⟨_, _, rated, _, first, all'⟩ := staged (fun s => both ⟨flat, s⟩)
        exact ⟨all'.senders first, rated, _, all'.recovering⟩
    obtain ⟨sound, rated, H, recovers⟩ := state
    obtain ⟨own, b, mark, does, rfl⟩ := call.does
    cases does with
    | pair _ named does =>
      rcases roce_tick now sound does follows with row | other
      · exact .inl (.roceTick row)
      · rcases selective_tick (H := H) one now sound flowed recovers does follows other with row | other
        · exact .inl (.selectiveTick row)
        · rw [named] at other; exact .inr (.paces kind (.pair other))
    | source _ known _ does =>
      have ⟨source, position, g, o, g', next, sourced, mine, at', steps, own, born⟩ := does
      cases source with
      | Compute => exact steps.elim
      | Rate => subst own born; exact .inl (.rateTick (rate_tick now rated at' steps follows))
      | Dcqcn => subst own born; exact .inl (.dcqcnTick (dcqcn_tick now sound time at' steps follows))
    | compute _ known _ _ does | message _ known _ does =>
      by_cases s : S
      · exact .inr (.paces kind (.stage s known does))
      obtain ⟨joined, staffed, _, _, _, all'⟩ := staged s
      exact .inl (.stageTimer (stage_timer now one joined staffed all'.within known does follows))
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- **Each call at a switch.** -/
theorem switch_step {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} (port : Port a.key.time_ns.val input)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind)) (classes : SwitchArrive.Classed r.net)
    (good : Monitored r.net ⟨id, .switch, slot⟩ input)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ ∨ Unlinked S r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  cases telemetry : r.HPCC with
  | true =>
    rcases metered_step telemetry port phase classes good call with row | row | row | ⟨why, same⟩
    exacts [.inl (.stampedSends row), .inl (.recordedTakes row), .inl (.switchEnds row), .inl (.switchIdle why same)]
  | false =>
  have serve : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ ∨ Unlinked S r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := fun call => by
    rcases kinds telemetry input.privateState.rest with plain | plain | plain
    · rcases switch_sends port plain call with row | ⟨why, same⟩
      exacts [.inl (.switchSends row), .inl (.switchIdle why same)]
    · rcases metered_sends port plain (good.1 ▸ classes) good.2 call with row | ⟨why, same⟩
      exacts [.inl (.meteredSends row), .inl (.switchIdle why same)]
    · rcases credit_sends port plain call with row | ⟨why, same⟩
      exacts [.inl (.creditSends row), .inl (.switchIdle why same)]
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ ∨ Unlinked S r ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := fun call => by
    rcases switch_ends port call with row | ⟨why, same⟩
    exacts [.inl (.switchEnds row), .inl (.switchIdle why same)]
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | SwitchRemoteArrival =>
    have remote : a.kind = .RemoteArrival := by obtain ⟨_, _, _, _, _, call⟩ := call; exact call.remote
    by_cases frame : ∃ time packet header, r.values.content a.payload.val a.target.val = some (time, packet) ∧ packet.kind = .Pfc header
    · obtain ⟨time, packet, header, came, kind⟩ := frame
      exact .inl (.switchCommand (commanded port (by rw [phase, remote]; rfl) good.2 came kind call))
    by_cases credit : ∃ time packet header, r.values.content a.payload.val a.target.val = some (time, packet) ∧
        packet.kind = .CreditReturn header
    · obtain ⟨time, packet, header, came, kind⟩ := credit
      exact .inl (.switchRefund (refunded port came kind call))
    rcases kinds telemetry input.privateState.rest with plain | plain | plain
    · exact .inl (.switchTakes (switch_takes port plain call))
    · exact .inl (.meteredTakes (metered_takes port plain (good.1 ▸ classes) good.2
        (fun time packet came header kind => frame ⟨time, packet, header, came, kind⟩) call))
    · exact .inl (.creditTakes (credit_takes port plain
        (fun time packet came header kind => credit ⟨time, packet, header, came, kind⟩) call))

/-- **Every step of a run without Swift is the step of its specification, or it is listed in `Unlinked`.** -/
theorem steps_on_spec {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode}
    {c : Containers HeapT M A} {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (checks : Checked im) (separate : Edges.Separate im)
    (own : r.net = im) (listed : Listed r.image r.values.identity) (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after)
    (staged : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → ¬S → StagedState im id slot input) :
    ∀ f ∈ frames, OnSpec r f ∨ Unlinked S r f := by
  subst own
  intro f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  have time := Run.within run.serial f mem
  have hears := listens checked rfl fits start run f mem
  have sound := fun flat => senders_sound p checked flat rfl stop start run f mem
  have recovers := fun flat => recovering p checked checks.recovery separate flat rfl stop fits start run f mem
  have sources := fun flat => And.intro (emitters_steady checks.constants checks.silent p.single flat rfl listed fits start run f mem)
    (meters_steady checks.rates.rates checks.silent flat rfl fits start run f mem)
  have good : Monitored r.net f.node f.input := by
    cases telemetry : r.HPCC with
    | true => exact monitored_metered p checked telemetry rfl start run f mem
    | false => exact monitored p checked telemetry rfl start run f mem
  have links := fun flat off => linked p checked flat off rfl stop start run f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent called pending eq time
  subst parent eq
  cases role with
  | host =>
    exact host_step p.single checked.controlled separate (occurs sync member)
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) hears sound recovers (staged mem) (phased sync pending) sources checks.constants
      (fun kind _ _ came => brought_sized listed fits sync pending kind came) links p.routed.classed (Start.Passed.flow_of p) (time.trans_eq stop) called
  | switch => exact switch_step (port sync member pending) (phased sync pending) p.routed.classed good called

end DispatchProof.OnSpec
