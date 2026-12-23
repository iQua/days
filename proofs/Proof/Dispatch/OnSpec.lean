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
import Proof.Dispatch.OnSpec.SwitchStep
import Proof.Dispatch.OnSpec.HostControl
import Proof.Dispatch.OnSpec.SelectiveRows
import Proof.Dispatch.OnSpec.Tally
import Proof.Dispatch.OnSpec.StageRate
import Proof.Dispatch.OnSpec.StageRoce
import Proof.Dispatch.OnSpec.StageRows
import Proof.Dispatch.OnSpec.StageSelective
import Proof.Dispatch.OnSpec.MeteredTakes
import Proof.Dispatch.OnSpec.MeteredHost
import Proof.Dispatch.OnSpec.StageSourceIds
import Proof.Dispatch.OnSpec.HpccReply
import Proof.Dispatch.OnSpec.HpccTimers
import Proof.Dispatch.OnSpec.Checked

/-! # Each step of a run and the specification of its protocol

`OnSpec` has one constructor for each protocol and role: the step is the one of the specification. `steps_on_spec` says that every step
of a run without Swift is one of them. [SwiftRun.lean](OnSpec/SwiftRun.lean) has the same for a run with Swift. There
the shared handlers of the two timers also serve Swift senders, so `host_step` names this case (`SwiftTimer`).

Each row names its event and what must hold before the step. A step without protocol work is `hostIdle` or `switchIdle`, and both ask that no
protocol has a step due. So a due timer or a packet that the host ignores has no row ([WrongSteps.lean](OnSpec/WrongSteps.lean)). A row fixes the
state after the step, the events that the step sends and the timer that it cancels. [ASSUMPTIONS.md](ASSUMPTIONS.md) lists the fields that a row
leaves free.

[RenoRun.lean](../Accept/RenoRun.lean) is a concrete run that meets every hypothesis. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type}

/-- **The step is the step of its specification.** -/
inductive OnSpec (r : Setting HeapT M A Y) (seq : U64) : Frame Rows → Prop
  /-- Reno, CUBIC or DCTCP takes an acknowledgment. -/
  | tcpAck {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : TcpAck r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A TCP sender sends its first segment. -/
  | tcpFirst {id slot a mark input res} (on : a.kind = .PacketArrival) (row : TcpFirst r.net r.brings r.values.marks r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A segment arrives at a TCP receiver. -/
  | tcpSegment {id slot a mark input res} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (row : TcpSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timer of a TCP sender is due. -/
  | tcpTimeout {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : TcpTimeout a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Data arrives at the notification point of DCQCN. -/
  | dcqcnData {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : DcqcnData r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A congestion notification arrives at a DCQCN source. -/
  | dcqcnCnp {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : DcqcnCnp r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a DCQCN source is due. -/
  | dcqcnTick {id slot a mark input res} (on : a.kind = .PacingTimer) (row : DcqcnTick r.net r.values.timed a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a Go-back-N receiver. -/
  | roceData {id slot a mark input res} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (row : RoceData r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A Go-back-N sender takes an acknowledgment or a NACK. -/
  | roceAck {id slot a mark input res} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (row : RoceAck r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Go-back-N sender is due. -/
  | roceTimeout {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : RoceTimeout r.net a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Go-back-N sender is out of date. -/
  | roceExpired {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (why : Expired r.image a input)
      (same : Fires input a seq input.privateState.rest [] res) : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a Go-back-N sender is due. -/
  | roceTick {id slot a mark input res} (on : a.kind = .PacingTimer) (row : RoceTick r.HPCC r.net a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An ACK or a NACK arrives at a sender with selective recovery. -/
  | selectiveReply {id slot a mark input res} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (row : SelectiveReply r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a sender with selective recovery is due. -/
  | selectiveTimeout {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : SelectiveTimeout r.net a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a sender with selective recovery is out of date. -/
  | selectiveExpired {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (why : SelectiveExpired r.image a input)
      (same : Fires input a seq input.privateState.rest [] res) : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a sender with selective recovery is due. -/
  | selectiveTick {id slot a mark input res} (on : a.kind = .PacingTimer) (row : SelectiveTick r.net a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a receiver with selective recovery. -/
  | selectiveData {id slot a mark input res} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (row : SelectiveSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A source with a constant rate sends a packet. -/
  | constantSends {id slot a mark input res} (on : a.kind = .PacketArrival) (row : ConstantSends r.net r.brings r.values.marks r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a token bucket source is due. -/
  | rateTick {id slot a mark input res} (on : a.kind = .PacingTimer) (row : RateTick r.net r.values.timed (tokenFlow r.image a) a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A segment arrives at a TCP receiver of a host with stages. Its bytes may count for a stage. -/
  | stagedSegment {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The last acknowledgment of a TCP flow arrives at a host with stages, and counts at the stages that list the flow. -/
  | stagedAck {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : StagedAck r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a Go-back-N receiver of a host with stages. Its bytes may count for a stage. -/
  | stagedRoce {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedRoce r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A Go-back-N sender of a host with stages takes an acknowledgment or a NACK. The end of its flow counts at the stages that
      list it. -/
  | stagedRoceAck {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedRoceAck r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a receiver with selective recovery of a host with stages. Its bytes may count for a stage. -/
  | stagedSelectiveData {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedSelectiveSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An ACK or a NACK arrives at a sender with selective recovery of a host with stages. The end of its flow counts at the stages
      that list it. -/
  | stagedSelectiveReply {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedSelectiveReply r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- HPCC data arrives at its receiver. Its bytes may count for a stage. -/
  | hpccData {id slot a mark input res} (on : a.kind = .RemoteArrival) (telemetry : r.HPCC = true) (row : HpccSegment r.net r.values.content r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An acknowledgment or a NACK arrives at an HPCC sender. The end of its flow may count for a stage. -/
  | hpccAck {id slot a mark input res} (on : a.kind = .RemoteArrival) (telemetry : r.HPCC = true) (row : StagedHpccAck r.net r.values.content r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of an HPCC sender is due. -/
  | hpccTick {id slot a mark input res} (on : a.kind = .PacingTimer) (row : HpccTick r.net a mark seq input res) : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of an HPCC sender is due. -/
  | hpccTimeout {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : HpccTimeout r.net a seq input res) : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An HPCC sender ignores a timer that is out of date. -/
  | hpccExpired {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (why : HpccExpired r.image a input) (same : Fires input a seq input.privateState.rest [] res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A notice of another rank in the server arrives, and counts at the stages that list its flow. -/
  | stageNotice {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : StageNotice r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timer of a compute stage or of a message inside a server is due. -/
  | stageTimer {id slot a mark input res} (on : a.kind = .PacingTimer) (row : StageTimer r.net r.values.timed a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Feedback arrives that no transport of the host reads. The host counts it. -/
  | tally {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : Tally r.HPCC r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A host sends a packet. -/
  | hostSends {id slot a mark input res} (on : a.kind = .TxReady) (row : HostSends r r.port a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A host with credits sends a packet and pays for it. -/
  | hostPays {id slot a mark input res} (on : a.kind = .TxReady) (off : r.HPCC = false) (row : HostPays r r.port a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The same in a run with HPCC, where a reply takes its record along. -/
  | recordedPays {id slot a mark input res} (on : a.kind = .TxReady) (telemetry : r.HPCC = true) (row : RecordedPays r a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A pause or resume frame arrives at a host, and pairs that waited for the link may start again. -/
  | hostCommand {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : HostCommanded r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A credit return arrives at a host, and pairs that waited for credits may start again. -/
  | hostRefund {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : HostRefunded r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- FIFO, static priority, WFQ, DRR or WRR serves a packet at a switch. -/
  | switchSends {id slot a mark input res} (on : a.kind = .TxReady) (port : Plain r.HPCC input.privateState.rest)
      (step : SwitchStep r a mark seq input res) (row : SwitchSends input res) : OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- TailDrop or ECN decides on an arriving packet, and the discipline gives it its place. -/
  | switchTakes {id slot a mark input res} (on : a.kind = .RemoteArrival) (port : Plain r.HPCC input.privateState.rest)
      (step : SwitchStep r a mark seq input res) (row : SwitchTakes r.values.content a mark input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A packet arrives at a port with pause frames. The monitor of its incoming link counts it and may ask for a pause frame. -/
  | meteredTakes {id slot a mark input res} (on : a.kind = .RemoteArrival) (port : Metered r.HPCC input.privateState.rest)
      (step : SwitchStep r a mark seq input res) (row : MeteredTakes (pathsOf r.values.chosen) r.values.content a mark input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A port with pause frames serves a packet of an open class. Its monitor may ask for a resume frame. -/
  | meteredSends {id slot a mark input res} (on : a.kind = .TxReady) (port : Metered r.HPCC input.privateState.rest)
      (step : SwitchStep r a mark seq input res) (row : MeteredSends (pathsOf r.values.chosen) a input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A pause or resume frame arrives at a switch. -/
  | switchCommand {id slot a mark input res} (on : a.kind = .RemoteArrival) (off : r.HPCC = false)
      (step : SwitchStep r a mark seq input res) (row : Commanded r.values.content a input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A packet arrives at a port with credits and reserves its units. -/
  | creditTakes {id slot a mark input res} (on : a.kind = .RemoteArrival) (port : Funded r.HPCC input.privateState.rest)
      (step : SwitchStep r a mark seq input res) (row : CreditTakes (pathsOf r.values.chosen) r.values.content a mark input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A port with credits serves a packet and pays for it, and may return the credits of the packet. -/
  | creditSends {id slot a mark input res} (on : a.kind = .TxReady) (port : Funded r.HPCC input.privateState.rest)
      (step : SwitchStep r a mark seq input res) (row : CreditSends (pathsOf r.values.chosen) a input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A credit return arrives at a switch. -/
  | switchRefund {id slot a mark input res} (on : a.kind = .RemoteArrival) (off : r.HPCC = false)
      (step : SwitchStep r a mark seq input res) (row : Refunded r.values.content a input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A switch serves a packet in a run with HPCC. A port with telemetry on a forward HPCC route counts and stamps it (`Counts`). -/
  | stampedSends {id slot a mark input res} (on : a.kind = .TxReady) (telemetry : r.HPCC = true)
      (step : SwitchStep r a mark seq input res) (row : StampedSends (pathsOf r.values.chosen) r.values.carried a input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A packet arrives at a switch in a run with HPCC, with its record. -/
  | recordedTakes {id slot a mark input res} (on : a.kind = .RemoteArrival) (telemetry : r.HPCC = true)
      (step : SwitchStep r a mark seq input res) (row : RecordedTakes (pathsOf r.values.chosen) r.values.content r.values.carried a mark input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- WFQ completes a packet at a switch. -/
  | switchEnds {id slot a mark input res} (on : a.kind = .TxComplete)
      (step : SwitchStep r a mark seq input res) (row : SwitchEnds a input res) : OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A step of a host without protocol work. -/
  | hostIdle {id slot a mark input res} (why : Rests r a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A step of a switch without protocol work. -/
  | switchIdle {id slot a mark input res} (step : SwitchStep r a mark seq input res) (why : SwitchRests a input)
      (same : res.nextState.privateState.rest = input.privateState.rest) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩

/-- **The step is the one that a row fixes**, with the number `seq` that the event counter of the LP has. The keys of the events that the step sends
    begin at this number. -/
def Numbered (row : U64 → Frame Rows → Prop) (f : Frame Rows) : Prop := ∃ seq : U64, seq.val = f.input.privateState.cursor ∧ row seq f

/-- A pacing timer or a retransmission timer of a Swift sender fires. -/
def SwiftTimer (image : SimulationImage Rows) (a : Raw) (input : RoleState Rows .host) : Prop :=
  (a.kind = .PacingTimer ∨ a.kind = .RetransmissionTimeout) ∧ SwiftSender input.privateState.rest (tokenFlow image a)

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {h : model.TransitionHandler}

/-- The model has each kind of event of the engine. -/
theorem raised {k k' : event.EventKind} (same : EventProof.kind k' = EventProof.kind k) : k = k' := by
  cases k <;> cases k' <;> simp_all [EventProof.kind]

/-- **The state of a host with stages**, as each run keeps it (`shipped_sided` and `shipped_meters`, or `swift_sided` and
    `swift_meters`). -/
def StagedState (net : image.SimulationImage) (id slot : Nat) (input : RoleState Rows .host) : Prop :=
  Joined net ∧ Staffed net ∧ Meters net ⟨id, .host, slot⟩ input ∧
    ∃ s₀, net.host_states.val[slot]? = some s₀ ∧ Sided net s₀ input.privateState.rest

/-- **Each call at a host** is a step of a specification, or it is a timer of a Swift sender. -/
theorem host_step {input : RoleState Rows .host} {res : TransitionResult Rows .host} (one : OneSender r.net) (all : Controlled r.net)
    (separate : Edges.Separate r.net) (now : OccursAt r.net slot input.privateState.rest) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (hears : Listens r.net input.privateState.rest.state.tcp_receivers)
    (staged : StagedState r.net id slot input) (telemetry : r.HPCC = true → Receiving input.privateState.rest.state) (links : HostLinks r.net ⟨id, .host, slot⟩ input)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (begun : Sourcing r.net ⟨id, .host, slot⟩ input (wire a mark)) (constants : ConstantsAll r.net)
    (sized : a.kind = .PacketArrival → ∀ time d, r.brings a = some (time, d) → kindOf d.kind = .data ∧ (Given r.net (factsOf d) ∨ Edges.Fits r.net (factsOf d)))
    (clocked : a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.flow.val = tokenFlow r.image a)
    (classes : SwitchArrive.Classed r.net)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ SwiftTimer r.image a input := by
  obtain ⟨joined, staffed, rated, s₀, first, side⟩ := staged
  have sound := side.senders (id := id) first
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ SwiftTimer r.image a input := fun call => by
    have kind := serves_ready call
    by_cases free : Creditless r.HPCC input.privateState.rest
    · rcases host_sends free call with row | why
      exacts [.inl (.hostSends kind row), .inl (.hostIdle why)]
    · cases telemetry : r.HPCC with
      | true =>
        rcases recorded_pays telemetry free call with row | why
        exacts [.inl (.recordedPays kind telemetry row), .inl (.hostIdle why)]
      | false =>
        rcases host_pays telemetry free call with row | why
        exacts [.inl (.hostPays kind telemetry row), .inl (.hostIdle why)]
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ SwiftTimer r.image a input := by
    exact fun call => .inl (.hostIdle (host_finishes call))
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
    | preloaded alone count => exact .inl (.hostIdle (.preloaded kind t d _ came alone count (planned ▸ queued_follows call)))
    | constant found plain =>
      exact .inl (.constantSends kind (begun_sends constants one now begun kind came (sized kind t d came) does found plain planned
        (queued_follows call)))
    | tcp found is =>
      exact .inl (.tcpFirst kind (tcp_first now.occurs came does is found planned (queued_follows call)))
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨unpaired, p, q, busy, marks, _, _, plan, call⟩
    · rcases roce_timeout now sound call with row | ⟨why, same⟩ | other
      · exact .inl (.roceTimeout call.2.2.1 row)
      · exact .inl (.roceExpired call.2.2.1 why same)
      · rcases selective_timeout_row one now (side.recovering (id := id)) call other with row | ⟨why, same⟩ | other
        · exact .inl (.selectiveTimeout call.2.2.1 row)
        · exact .inl (.selectiveExpired call.2.2.1 why same)
        rcases hpcc_timeout one now sound call other with row | ⟨why, same⟩ | other
        exacts [.inl (.hpccTimeout call.2.2.1 row), .inl (.hpccExpired call.2.2.1 why same), .inr ⟨.inr call.2.2.1, other⟩]
    · have result := call.result
      rcases tcp_timeout (seq := seq) (res := res) now.occurs one call.does (queued_follows call)
        with row | ⟨none', follows⟩
      · exact .inl (.tcpTimeout (raised (congrArg Prod.snd call.branch)) row)
      · exact .inl (.hostIdle (.stale (raised (congrArg Prod.snd call.branch)) unpaired none' follows))
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    have result := call.result
    have follows := answered_follows call
    obtain ⟨kind, does⟩ : hostReplies r.HPCC r.values.content r.values.carried .host input a plan timer := call.does
    cases kind with
    | plain =>
      obtain ⟨packet, count, brings, plain, unwatched, counts, rfl, rfl⟩ := does
      exact .inl (.hostIdle (.delivered call.remote packet count brings plain unwatched counts ⟨follows.state, follows.sends, follows.cancels⟩))
    | plainFeedback => exact .inl (.tally call.remote (tally now does follows))
    | dcqcn => exact .inl (.dcqcnData call.remote (dcqcn_data does follows))
    | tcpAck =>
      rcases staged_ack now one joined all side.within does follows with row | row
      exacts [.inl (.tcpAck call.remote row), .inl (.stagedAck call.remote row)]
    | tcpData =>
      by_cases flat : Unstaged r.net
      · exact .inl (.tcpSegment call.remote flat (tcp_segment now (told call.remote) hears does follows (now.unstaged flat)))
      exact .inl (.stagedSegment call.remote flat (staged_segment now one joined (told call.remote) hears does follows))
    | roceData =>
      by_cases flat : Unstaged r.net
      · exact .inl (.roceData call.remote flat (roce_data flat now does follows))
      exact .inl (.stagedRoce call.remote flat (staged_roce now one joined does follows))
    | roceFeedback =>
      by_cases flat : Unstaged r.net
      · exact .inl (.roceAck call.remote flat (roce_ack flat separate now (told call.remote) sound does follows))
      exact .inl (.stagedRoceAck call.remote flat (staged_roce_ack one joined separate now first (told call.remote) side does follows))
    | cnp =>
      exact .inl (.dcqcnCnp call.remote (dcqcn_cnp now sound does follows))
    | selectiveData =>
      by_cases flat : Unstaged r.net
      · exact .inl (.selectiveData call.remote flat (selective_segment flat now side.pairs.receivers does follows))
      exact .inl (.stagedSelectiveData call.remote flat (staged_selective_segment now one joined side does follows))
    | selectiveFeedback =>
      by_cases flat : Unstaged r.net
      · exact .inl (.selectiveReply call.remote flat (selective_reply flat now (side.recovering (id := id)) does follows))
      exact .inl (.stagedSelectiveReply call.remote flat (staged_selective_reply one joined now side does follows))
    | hpccData => exact .inl (.hpccData call.remote does.1 (hpcc_segment now one joined (telemetry does.1) does.2 follows))
    | hpccFeedback => exact .inl (.hpccAck call.remote does.1 (staged_hpcc_ack one joined now first side does.2 follows))
    | notice => exact .inl (.stageNotice call.remote (stage_notice now one joined does follows))
    | pause =>
      exact .inl (.hostCommand call.remote (host_commanded flowed first side (links s₀ first) now call.remote (by rw [phase, call.remote]; rfl) does follows))
    | credit =>
      exact .inl (.hostRefund call.remote (host_refunded classes flowed first side (links s₀ first) now does follows))
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    have result := call.result
    have follows := queued_follows call
    have kind := raised (k := a.kind) (k' := .PacingTimer) (congrArg Prod.snd call.branch)
    obtain ⟨own, b, mark, does, rfl⟩ := call.does
    cases does with
    | pair _ named does =>
      rcases roce_tick now sound does follows with row | other
      · exact .inl (.roceTick kind row)
      · rcases selective_tick (H := true) one now sound flowed side.recovering does follows other with row | other
        · exact .inl (.selectiveTick kind row)
        rcases hpcc_tick one now sound does follows other with row | other
        · exact .inl (.hpccTick kind row)
        · rw [named] at other; exact .inr ⟨.inl kind, other⟩
    | source later known data does =>
      have ⟨source, position, g, o, g', next, sourced, mine, at', steps, own, born⟩ := does
      cases source with
      | Compute => exact steps.elim
      | Rate => subst own born; exact .inl (.rateTick kind (rate_tick now rated known data (clocked kind later _ known) mine at' steps follows))
      | Dcqcn => subst own born; exact .inl (.dcqcnTick kind (dcqcn_tick known now sound time at' steps follows))
    | compute _ known _ _ does | message _ known _ does =>
      exact .inl (.stageTimer kind (stage_timer now one joined staffed side.within known does follows))
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- **Each call at a switch.** -/
theorem switch_step {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} (port : Port a.key.time_ns.val input)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind)) (classes : SwitchArrive.Classed r.net)
    (good : Monitored r.net ⟨id, .switch, slot⟩ input)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  have step := switch_whole call
  cases telemetry : r.HPCC with
  | true =>
    rcases metered_step telemetry port phase classes good call with ⟨ready, row⟩ | ⟨remote, row⟩ | ⟨sent, row⟩ | ⟨why, same⟩
    exacts [.stampedSends ready telemetry step row, .recordedTakes remote telemetry step row, .switchEnds sent step row, .switchIdle step why same]
  | false =>
  have serve : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := fun call => by
    have ready := serves_ready call
    rcases kinds telemetry input.privateState.rest with plain | plain | plain
    · rcases switch_sends port plain call with row | ⟨why, same⟩
      exacts [.switchSends ready plain step row, .switchIdle step why same]
    · rcases metered_sends port plain (good.1 ▸ classes) good.2 call with row | ⟨why, same⟩
      exacts [.meteredSends ready plain step row, .switchIdle step why same]
    · rcases credit_sends port plain call with row | ⟨why, same⟩
      exacts [.creditSends ready plain step row, .switchIdle step why same]
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := fun call => by
    rcases switch_ends port call with row | ⟨why, same⟩
    exacts [.switchEnds (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind) step row, .switchIdle step why same]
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
      exact .switchCommand remote telemetry step (commanded port (by rw [phase, remote]; rfl) good.2 came kind call)
    by_cases credit : ∃ time packet header, r.values.content a.payload.val a.target.val = some (time, packet) ∧
        packet.kind = .CreditReturn header
    · obtain ⟨time, packet, header, came, kind⟩ := credit
      exact .switchRefund remote telemetry step (refunded port came kind call)
    rcases kinds telemetry input.privateState.rest with plain | plain | plain
    · exact .switchTakes remote plain step (switch_takes port plain call)
    · exact (.meteredTakes remote plain step (metered_takes port plain (good.1 ▸ classes) good.2
        (fun time packet came header kind => frame ⟨time, packet, header, came, kind⟩) call))
    · exact (.creditTakes remote plain step (credit_takes port plain
        (fun time packet came header kind => credit ⟨time, packet, header, came, kind⟩) call))

/-- **Every step of a run without Swift is the step of its specification.** -/
theorem steps_on_spec {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode}
    {c : Containers HeapT M A} {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (checks : Checked im) (separate : Edges.Separate im)
    (free : SwiftFree im) (own : r.net = im) (flag : scalar.image_has_hpcc im = ok r.HPCC) (listed : Listed r.image r.values.identity) (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after)
    (staged : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → StagedState im id slot input)
    (begun : ∀ f ∈ frames, Sourcing im f.node f.input f.parent) :
    ∀ f ∈ frames, Numbered (OnSpec r) f := by
  subst own
  intro f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, number⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  have time := Run.within run.serial f mem
  have hears := listens checked rfl fits start run f mem
  have begun := begun f mem
  have good : Monitored r.net f.node f.input := by
    cases telemetry : r.HPCC with
    | true => exact monitored_metered p checked telemetry rfl start run f mem
    | false => exact monitored p checked telemetry rfl start run f mem
  have links := linking p checked checks.recovery separate checks.stages rfl fits (fun mem => (staged mem).2.2.2) start run f mem
  have telemetry := fun on : r.HPCC = true => receiving (checks.hpcc (on ▸ flag)).receiving start run f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent called pending eq time
  subst parent
  refine ⟨seq, number, ?_⟩
  subst eq
  cases role with
  | host =>
    have now := occurs sync member
    have ⟨_, _, _, _, first, _⟩ := staged mem
    refine (host_step p.single checked.controlled separate now
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) hears (staged mem) telemetry links (phased sync pending) begun checks.constants
      (fun kind _ _ came => brought_sized listed fits sync pending kind came) (fun kind later _ known => timed_flow listed sync pending kind later known) p.routed.classed (Start.Passed.flow_of p) (time.trans_eq stop) called).resolve_right
      fun timer => free.here now first timer.2
  | switch => exact switch_step (port sync member pending) (phased sync pending) p.routed.classed good called

end DispatchProof.OnSpec
