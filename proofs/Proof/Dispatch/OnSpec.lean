import Proof.Dispatch.OnSpec.Checked
import Proof.Dispatch.OnSpec.AdaptiveGroup
import Proof.Dispatch.OnSpec.HpccReceiver
import Proof.Dispatch.OnSpec.MeteredTakes
import Proof.Dispatch.OnSpec.RoceReceiver
import Proof.Dispatch.OnSpec.SourceStep
import Proof.Dispatch.OnSpec.SwitchSound
import Proof.Dispatch.OnSpec.SwitchStep
import Proof.Dispatch.OnSpec.Tally
import Proof.Dispatch.OnSpec.TcpAck
import Proof.Dispatch.OnSpec.TcpFirst
import Proof.Dispatch.OnSpec.TcpReceiver
import Proof.Dispatch.OnSpec.BbrDeparture
import Proof.Dispatch.OnSpec.TcpTimeout

/-! # Each step of a run and the specification of its protocol

`OnSpec` has one constructor for each kind of step: the step is the one of the specification. A receiver has a row for each protocol. The
queue pairs of the four transports RoCE with Go-back-N, RoCE with selective recovery, HPCC and Swift share one row for each operation: the turn
at the card, the tick, the timeout and the feedback. In such a row the step of the pair is the one of the specification of its own transport
(`PairFrames`, `PairTicks`, `PairExpires`, `PairAnswers`). `steps_on_spec` says that every step of a run without Swift has a row.
[SwiftRun.lean](OnSpec/SwiftRun.lean) has the same for a run with Swift.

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
  | tcpTimeout {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (unpaired : ¬HostArm.PairTimed r.image r.values.loaded a) (row : TcpTimeout a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A departure event of a TCP sender with BBR is due. -/
  | bbrDeparts {id slot a mark input res} (on : a.kind = .PacingTimer) (owned : HostArm.TimedBy r.image r.values.loaded .TcpPacingTimer a)
      (row : BbrDeparts r.image a mark seq input res) : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a Go-back-N receiver. -/
  | roceData {id slot a mark input res} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (row : RoceData r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a receiver with selective recovery. -/
  | selectiveData {id slot a mark input res} (on : a.kind = .RemoteArrival) (flat : Unstaged r.net) (row : SelectiveSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A source with a constant rate sends a packet. -/
  | constantSends {id slot a mark input res} (on : a.kind = .PacketArrival) (row : ConstantSends r.net r.brings r.values.marks r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A segment arrives at a TCP receiver of a host with stages. Its bytes may count for a stage. -/
  | stagedSegment {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An acknowledgment arrives at a TCP sender with SACK, with or without blocks. If it ends the flow, the end counts at the stages that
      list the flow. -/
  | sackAcked {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : SackAcked r.net r.values.content r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- An acknowledgment arrives at a TCP sender with BBR. If it ends the flow, the end counts at the stages that list the flow. -/
  | bbrAcked {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : BbrAcked r.net r.values.content r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The header of a cut packet arrives at a receiver with selective recovery, which answers it with a NACK. -/
  | trimmedSegment {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : TrimmedSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The last acknowledgment of a TCP flow arrives at a host with stages, and counts at the stages that list the flow. -/
  | stagedAck {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : StagedAck r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a Go-back-N receiver of a host with stages. Its bytes may count for a stage. -/
  | stagedRoce {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedRoce r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- RoCE data arrives at a receiver with selective recovery of a host with stages. Its bytes may count for a stage. -/
  | stagedSelectiveData {id slot a mark input res} (on : a.kind = .RemoteArrival) (staged : ¬Unstaged r.net) (row : StagedSelectiveSegment r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- HPCC data arrives at its receiver. Its bytes may count for a stage. -/
  | hpccData {id slot a mark input res} (on : a.kind = .RemoteArrival) (telemetry : r.HPCC = true) (row : HpccSegment r.net r.values.content r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A notice of another rank in the server arrives, and counts at the stages that list its flow. -/
  | stageNotice {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : StageNotice r.net r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timer of a compute stage or of a message inside a server is due. -/
  | stageTimer {id slot a mark input res} (on : a.kind = .PacingTimer) (unpaired : ¬HostArm.Ticks r.image a) (row : StageTimer r.net r.values.timed a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Feedback arrives at a queue pair. If it ends the flow, the end counts at the stages that list the flow. -/
  | pairReply {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : PairReply r.net r.values.content r.values.carried a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The tick of a queue pair is due. -/
  | pairTick {id slot a mark input res} (on : a.kind = .PacingTimer) (row : PairTick r.image r.net a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timeout of a queue pair is due. -/
  | pairTimeout {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : PairTimeout r.image r.net a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timeout of a queue pair is out of date, because the pair has replaced or removed it. -/
  | pairStale {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : PairStale r.image a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Feedback arrives that no transport of the host reads. The host counts it. -/
  | tally {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : Tally r.HPCC r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The card of the host takes a sender, which builds its next packet and sends it. -/
  | hostTurns {id slot a mark input res} (on : a.kind = .TxReady) (row : HostTurns r (fun _ d => d) a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The card of the host takes the first packet of the queue whose class is not paused. -/
  | hostSends {id slot a mark input res} (on : a.kind = .TxReady) (row : HostSends r r.port a seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A pause or resume frame arrives at a host, and the host asks its card if a class is released. -/
  | hostCommand {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : HostCommanded r.values.content a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A credit return arrives at a host, and the host asks its card. -/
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
  /-- A switch serves a packet in a run with HPCC. A port with telemetry on a forward HPCC route counts and stamps it (`Counts`). `controls`: the
      port has no trimming beside PFC or telemetry (`sack::validate` refuses it), so no cut packet waits behind a pause frame. -/
  | stampedSends {id slot a mark input res} (on : a.kind = .TxReady) (telemetry : r.HPCC = true)
      (step : SwitchStep r a mark seq input res) (row : StampedSends (pathsOf r.values.chosen) r.values.carried a input res)
      (controls : ∀ q, input.privateState.rest.queues = [q] → SwitchArm.Compatible q.pfc) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A packet arrives at a switch in a run with HPCC, with its record. -/
  | recordedTakes {id slot a mark input res} (on : a.kind = .RemoteArrival) (telemetry : r.HPCC = true)
      (step : SwitchStep r a mark seq input res) (row : RecordedTakes (pathsOf r.values.chosen) r.values.content r.values.carried a mark input res) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- WFQ completes a packet at a switch. -/
  | switchEnds {id slot a mark input res} (on : a.kind = .TxComplete)
      (step : SwitchStep r a mark seq input res) (row : SwitchEnds a input res) : OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- Each queue of a physical switch has its own policy and discipline. -/
  | switchPorts {id slot a mark input res} (many : input.privateState.rest.queues.length ≠ 1)
      (row : Grouped r a mark seq input res) : OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩
  /-- A step of a host without protocol work. -/
  | hostIdle {id slot a mark input res} (why : Rests r a mark seq input res) :
      OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A step of a switch without protocol work. For `controls` see `stampedSends`. -/
  | switchIdle {id slot a mark input res} (step : SwitchStep r a mark seq input res) (why : SwitchRests a input)
      (same : res.nextState.privateState.rest = input.privateState.rest)
      (controls : ∀ q, input.privateState.rest.queues = [q] → SwitchArm.Compatible q.pfc) :
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩

/-- **The step is the one that a row fixes**, with the number `seq` that the event counter of the LP has. The keys of the events that the step sends
    begin at this number. -/
def Numbered (row : U64 → Frame Rows → Prop) (f : Frame Rows) : Prop := ∃ seq : U64, seq.val = f.input.privateState.cursor ∧ row seq f

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {h : model.TransitionHandler}

/-- **A wake-up at a host** is the turn of a sender, the start of a queued packet, or a step without protocol work. -/
theorem wake_step {write} (writes : HeaderWrites write) {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (now : OccursAt r.net slot input.privateState.rest) (old : HostStands r.net input.privateState.rest)
    (call : Wakes r.image write (pathsOf r.values.chosen) (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    a.kind = .TxReady ∧ (HostTurns r write a seq input res ∨ HostSends r (writing write r.port) a seq input res ∨ Rests r a mark seq input res) := by
  rcases call with ⟨_, call⟩ | ⟨queue, call⟩
  · have turn := turns_of writes now (fun at' => old.senders.waits at') call
    have ready : a.kind = .TxReady := by obtain ⟨_, _, _, _, _, _, _, _, _, _, turn, _⟩ := turn; exact turn.ready
    exact ⟨ready, .inl turn⟩
  · exact ⟨serves_ready call, .inr (sends_of now (fun p is => queue ⟨p, is⟩) call)⟩

/-- **Each call at a host is a step of a specification.** -/
theorem host_step {input : RoleState Rows .host} {res : TransitionResult Rows .host} (one : OneSender r.net) (joined : Joined r.net)
    (all : Controlled r.net) (staffed : Staffed r.net) (now : OccursAt r.net slot input.privateState.rest)
    (old : HostStands r.net input.privateState.rest) (heeds : Heeds r a input.privateState.rest)
    (hears : Listens r.net input.privateState.rest.state.tcp_receivers) (telemetry : r.HPCC = true → Receiving input.privateState.rest.state)
    (data : a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → kindOf d.kind = .data)
    (branch : handler h = (NodeKind.host, EventProof.kind a.kind)) (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  have kind := congrArg Prod.snd branch
  cases h with
  | HostTxReady =>
    have step := wake_step unwritten now old (by rw [writing_none]; exact call)
    rw [writing_none] at step
    obtain ⟨ready, row | row | why⟩ := step
    exacts [.hostTurns ready row, .hostSends ready row, .hostIdle why]
  | HostTxComplete => exact .hostIdle (host_finishes call)
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    have follows := queued_follows call
    obtain ⟨t, d, b, came, source, planned⟩ := call.does
    have kind : a.kind = .PacketArrival := kind_injective kind.symm
    have does := source
    cases source with
    | preloaded alone count => exact .hostIdle (.preloaded kind t d _ came alone count (planned ▸ follows))
    | constant found plain =>
      exact .constantSends kind (constant_sends now old (heeds.fresh kind) came (data kind t d came) (heeds.sized kind t d came) does found plain
        planned follows)
    | tcp found is | sack found is | paced found is => exact .tcpFirst kind (tcp_first now.occurs came does is found planned follows)
  | HostRetransmissionTimeout =>
    have due : a.kind = .RetransmissionTimeout := kind_injective kind.symm
    rcases call with ⟨_, call⟩ | ⟨unpaired, p, q, busy, marks, _, _, plan, call⟩
    · rcases pair_timeout now old call with row | row
      exacts [.pairTimeout due row, .pairStale due row]
    · rcases tcp_timeout (seq := seq) (res := res) now.occurs one call.does (queued_follows call) with row | ⟨none', follows⟩
      exacts [.tcpTimeout due unpaired row, .hostIdle (.stale due unpaired none' follows)]
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    have follows := answered_follows call
    have told := heeds.told call.remote
    have pairs : ∀ {hears : Hears}, (∀ {packet hops sel link position g o}, hears r.net packet hops sel link position g a o →
        roceHears r.net packet hops sel link position g a o ∨ selectiveHears r.net packet hops sel link position g a o ∨
          hpccHears r.net packet hops sel link position g a o ∨ swiftHears r.net packet hops sel link position g a o) →
        pairReplies r.values.content r.values.carried hears .host input a plan timer → OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ :=
      fun which does => .pairReply call.remote ⟨plan, timer, pair_plans now one joined told old (heeds.quiet call.remote) which does, follows⟩
    obtain ⟨kind, does⟩ : hostReplies r.HPCC r.values.content r.values.carried .host input a plan timer := call.does
    cases kind with
    | plain =>
      obtain ⟨packet, count, brings, plain, counts, rfl, rfl⟩ := does
      exact .hostIdle (.delivered call.remote packet count brings plain counts ⟨follows.state, follows.sends, follows.cancels⟩)
    | plainFeedback => exact .tally call.remote (tally now does follows)
    | tcpAck =>
      rcases staged_ack now one joined all old does follows with row | row
      exacts [.tcpAck call.remote row, .stagedAck call.remote row]
    | sackAck =>
      rcases sack_acked now one joined old does follows with row | row
      exacts [.sackAcked call.remote row, .bbrAcked call.remote row]
    | header => exact .trimmedSegment call.remote (trimmed_segment now does follows)
    | tcpData =>
      by_cases flat : Unstaged r.net
      · exact .tcpSegment call.remote flat (tcp_segment now told hears does follows (now.unstaged flat))
      · exact .stagedSegment call.remote flat (staged_segment now one joined told old hears does follows)
    | roceData =>
      by_cases flat : Unstaged r.net
      · exact .roceData call.remote flat (roce_data flat now does follows)
      · exact .stagedRoce call.remote flat (staged_roce now one joined old does follows)
    | roceFeedback => exact pairs .inl does
    | selectiveData =>
      by_cases flat : Unstaged r.net
      · exact .selectiveData call.remote flat (selective_segment flat now old.receivers does follows)
      · exact .stagedSelectiveData call.remote flat (staged_selective_segment now one joined old does follows)
    | selectiveFeedback => exact pairs (.inr ∘ .inl) does
    | hpccData => exact .hpccData call.remote does.1 (hpcc_segment now one joined old (telemetry does.1) does.2 follows)
    | hpccFeedback => exact pairs (.inr ∘ .inr ∘ .inl) does.2
    | notice => exact .stageNotice call.remote (stage_notice now one joined old does follows)
    | pause => exact .hostCommand call.remote (host_commanded old.gates call.remote (heeds.phase' call.remote) does follows)
    | credit => exact .hostRefund call.remote (host_refunded does follows)
  | HostPacingTimer =>
    have kind : a.kind = .PacingTimer := kind_injective kind.symm
    rcases call with ⟨owned, call⟩ | ⟨_, call⟩
    · exact .bbrDeparts kind owned (bbr_departs call)
    rcases call with ⟨_, call⟩ | ⟨unpaired, p, q, busy, marks, _, _, plan, call⟩
    · exact .pairTick kind (pair_tick now old call)
    have follows := queued_follows call
    obtain ⟨own, b, mark, does, rfl⟩ := call.does
    cases does with
    | compute carries known data' does =>
      exact .stageTimer kind unpaired (stage_timer now one joined staffed old known (fun no => by cases no) does follows)
    | message carries known notice does =>
      exact .stageTimer kind unpaired (stage_timer now one joined staffed old known (fun _ => now.gated one (heeds.noticed kind carries _ known notice)) does follows)
  | _ => cases congrArg Prod.fst branch

/-- **Each call at a switch.** -/
theorem switch_step {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} (port : Port a.key.time_ns.val input)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind)) (classes : SwitchArrive.Classed r.net)
    (good : Monitored r.net ⟨id, .switch, slot⟩ input)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := by
  have step := switch_whole port.layout (by obtain ⟨q, one⟩ := port.single; rw [one]; rfl) call
  cases telemetry : r.HPCC with
  | true =>
    rcases metered_step telemetry port phase classes good call with ⟨ready, row⟩ | ⟨remote, row⟩ | ⟨sent, row⟩ | ⟨why, same⟩
    exacts [.stampedSends ready telemetry step row port.lined.controls, .recordedTakes remote telemetry step row, .switchEnds sent step row, .switchIdle step why same port.lined.controls]
  | false =>
  have serve : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := fun call => by
    have ready := serves_ready call
    rcases kinds telemetry input.privateState.rest with plain | plain | plain
    · rcases switch_sends port plain call with row | ⟨why, same⟩
      exacts [.switchSends ready plain step row, .switchIdle step why same port.lined.controls]
    · rcases metered_sends port plain (good.1 ▸ classes) good.2 call with row | ⟨why, same⟩
      exacts [.meteredSends ready plain step row, .switchIdle step why same port.lined.controls]
    · rcases credit_sends port plain call with row | ⟨why, same⟩
      exacts [.creditSends ready plain step row, .switchIdle step why same port.lined.controls]
  have complete : Completes r.image (ports finishing) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      OnSpec r seq ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ := fun call => by
    rcases switch_ends port call with row | ⟨why, same⟩
    exacts [.switchEnds (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind) step row, .switchIdle step why same port.lined.controls]
  rcases at_switch_one port.layout call with call | call | call
  · exact serve call
  · exact complete call
  · have remote : a.kind = .RemoteArrival := by obtain ⟨_, _, _, _, _, call⟩ := call; exact call.remote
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

/-- **Every step of a run without Swift is the step of its specification.** `stands` is what the run keeps at its hosts (`stands_in`). -/
theorem steps_on_spec {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode}
    {c : Containers HeapT M A} {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (checks : Checked im)
    (own : r.net = im) (flag : scalar.image_has_hpcc im = ok r.HPCC) (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after)
    (grouped : GroupedFrames r frames)
    (stands : ∀ {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames →
        HostStands im input.privateState.rest ∧ Heeds r a input.privateState.rest) :
    ∀ f ∈ frames, Numbered (OnSpec r) f := by
  subst own
  intro f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called, number⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  have hears := listens checked rfl fits start run f mem
  have good : Monitored r.net f.node f.input := by
    cases telemetry : r.HPCC with
    | true => exact monitored_metered p checked telemetry rfl start run f mem
    | false => exact monitored p checked telemetry rfl start run f mem
  have telemetry := fun on : r.HPCC = true => receiving (checks.hpcc (on ▸ flag)).receiving start run f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent branch called pending eq
  subst parent
  refine ⟨seq, number, ?_⟩
  cases role with
  | host =>
    obtain ⟨old, heeds⟩ := stands mem
    subst eq
    exact host_step p.single checks.stages.joined checked.controlled checks.stages.staffed (occurs sync member) old heeds hears telemetry
      (fun kind _ _ came => (brought_sized listed fits sync pending kind came).1)
      branch called
  | switch =>
    cases layout : input.privateState.layout with
    | none =>
      subst eq
      exact switch_step (port sync member pending layout) (phased sync pending) p.routed.classed good called
    | some _ =>
      obtain ⟨many, row⟩ := grouped mem layout called
      exact .switchPorts many row

end DispatchProof.OnSpec
