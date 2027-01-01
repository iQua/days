import Proof.Dispatch.OnSpec.AdaptiveRun
import Proof.Dispatch.OnSpec
import Proof.Dispatch.OnSpec.StageRun
import Proof.Dispatch.OnSpec.SwiftReceiver
import Proof.Dispatch.OnSpec.SwiftService
import Proof.Dispatch.OnSpec.FalconEvent

/-! # Each step of a run with Swift and the specification of its protocol

`SwiftOnSpec` has the rows of a run without Swift (`OnSpec`) and one row for each step that only a run with Swift has: Swift data and the drain
timer at a receiver, and a packet that leaves with its time stamp. The tick, the timeout and the feedback of a Swift sender are rows of
`OnSpec`, because the queue pairs of all transports share them. `swift_run_on_spec` says that every step of the shipped run has a row, without an
exception. [SwiftFirst.lean](SwiftFirst.lean) runs the shipped code for the first segment, and
[StagesSwiftRun.lean](../../Accept/StagesSwiftRun.lean) is a run that meets all premises. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type}

/-- **The step of a run with Swift is the step of its specification.** -/
inductive SwiftOnSpec (r : Setting HeapT M A Y) (seq : U64) : Frame Rows → Prop
  /-- One of the Falcon handlers with the actual event, table writes and children.
      The pair history theorem identifies its endpoint steps. -/
  | falcon {id slot a mark input res} (event : FalconOnly r input.privateState.rest a)
      (step : FalconCall r id slot a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The step of a host is one of a run without Swift, and its event is none that only a run with Swift has. -/
  | common {id slot a mark input res} (foreign : Foreign r a) (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The step of a switch is one of a run without Swift. A switch has no state of Swift. -/
  | switch {id slot parent input res} (row : OnSpec r seq ⟨⟨id, .switch, slot⟩, parent, input, res⟩) :
      SwiftOnSpec r seq ⟨⟨id, .switch, slot⟩, parent, input, res⟩
  /-- The card of the host takes a sender, and its next packet leaves. A Swift packet gets its departure time. -/
  | turns {id slot a mark input res} (on : a.kind = .TxReady) (row : SwiftTurns r a seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The card of the host takes the first packet of the queue whose class is not paused. A Swift packet gets its departure time. -/
  | sends {id slot a mark input res} (on : a.kind = .TxReady) (row : SwiftSends r a seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A wake-up that finds nobody for the card. -/
  | rests {id slot a mark input res} (on : a.kind = .TxReady) (row : Rests r a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Data arrives at a Swift receiver. -/
  | segment {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : SwiftSegment r.net r.values.content a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Feedback arrives at a Swift sender. -/
  | reply {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : PairReply r.net r.values.content r.values.carried a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The drain timer of a Swift receiver is due. -/
  | drained {id slot a mark input res} (on : a.kind = .PacingTimer) (unpaired : ¬Paired r.image r.values.loaded a)
      (row : SwiftDrained r.net (tokenFlow r.image a) a mark seq input res) : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The timeout of a TCP sender is due. -/
  | tcpTimeout {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (unpaired : ¬Paired r.image r.values.loaded a)
      (row : TcpTimeout a mark seq input res) : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A retransmission timer that is not one of a queue pair, and that no TCP sender waits for. -/
  | unwaited {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (unpaired : ¬Paired r.image r.values.loaded a)
      (none' : ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false)
      (follows : Follows input a mark seq (still input input.privateState.rest) res) : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {h : model.TransitionHandler}

/-- **Each call at a host.** -/
theorem swift_host_step {input : RoleState Rows .host} {res : TransitionResult Rows .host} (one : OneSender r.net) (pairs : FalconSources r.net) (joined : Joined r.net)
    (all : Controlled r.net) (staffed : Staffed r.net) (hpcc : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest)
    (old : HostStands r.net input.privateState.rest) (heeds : Heeds r a input.privateState.rest)
    (good : Healthy r.net ⟨id, .host, slot⟩ input)
    (data : a.kind = .PacketArrival → ∀ t d, r.brings a = some (t, d) → kindOf d.kind = .data)
    (branch : handler h = (NodeKind.host, EventProof.kind a.kind)) (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  cases swift_call hpcc branch call with
  | falcon step => exact .falcon (step.event pairs one now) step
  | common call foreign =>
    exact .common foreign (host_step one joined all staffed now old heeds good.2 (fun on => absurd (hpcc.symm.trans on) (by simp)) data branch call)
  | wakes call =>
    obtain ⟨ready, row | row | why⟩ := wake_step stamped_writes now old call
    exacts [.turns ready ⟨_, stamps, row⟩, .sends ready ⟨_, stamps, row⟩, .rests ready why]
  | data remote does follows => exact .segment remote (swift_segment now good.1 does follows)
  | feedback remote does follows =>
    exact .reply remote ⟨_, _, pair_plans now one joined (heeds.told remote) old (heeds.quiet remote) (.inr ∘ .inr ∘ .inr) does, follows⟩
  | drain kind unpaired named does follows => exact .drained kind unpaired (swift_drained named now good.1 does follows)
  | alarm kind unpaired does follows =>
    rcases tcp_timeout now.occurs one does follows with row | ⟨none', follows⟩
    exacts [.tcpTimeout kind unpaired row, .unwaited kind unpaired none' follows]

/-- **Every step of a run with Swift is the step of its specification.** `stands` is what the run keeps at its hosts (`stands_in`). -/
theorem swift_steps_on_spec {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode}
    {c : Containers HeapT M A} {d : Driver A Rust Y} (p : Start.Passed im via) (pairs : FalconSources im) (checked : Start.Bound im) (checks : Checked im)
    (listed : HostArm.Listed r.image r.values.identity) (own : r.net = im) (hpcc : r.HPCC = false)
    (fits : r.fits = Edges.Fits r.net) {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    (grouped : GroupedFrames r frames)
    (stands : ∀ {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames →
        HostStands im input.privateState.rest ∧ Heeds r a input.privateState.rest) :
    ∀ f ∈ frames, Numbered (SwiftOnSpec r) f := by
  subst own
  intro f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called, number⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  have good := healthy checked checks.rings rfl hpcc fits start run f mem
  have queues := monitored_of p checked hpcc rfl start swift_at_switch run f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent branch called pending eq
  subst parent
  refine ⟨seq, number, ?_⟩
  cases role with
  | host =>
    obtain ⟨old, heeds⟩ := stands mem
    subst eq
    exact swift_host_step p.single pairs checks.stages.joined checked.controlled checks.stages.staffed hpcc (occurs sync member) old heeds good
      (fun kind _ _ came => (brought_sized listed fits sync pending kind came).1) branch called
  | switch =>
    cases layout : input.privateState.layout with
    | none =>
      subst eq
      exact .switch (switch_step (port sync member pending layout) (phased sync pending) p.routed.classed queues (swift_at_switch called))
    | some _ =>
      obtain ⟨many, row⟩ := grouped mem layout (swift_at_switch called)
      exact .switch (.switchPorts many row)

section
open Start
variable {SPRAY TRIM : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)}

/-- **Every step of the shipped run with Swift is the step of its specification.** The
    run is the one of `first_swift_run`, including labelled routes and packet trimming. -/
theorem swift_run_on_spec [Ord M] (p : SwiftApproved SPRAY im) (checks : Checked im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first false SPRAY TRIM c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first false SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first false SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Numbered (SwiftOnSpec (Start.first false SPRAY TRIM c d sides im x log).setting) f :=
  swift_steps_on_spec (r := (Start.first false SPRAY TRIM c d sides im x log).setting) p.toPassed p.sources p.bound checks runImage_listed rfl rfl rfl start run
    (shipped_groups p.toScreened checks start o swift_at_switch run)
    (swift_stands p checks.toHostsStart start init o run)

end

end DispatchProof.OnSpec
