import Proof.Dispatch.OnSpec.SwiftSender
import Proof.Dispatch.OnSpec.SwiftReceiver
import Proof.Dispatch.OnSpec.SwiftLink
import Proof.Dispatch.OnSpec.SwiftService
import Proof.Dispatch.OnSpec.SwiftSources

/-! # Each step of a run with Swift and the specification of its protocol

`SwiftOnSpec` has the rows of a run without Swift (`OnSpec`) and one row for each kind of Swift step. `SwiftUnlinked` lists
the open steps: those of a run without Swift (`Unlinked`), and the shared part of a pause frame or a credit return at a host
of an image with stages, or where a sender with HPCC waits. `swift_run_on_spec` says that every step of the shipped run is one of the two.
[SwiftWitness.lean](SwiftWitness.lean) checks the premises about the image on a compiled image, and [SwiftFirst.lean](SwiftFirst.lean)
runs the shipped code for the first tick and the first segment. No whole run is evaluated. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type}

/-- **The step of a run with Swift is the step of its specification.** -/
inductive SwiftOnSpec (r : Setting HeapT M A Y) : Frame Rows → Prop
  /-- The step is one of a run without Swift. -/
  | common {f} (row : OnSpec r f) : SwiftOnSpec r f
  /-- An ACK arrives at a Swift sender. -/
  | ack {id slot a mark seq input res} (row : SwiftReply .Ack r.net r.values.content a seq input res) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A NACK arrives at a Swift sender. -/
  | nack {id slot a mark seq input res} (row : SwiftReply .Nack r.net r.values.content a seq input res) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A NACK of a full receive buffer arrives at a Swift sender. -/
  | resourceNack {id slot a mark seq input res} (row : SwiftReply .ResourceNack r.net r.values.content a seq input res) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a Swift sender is due. -/
  | tick {id slot a mark seq input res} (row : SwiftTick r.net a seq input res) : SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Swift sender is due. -/
  | expires {id slot a mark seq input res} (row : SwiftExpires r.net a seq input res) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Swift sender is out of date. -/
  | stale {id slot a mark input res} (why : SwiftStale r.image a input)
      (same : res.nextState.privateState.rest = input.privateState.rest) (none' : res.children = []) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Data arrives at a Swift receiver. -/
  | segment {id slot a mark seq input res} (row : SwiftSegment r.net r.values.content a seq input res) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The drain timer of a Swift receiver is due. -/
  | drained {id slot a mark seq input res} (row : SwiftDrained r.net a seq input res) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A pause frame or a credit return arrives at a host. The shared handler takes the step of PFC or of credits, and the
      parked Swift senders start again. -/
  | reopened {id slot a mark seq input res} (row : Reopened r.net r.values.content a seq input res) :
      SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A host sends a packet, and a Swift packet gets its departure time. -/
  | sends {id slot a mark input res} (row : SwiftSends r.HPCC a input res) : SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A host with credits sends a packet and pays for it, and a Swift packet gets its departure time. -/
  | pays {id slot a mark input res} (row : SwiftPays a input res) : SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

/-- **The steps of a run with Swift whose link to a specification is not yet proved.** -/
inductive SwiftUnlinked (r : Setting HeapT M A Y) : Frame Rows → Prop
  /-- The step is one of a run without Swift. -/
  | common {f} (row : Unlinked True r f) : SwiftUnlinked r f
  /-- A pause frame or a credit return arrives at a host of an image with stages, or where a sender with HPCC
      waits. The step `first` of the shared handler is open, as in a run without Swift. The restarts of the Swift senders
      are on the specification. -/
  | link {id slot a mark seq input res first timer} (remote : a.kind = .RemoteArrival)
      (why : ¬Unstaged r.net ∨ OtherWaits input.privateState.rest)
      (open' : hostReplies false r.values.content r.values.carried .host input a first timer)
      (row : SwiftResume r.net r.values.content a seq input res first) : SwiftUnlinked r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {h : model.TransitionHandler}

/-- **Each call at a host.** -/
theorem swift_host_step {input : RoleState Rows .host} {res : TransitionResult Rows .host} (one : OneSender r.net) (ruled : Controlled r.net)
    (separate : Edges.Separate r.net) (hpcc : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest)
    (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (all : Healthy r.net ⟨id, .host, slot⟩ input) (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (linked : Unstaged r.net → Linked r.net ⟨id, .host, slot⟩ input)
    (recovers : Unstaged r.net → Recovering false r.net ⟨id, .host, slot⟩ input) (classes : SwitchArrive.Classed r.net)
    (sources : Unstaged r.net → Emitters r.net ⟨id, .host, slot⟩ input ∧ Meters r.net ⟨id, .host, slot⟩ input) (constants : Constants r.net)
    (sized : a.kind = .PacketArrival → ∀ time d, r.brings a = some (time, d) → kindOf d.kind = .data ∧ (Given r.net (factsOf d) ∨ Edges.Fits r.net (factsOf d)))
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ SwiftUnlinked r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  cases swift_call hpcc call with
  | common call =>
    have rest : SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ SwiftUnlinked r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ :=
      (host_step one ruled separate now told all.2.2.2 all.2.2.1 (fun flat => hpcc ▸ recovers flat) (fun open' => absurd trivial open') phase sources constants sized (fun flat _ => linked flat) classes flowed time call).imp .common .common
    cases h with
    | HostRetransmissionTimeout =>
      rcases _root_.id call with ⟨ticks, alarm⟩ | _
      · rcases swift_timeout now all alarm with row | ⟨why, same, none'⟩ | _
        exacts [.inl (.expires row), .inl (.stale why same none'), rest]
      · exact rest
    | HostPacingTimer =>
      obtain ⟨p, q, busy, marks, _, _, plan, due⟩ := _root_.id call
      have result := due.result
      have follows : Follows a seq plan res := ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩
      obtain ⟨own, b, m, does, rfl⟩ := due.does
      cases does with
      | pair _ _ does =>
        rw [hpcc] at does
        rcases swift_tick now all does follows with row | _
        exacts [.inl (.tick row), rest]
      | _ => exact rest
    | _ => exact rest
  | sends call =>
    have kind : a.kind = .TxReady := by obtain ⟨_, _, _, _, _, ready, _⟩ := call; exact ready
    by_cases free : Creditless r.HPCC input.privateState.rest
    · rcases swift_sends free call with row | ⟨why, same⟩
      exacts [.inl (.sends row), .inl (.common (.hostIdle why same))]
    · rcases swift_pays hpcc free call with row | ⟨why, same⟩
      exacts [.inl (.pays row), .inl (.common (.hostIdle why same))]
  | data _ does follows => exact .inl (.segment (swift_segment now all does follows))
  | feedback _ does follows asks' =>
    obtain ⟨said, row⟩ := swift_reply now all does follows asks'
    cases said with
    | Ack => exact .inl (.ack row)
    | Nack => exact .inl (.nack row)
    | ResourceNack => exact .inl (.resourceNack row)
  | reopens remote does follows =>
    obtain ⟨first, open', row⟩ := swift_resume now all does follows
    by_cases flat : Unstaged r.net
    · rcases swift_reopened flat classes flowed now remote phase (all.2.2.1 flat) (linked flat) (recovers flat) open' row with row' | other
      exacts [.inl (.reopened row'), .inr (.link remote (.inr other) open' row)]
    · exact .inr (.link remote (.inl flat) open' row)
  | drain _ does follows => exact .inl (.drained (swift_drained now all does follows))
  | alarm kind _ _ does follows =>
    rcases tcp_timeout now.occurs one does follows with row | ⟨none', same⟩
    exacts [.inl (.common (.tcpTimeout row)), .inl (.common (.hostIdle (.stale kind none') (by rw [same])))]

/-- A call at a switch is one of a run without Swift. -/
theorem swift_switch_call {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    (call : swiftBodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res := by
  cases h with
  | HostTxReady => obtain ⟨_, _, _, _, _, _, at', _⟩ := call; exact absurd (congrArg Prod.fst at') (by simp [handler])
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | _ => exact call

/-- **Every step of a run with Swift is the step of its specification, or it is listed in `SwiftUnlinked`.** -/
theorem swift_steps_on_spec {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode}
    {c : Containers HeapT M A} {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (checks : Checked im)
    (listed : HostArm.Listed r.image r.values.identity) (separate : Edges.Separate im) (own : r.net = im) (hpcc : r.HPCC = false) (stop : r.image.stopTimeNs = im.stop_time_ns.val)
    (fits : r.fits = Edges.Fits r.net) {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, SwiftOnSpec r f ∨ SwiftUnlinked r f := by
  subst own
  intro f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  have time := Run.within run.serial f mem
  have all := healthy p checked checks.vetted rfl hpcc stop fits start run f mem
  have links := fun flat => swift_linked p checked checks.vetted flat rfl hpcc stop fits start run f mem
  have recovers := fun flat => swift_recovering p checked checks.vetted checks.recovery separate flat rfl hpcc stop fits start run f mem
  have sources := fun flat => swift_sources checks p.single flat rfl hpcc listed fits start run f mem
  have good := monitored_of p checked hpcc rfl start swift_switch_call run f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent called pending eq time all
  subst parent eq
  cases role with
  | host =>
    exact swift_host_step p.single checked.controlled separate hpcc (occurs sync member)
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) all (phased sync pending) links recovers p.routed.classed sources checks.constants
      (fun kind _ _ came => brought_sized listed fits sync pending kind came)
      (Start.Passed.flow_of p) (time.trans_eq stop) called
  | switch => exact (switch_step (S := True) (port sync member pending) (phased sync pending) p.routed.classed good (swift_switch_call called)).imp .common .common

section
open Start
variable {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)}

/-- **Every step of the shipped run with Swift is the step of its specification, or it is listed in `SwiftUnlinked`.** The
    run is the one of `first_swift_run`. -/
theorem swift_run_on_spec (p : SwiftApproved im) (checks : Checked im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, SwiftOnSpec (Start.first false false c d sides im x log).setting f ∨
      SwiftUnlinked (Start.first false false c d sides im x log).setting f :=
  swift_steps_on_spec (r := (Start.first false false c d sides im x log).setting) p.toPassed p.bound checks runImage_listed p.separate rfl rfl rfl rfl
    start run

end

end DispatchProof.OnSpec
