import Proof.Dispatch.OnSpec.SwiftSender
import Proof.Dispatch.OnSpec.SwiftReceiver
import Proof.Dispatch.OnSpec.SwiftTimers
import Proof.Dispatch.OnSpec.SwiftService
import Proof.Dispatch.OnSpec.StageSwiftRun
import Proof.Dispatch.OnSpec.StageSwiftSource

/-! # Each step of a run with Swift and the specification of its protocol

`SwiftOnSpec` has the rows of a run without Swift (`OnSpec`) and one row for each kind of Swift step. `SwiftUnlinked` has the one open
step: a pause frame or a credit return at a host where `OtherWaits` holds for the link. `swift_run_on_spec` says that every step of the
shipped run is one of the two. It is about an image without HPCC senders (`HpccFree`), as the validator asks for a run with Swift:
`Accepted.hpcc_free` proves this for `accepted_swift_on_spec`. [SwiftWitness.lean](SwiftWitness.lean) checks the premises about the image on a compiled image, and [SwiftFirst.lean](SwiftFirst.lean)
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

/-- **The steps of a run with Swift whose link to a specification is not yet proved**: a pause frame or a credit return arrives at a host
    whose link has a sender in a waiting set that is no RoCE pair (`OtherWaits`). The shipped code cannot start such a sender again
    (`restarted_pairs`), but `host_commanded` and `host_refunded` do not use this yet. -/
inductive SwiftUnlinked (r : Setting HeapT M A Y) : Frame Rows → Prop
  | link {id slot a mark input res} (remote : a.kind = .RemoteArrival) (why : OtherWaits input.privateState.rest) :
      SwiftUnlinked r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {h : model.TransitionHandler}

/-- **Each call at a host.** -/
theorem swift_host_step {input : RoleState Rows .host} {res : TransitionResult Rows .host} (one : OneSender r.net) (ruled : Controlled r.net)
    (separate : Edges.Separate r.net) (hpcc : r.HPCC = false) (free : HpccFree r.net) (now : OccursAt r.net slot input.privateState.rest)
    (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (all : Healthy r.net ⟨id, .host, slot⟩ input) (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (staged : StagedState r.net id slot input) (links : HostLinks r.net ⟨id, .host, slot⟩ input)
    (classes : SwitchArrive.Classed r.net)
    (begun : Sourcing r.net ⟨id, .host, slot⟩ input (wire a mark)) (constants : ConstantsAll r.net)
    (sized : a.kind = .PacketArrival → ∀ time d, r.brings a = some (time, d) → kindOf d.kind = .data ∧ (Given r.net (factsOf d) ∨ Edges.Fits r.net (factsOf d)))
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (branch : handler h = (NodeKind.host, EventProof.kind a.kind)) (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ SwiftUnlinked r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  cases swift_call hpcc call with
  | common call =>
    obtain ⟨joined, staffed, rated, s₀, first, side⟩ := _root_.id staged
    have sound := side.senders (id := id) first
    /- A step without a timer. -/
    have rest : a.kind ≠ .PacingTimer → a.kind ≠ .RetransmissionTimeout →
        SwiftOnSpec r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ ∨ SwiftUnlinked r ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := fun pace timeout => by
      rcases host_step one ruled separate now told all.2.2 staged (fun _ => links) phase begun constants sized classes flowed time call with row | row
      · exact .inl (.common row)
      generalize same : wire a mark = e at row
      cases row with
      | arrives _ kind open' does =>
        cases kind with
        | pause | credit => exact absurd open' (by simp [Open, hpcc])
        | hpccData | hpccFeedback => exact absurd does.1 (by simp [hpcc])
        | _ => exact open'.elim
      | restarts remote other => rw [← same]; exact .inr (.link (wire_same same ▸ remote) other)
      | paces kind => exact absurd (wire_same same ▸ kind) pace
      | pairTimeout kind => exact absurd (wire_same same ▸ kind) timeout
    have kind := congrArg Prod.snd branch
    cases h with
    | HostRetransmissionTimeout =>
      rcases _root_.id call with ⟨ticks, alarm⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
      · rcases swift_or_roce_timeout free one now first all alarm with row | ⟨why, same, none'⟩ | roce
        · exact .inl (.expires row)
        · exact .inl (.stale why same none')
        rcases roce_timeout now sound alarm with row | ⟨why, same⟩ | other
        · exact .inl (.common (.roceTimeout row))
        · exact .inl (.common (.roceExpired why same))
        rcases selective_timeout_row one now (side.recovering (id := id)) alarm other with row | ⟨why, same⟩ | other
        exacts [.inl (.common (.selectiveTimeout row)), .inl (.common (.selectiveExpired why same)), absurd other roce]
      · have result := call.result
        rcases tcp_timeout (seq := seq) (res := res) now.occurs one call.does ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩
          with row | ⟨none', same⟩
        · exact .inl (.common (.tcpTimeout row))
        · exact .inl (.common (.hostIdle (.stale (raised kind) none') (by rw [same])))
    | HostPacingTimer =>
      obtain ⟨p, q, busy, marks, _, _, plan, due⟩ := _root_.id call
      have result := due.result
      have follows : Follows a seq plan res := ⟨by rw [result]; rfl, by rw [result]; rfl, by rw [result]; rfl⟩
      obtain ⟨own, b, m, does, rfl⟩ := due.does
      cases does with
      | pair _ _ does =>
        rw [hpcc] at does
        rcases swift_or_roce_tick free one now first all does follows with row | roce
        · exact .inl (.tick row)
        rcases roce_tick now sound does follows with row | other
        · exact .inl (.common (.roceTick (hpcc ▸ row)))
        rcases selective_tick (H := true) one now sound flowed side.recovering does follows other with row | other
        exacts [.inl (.common (.selectiveTick row)), absurd other roce]
      | source _ known _ does =>
        have ⟨source, position, g, o, g', next, sourced, mine, at', steps, own, born⟩ := does
        cases source with
        | Compute => exact steps.elim
        | Rate => subst own born; exact .inl (.common (.rateTick (rate_tick now rated at' steps follows)))
        | Dcqcn => subst own born; exact .inl (.common (.dcqcnTick (dcqcn_tick now sound time at' steps follows)))
      | compute _ known _ _ does | message _ known _ does =>
        exact .inl (.common (.stageTimer (stage_timer now one joined staffed side.within known does follows)))
    | _ => exact rest (fun is => by rw [is] at kind; cases kind) fun is => by rw [is] at kind; cases kind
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
    obtain ⟨_, _, _, s₀, at₀, side⟩ := staged
    rcases swift_reopened classes flowed now remote phase at₀ side (links s₀ at₀) open' row with row' | other
    exacts [.inl (.reopened row'), .inr (.link remote other)]
  | drain _ does follows => exact .inl (.drained (swift_drained now all does follows))
  | alarm kind _ _ does follows =>
    rcases tcp_timeout now.occurs one does follows with row | ⟨none', same⟩
    exacts [.inl (.common (.tcpTimeout row)), .inl (.common (.hostIdle (.stale kind none') (by rw [same])))]

/-- **Every step of a run with Swift is the step of its specification, or it is listed in `SwiftUnlinked`.** -/
theorem swift_steps_on_spec {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode}
    {c : Containers HeapT M A} {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (checks : Checked im)
    (listed : HostArm.Listed r.image r.values.identity) (separate : Edges.Separate im) (own : r.net = im) (hpcc : r.HPCC = false) (free : HpccFree im) (stop : r.image.stopTimeNs = im.stop_time_ns.val)
    (fits : r.fits = Edges.Fits r.net) {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    (staged : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → StagedState im id slot input)
    (begun : ∀ f ∈ frames, Sourcing im f.node f.input f.parent) :
    ∀ f ∈ frames, SwiftOnSpec r f ∨ SwiftUnlinked r f := by
  subst own
  intro f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  have time := Run.within run.serial f mem
  have all := healthy checked checks.vetted rfl hpcc fits start run f mem
  have links := swift_linking p checked checks.recovery separate checks.stages hpcc rfl fits (fun mem => (staged mem).2.2.2) start run f mem
  have begun := begun f mem
  have good := monitored_of p checked hpcc rfl start swift_at_switch run f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent branch called pending eq time all
  subst parent eq
  cases role with
  | host =>
    exact swift_host_step p.single checked.controlled separate hpcc free (occurs sync member)
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) all (phased sync pending) (staged mem) links p.routed.classed begun checks.constants
      (fun kind _ _ came => brought_sized listed fits sync pending kind came)
      (Start.Passed.flow_of p) (time.trans_eq stop) branch called
  | switch =>
    rcases switch_step (port sync member pending) (phased sync pending) p.routed.classed good (swift_at_switch called) with row | row
    exacts [.inl (.common row), nomatch row]

section
open Start
variable {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)}

/-- **Every step of the shipped run with Swift is the step of its specification, or it is listed in `SwiftUnlinked`.** The
    run is the one of `first_swift_run`. -/
theorem swift_run_on_spec [Ord M] (p : SwiftApproved im) (checks : Checked im) (free : HpccFree im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (o : Driven (Start.first false false c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first false false c d sides im x log).setting.image before)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, SwiftOnSpec (Start.first false false c d sides im x log).setting f ∨
      SwiftUnlinked (Start.first false false c d sides im x log).setting f :=
  swift_steps_on_spec (r := (Start.first false false c d sides im x log).setting) p.toPassed p.bound checks runImage_listed p.separate rfl rfl free rfl rfl
    start run (fun mem => ⟨checks.stages.joined, checks.stages.staffed, swift_meters p checks.recovery checks.stages checks.rates start o run _ mem,
      swift_sided p checks.recovery checks.stages start o run mem⟩)
    (swift_sourcing p checks.recovery checks.stages checks.constants checks.silent checks.numbered start o init run)

end

end DispatchProof.OnSpec
