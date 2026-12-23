import Proof.Dispatch.OnSpec.SwiftSender
import Proof.Dispatch.OnSpec.SwiftReceiver
import Proof.Dispatch.OnSpec.SwiftTimers
import Proof.Dispatch.OnSpec.SwiftService
import Proof.Dispatch.OnSpec.StageSwiftRun
import Proof.Dispatch.OnSpec.StageSwiftSource

/-! # Each step of a run with Swift and the specification of its protocol

`SwiftOnSpec` has the rows of a run without Swift (`OnSpec`) and one row for each kind of Swift step. `swift_run_on_spec` says that every step
of the shipped run is one of them, without an exception. The image has no HPCC sender (`HpccFree`), as the validator asks for a run with
Swift: `Accepted.hpcc_free` proves this for `accepted_swift_on_spec`. [SwiftWitness.lean](SwiftWitness.lean) checks the premises about the
image on a compiled image, and [SwiftFirst.lean](SwiftFirst.lean) runs the shipped code for the first tick and the first segment.
[StagesSwiftRun.lean](../../Accept/StagesSwiftRun.lean) is a run that meets all premises. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type}

/-- **No step of Swift is due at the event `a` of a host.** Each case is a kind of event. A Swift sender or receiver has a timer if the packet
    of the timer has its flow. -/
inductive Foreign (r : Setting HeapT M A Y) (a : Raw) (input : RoleState Rows .host) : Prop
  /-- No packet may leave. -/
  | ready (on : a.kind = .TxReady)
      (none' : serves r.HPCC input.privateState.rest.net input.privateState.rest.state.pfc input.privateState.waiting = none)
  | sent (on : a.kind = .TxComplete)
  | enters (on : a.kind = .PacketArrival)
  /-- The packet is no data and no feedback of Swift, and it is no pause frame and no credit return, which start parked Swift senders. -/
  | arrives (on : a.kind = .RemoteArrival) (packet : image.PacketDescriptor) (came : Brings r.values.content a packet)
      (foreign : Into.Foreign packet.kind)
  | paces (on : a.kind = .PacingTimer) (sender : Ticks r.image a → ¬SwiftSender input.privateState.rest (tokenFlow r.image a))
      (receiver : Ticks r.image a → ∀ s ∈ (receiversOf input.privateState.rest.state).swift, s.flow.val ≠ tokenFlow r.image a)
  | expires (on : a.kind = .RetransmissionTimeout)
      (sender : Paired r.image r.values.loaded a → ¬SwiftSender input.privateState.rest (tokenFlow r.image a))

/-- **The step of a run with Swift is the step of its specification.** -/
inductive SwiftOnSpec (r : Setting HeapT M A Y) (seq : U64) : Frame Rows → Prop
  /-- The step of a host is one of a run without Swift, and no step of Swift is due. -/
  | common {id slot a mark input res} (foreign : Foreign r a input) (row : OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The step of a switch is one of a run without Swift. A switch has no state of Swift. -/
  | switch {id slot parent input res} (row : OnSpec r seq ⟨⟨id, .switch, slot⟩, parent, input, res⟩) :
      SwiftOnSpec r seq ⟨⟨id, .switch, slot⟩, parent, input, res⟩
  /-- An ACK arrives at a Swift sender. -/
  | ack {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : SwiftReply .Ack r.net r.values.content a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A NACK arrives at a Swift sender. -/
  | nack {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : SwiftReply .Nack r.net r.values.content a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A NACK of a full receive buffer arrives at a Swift sender. -/
  | resourceNack {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : SwiftReply .ResourceNack r.net r.values.content a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The pacing timer of a Swift sender is due. -/
  | tick {id slot a mark input res} (on : a.kind = .PacingTimer) (row : SwiftTick r.net (tokenFlow r.image a) a mark seq input res) : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Swift sender is due. -/
  | expires {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : SwiftExpires r.net (tokenFlow r.image a) a seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The retransmission timer of a Swift sender is out of date. -/
  | stale {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (row : SwiftStale (tokenFlow r.image a) a seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A retransmission timer whose packet is no token of a queue pair, and that no TCP sender waits for. -/
  | unpaired {id slot a mark input res} (on : a.kind = .RetransmissionTimeout) (unpaired : ¬Paired r.image r.values.loaded a)
      (none' : ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false)
      (follows : Follows input a mark seq (still input input.privateState.rest) res) : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- Data arrives at a Swift receiver. -/
  | segment {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : SwiftSegment r.net r.values.content a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- The drain timer of a Swift receiver is due. -/
  | drained {id slot a mark input res} (on : a.kind = .PacingTimer) (row : SwiftDrained r.net (tokenFlow r.image a) a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A pause frame or a credit return arrives at a host. The shared handler takes the step of PFC or of credits, and the
      parked Swift senders start again. -/
  | reopened {id slot a mark input res} (on : a.kind = .RemoteArrival) (row : Reopened r.net r.values.content a mark seq input res) :
      SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A host sends a packet, and a Swift packet gets its departure time. -/
  | sends {id slot a mark input res} (on : a.kind = .TxReady) (row : SwiftSends r a seq input res) : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩
  /-- A host with credits sends a packet and pays for it, and a Swift packet gets its departure time. -/
  | pays {id slot a mark input res} (on : a.kind = .TxReady) (row : SwiftPays r a seq input res) : SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {h : model.TransitionHandler}

/-- The token of a queue pair is no packet for later. -/
private theorem undeferred {im : SimulationImage Rows} (ticks : HostArm.Ticks im a) : ¬Deferred (im.packetIdentity a.payload.val).kind := by
  unfold HostArm.Ticks at ticks
  rintro (is | is) <;> cases ticks.symm.trans is

/-- **Each call at a host.** -/
theorem swift_host_step {input : RoleState Rows .host} {res : TransitionResult Rows .host} (one : OneSender r.net) (apart : OneSided r.net) (ruled : Controlled r.net)
    (separate : Edges.Separate r.net) (hpcc : r.HPCC = false) (free : HpccFree r.net) (now : OccursAt r.net slot input.privateState.rest)
    (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (all : Healthy r.net ⟨id, .host, slot⟩ input) (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (staged : StagedState r.net id slot input) (links : HostLinks r.net ⟨id, .host, slot⟩ input)
    (classes : SwitchArrive.Classed r.net)
    (begun : Sourcing r.net ⟨id, .host, slot⟩ input (wire a mark)) (constants : ConstantsAll r.net)
    (sized : a.kind = .PacketArrival → ∀ time d, r.brings a = some (time, d) → kindOf d.kind = .data ∧ (Given r.net (factsOf d) ∨ Edges.Fits r.net (factsOf d)))
    (clocked : a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.flow.val = tokenFlow r.image a)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (branch : handler h = (NodeKind.host, EventProof.kind a.kind)) (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  cases swift_call hpcc call with
  | common call ready foreign =>
    obtain ⟨joined, staffed, rated, s₀, first, side⟩ := _root_.id staged
    have sound := side.senders (id := id) first
    have kind := congrArg Prod.snd branch
    /- The host has a sender of the flow that is no Swift sender, so it has no other sender and no Swift receiver of this flow. -/
    have silent : ∀ {i : Nat} {g : image.FlowGeneratorState}, input.privateState.rest.state.generators.val[i]? = some g → (∀ q, g.kind ≠ .Swift q) →
        g.flow.val = tokenFlow r.image a → ¬SwiftSender input.privateState.rest (tokenFlow r.image a) ∧
          ∀ s ∈ (receiversOf input.privateState.rest.state).swift, s.flow.val ≠ tokenFlow r.image a := by
      intro i g at' no own
      refine ⟨fun ⟨g', mem, flow', q, is⟩ => ?_, fun s mem flow' => ?_⟩
      · obtain ⟨j, there⟩ := List.getElem?_of_mem mem
        obtain rfl := now.single one _ _ _ _ there at' (UScalar.eq_of_val_eq (flow'.trans own.symm))
        obtain rfl := Option.some.inj (there.symm.trans at')
        exact no q is
      · obtain ⟨x, s', still, host, state, _⟩ := now
        rw [state] at at' mem
        exact apart.here still host mem (List.mem_of_getElem? at') (UScalar.eq_of_val_eq (own.trans flow'.symm))
    /- A step without a timer. -/
    have rest : a.kind ≠ .PacingTimer → a.kind ≠ .RetransmissionTimeout →
        SwiftOnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := fun pace timeout => by
      have free : Foreign r a input := by
        cases h with
        | HostTxReady => exact absurd rfl ready
        | HostTxComplete => exact .sent (raised kind)
        | HostPacketArrival => exact .enters (raised kind)
        | HostRemoteArrival => obtain ⟨packet, came, free⟩ := foreign rfl; exact .arrives (raised kind) packet came free
        | HostPacingTimer => exact absurd (raised (k := a.kind) (k' := .PacingTimer) kind) pace
        | HostRetransmissionTimeout => exact absurd (raised (k := a.kind) (k' := .RetransmissionTimeout) kind) timeout
        | _ => cases congrArg Prod.fst branch
      rcases host_step one ruled separate now told all.2.2 staged (fun on => absurd (hpcc.symm.trans on) (by simp)) links phase begun
        constants sized clocked classes flowed time call with row | ⟨timer, _⟩
      exacts [.common free row, (timer.elim pace timeout).elim]
    cases h with
    | HostRetransmissionTimeout =>
      rcases _root_.id call with ⟨ticks, alarm⟩ | ⟨unpaired, p, q, busy, marks, _, _, plan, call⟩
      · rcases swift_or_roce_timeout free one now first all alarm with row | row | roce
        · exact .expires (raised kind) row
        · exact .stale (raised kind) row
        have free := Foreign.expires (r := r) (input := input) (raised kind) fun _ ⟨g, mem, flow, q, is⟩ => roce ⟨g, mem, flow, fun _ r => by cases is.symm.trans r⟩
        rcases roce_timeout now sound alarm with row | ⟨why, same⟩ | other
        · exact .common free (.roceTimeout (raised kind) row)
        · exact .common free (.roceExpired (raised kind) why same)
        rcases selective_timeout_row one now (side.recovering (id := id)) alarm other with row | ⟨why, same⟩ | other
        exacts [.common free (.selectiveTimeout (raised kind) row), .common free (.selectiveExpired (raised kind) why same), absurd other roce]
      · have free := Foreign.expires (r := r) (input := input) (raised kind) fun paired => absurd paired.1 unpaired
        rcases tcp_timeout (seq := seq) (res := res) now.occurs one call.does (queued_follows call)
          with row | ⟨none', follows⟩
        · exact .common free (.tcpTimeout (raised kind) row)
        · exact .common free (.hostIdle (.stale (raised kind) unpaired none' follows))
    | HostPacingTimer =>
      obtain ⟨p, q, busy, marks, _, _, plan, due⟩ := _root_.id call
      have follows := queued_follows due
      obtain ⟨own, b, m, does, rfl⟩ := due.does
      cases does with
      | pair _ named does =>
        rw [hpcc] at does
        rcases swift_or_roce_tick named free one now first all does follows with row | roce
        · exact .tick (raised kind) row
        have free : Foreign r a input := by
          obtain ⟨_, position, g, _, _, _, _, _, _, _, finds, at', _⟩ := _root_.id does
          have own : g.flow.val = tokenFlow r.image a := (congrArg (·.val) (now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at')).trans named
          have quiet := silent at' (fun q is => roce ⟨g, List.mem_of_getElem? at', own.trans named.symm, fun _ r => by cases is.symm.trans r⟩) own
          exact .paces (raised kind) (fun _ => quiet.1) fun _ => quiet.2
        rcases roce_tick now sound does follows with row | other
        · exact .common free (.roceTick (raised kind) (hpcc ▸ row))
        rcases selective_tick (H := true) one now sound flowed side.recovering does follows other with row | other
        exacts [.common free (.selectiveTick (raised kind) row), absurd other roce]
      | source carries known data does =>
        have free := Foreign.paces (r := r) (input := input) (raised kind) (fun ticks => absurd carries (undeferred ticks)) fun ticks => absurd carries (undeferred ticks)
        have ⟨source, position, g, o, g', next, sourced, mine, at', steps, own, born⟩ := does
        cases source with
        | Compute => exact steps.elim
        | Rate => subst own born; exact .common free (.rateTick (raised kind) (rate_tick now rated known data (clocked (raised kind) carries _ known) mine at' steps follows))
        | Dcqcn => subst own born; exact .common free (.dcqcnTick (raised kind) (dcqcn_tick known now sound time at' steps follows))
      | compute carries known _ _ does | message carries known _ does =>
        exact .common (.paces (raised kind) (fun ticks => absurd carries (undeferred ticks)) fun ticks => absurd carries (undeferred ticks)) (.stageTimer (raised kind) (stage_timer now one joined staffed side.within known does follows))
    | _ => exact rest (fun is => by rw [is] at kind; cases kind) fun is => by rw [is] at kind; cases kind
  | sends call =>
    have kind := serves_ready call
    have idle : a.kind = .TxReady → Rests r a mark seq input res → Foreign r a input := fun on why => by
      cases why with
      | wake _ none' => exact .ready on none'
      | sent is | stale is | delivered is | preloaded is => cases on.symm.trans is
    by_cases free : Creditless r.HPCC input.privateState.rest
    · rcases swift_sends free call with row | why
      exacts [.sends kind row, .common (idle kind why) (.hostIdle why)]
    · rcases swift_pays hpcc free call with row | why
      exacts [.pays kind row, .common (idle kind why) (.hostIdle why)]
  | data remote does follows => exact .segment remote (swift_segment now all does follows)
  | feedback remote does follows =>
    obtain ⟨said, row⟩ := swift_reply now all does follows
    cases said with
    | Ack => exact .ack remote row
    | Nack => exact .nack remote row
    | ResourceNack => exact .resourceNack remote row
  | reopens remote does follows =>
    obtain ⟨first, open', row⟩ := swift_resume now all does follows
    obtain ⟨_, _, _, s₀, at₀, side⟩ := staged
    exact .reopened remote (swift_reopened classes flowed now remote phase at₀ side (links s₀ at₀) open' row)
  | drain kind named does follows => exact .drained kind (swift_drained named now all does follows)
  | alarm kind _ unpaired does follows =>
    rcases tcp_timeout now.occurs one does follows with row | ⟨none', follows⟩
    exacts [.common (.expires kind fun paired => absurd paired unpaired) (.tcpTimeout kind row), .unpaired kind unpaired none' follows]

/-- **Every step of a run with Swift is the step of its specification.** -/
theorem swift_steps_on_spec {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode}
    {c : Containers HeapT M A} {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (checks : Checked im)
    (listed : HostArm.Listed r.image r.values.identity) (apart : OneSided im) (separate : Edges.Separate im) (own : r.net = im) (hpcc : r.HPCC = false) (free : HpccFree im) (stop : r.image.stopTimeNs = im.stop_time_ns.val)
    (fits : r.fits = Edges.Fits r.net) {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    (staged : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → StagedState im id slot input)
    (begun : ∀ f ∈ frames, Sourcing im f.node f.input f.parent) :
    ∀ f ∈ frames, Numbered (SwiftOnSpec r) f := by
  subst own
  intro f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called, number⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  have time := Run.within run.serial f mem
  have all := healthy checked checks.vetted rfl hpcc fits start run f mem
  have links := swift_linking p checked checks.recovery separate checks.stages hpcc rfl fits (fun mem => (staged mem).2.2.2) start run f mem
  have begun := begun f mem
  have good := monitored_of p checked hpcc rfl start swift_at_switch run f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent branch called pending eq time all
  subst parent
  refine ⟨seq, number, ?_⟩
  subst eq
  cases role with
  | host =>
    exact swift_host_step p.single apart checked.controlled separate hpcc free (occurs sync member)
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) all (phased sync pending) (staged mem) links p.routed.classed begun checks.constants
      (fun kind _ _ came => brought_sized listed fits sync pending kind came)
      (fun kind later _ known => timed_flow listed sync pending kind later known)
      (Start.Passed.flow_of p) (time.trans_eq stop) branch called
  | switch =>
    exact .switch (switch_step (port sync member pending) (phased sync pending) p.routed.classed good (swift_at_switch called))

section
open Start
variable {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)}

/-- **Every step of the shipped run with Swift is the step of its specification.** The
    run is the one of `first_swift_run`. -/
theorem swift_run_on_spec [Ord M] (p : SwiftApproved im) (checks : Checked im) (free : HpccFree im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (o : Driven (Start.first false false c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first false false c d sides im x log).setting.image before)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Numbered (SwiftOnSpec (Start.first false false c d sides im x log).setting) f :=
  swift_steps_on_spec (r := (Start.first false false c d sides im x log).setting) p.toPassed p.bound checks runImage_listed p.sided p.separate rfl rfl free rfl rfl
    start run (fun mem => ⟨checks.stages.joined, checks.stages.staffed, swift_meters p checks.recovery checks.stages checks.rates start o run _ mem,
      swift_sided p checks.recovery checks.stages start o run mem⟩)
    (swift_sourcing p checks.recovery checks.stages checks.constants checks.silent checks.numbered start o init run)

end

end DispatchProof.OnSpec
