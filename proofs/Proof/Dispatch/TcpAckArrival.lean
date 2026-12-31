import Proof.Dispatch.SackBoards
import Proof.Dispatch.TcpAckStep
import Proof.Dispatch.Armed
import Proof.Dispatch.StagePair
import Proof.Dispatch.TcpRoute

/-! # The TCP case of an acknowledgment

`tcp_ack` is the whole arm for a TCP acknowledgment at its sender, from the shipped
`host_remote_arrival` to the run: new and duplicate acknowledgments, fast retransmission, the
release and the start of the sender's timer, and the stages that start when the last byte of a flow is acknowledged. It holds
for every form of the host store, with or without DCTCP, and with or without per-packet spraying. With spraying
each new segment gets its path. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpSend (issues issues_due)
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-! ## The released timer -/

/-- What an armed TCP timer shows. -/
def shown' (t : image.TcpTimerState) : ArmedTimer := ⟨.tcp t.attempt.val, t.deadline_ns.val⟩

/-- The timers among the events of a plan. -/
theorem rung_of {a : Raw} {seq : Nat} {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} :
    ((emits a seq (issues a timer ready)).filter fun child => child.kind == .retransmissionTimeout) =
      (timer.map fun t => (⟨⟨t.deadline_ns.val, eventPhase .retransmissionTimeout, a.target.val, seq⟩, a.target.val,
        .retransmissionTimeout, t.attempt.val, false⟩ : Event)).toList := by
  cases timer <;> cases ready <;> simp [emits, issues, kind]

/-- **What an acknowledgment does to the sender's timer.** `old`, `mid` and `next` are the timer before the call, after the
    acknowledgment and after the plan. `sup` is the released one, and `timer` the one that the plan arms. -/
theorem acked_swap {a : Raw} {seq : Nat} {timer old mid next sup : Option image.TcpTimerState} {ready : Option event.PayloadId}
    (takes : (mid = old ∧ sup = none) ∨ (mid = none ∧ sup = old))
    (plans : (timer = none ∧ next = mid) ∨
      ∃ t, timer = some t ∧ mid = none ∧ next = some t ∧ a.key.time_ns.val < t.deadline_ns.val) :
    Swap a.target.val a.key.time_ns.val (old.map shown') (next.map shown') (sup.map shown')
      ((emits a seq (issues a timer ready)).filter fun child => child.kind == .retransmissionTimeout) := by
  rw [rung_of]
  rcases plans with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl, rfl, later⟩
  · rcases takes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .keep
    · exact .stop
  · have all : sup = old := by
      rcases takes with ⟨eq, none'⟩ | ⟨_, all⟩
      · exact none'.trans eq
      · exact all
    subst all
    refine .start (child := ⟨⟨t.deadline_ns.val, eventPhase .retransmissionTimeout, a.target.val, seq⟩, a.target.val,
      .retransmissionTimeout, t.attempt.val, false⟩) (fun t' is => ?_) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ later
    obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp is
    exact ⟨_, rfl⟩

/-! ## The case -/

/-- The packet is a TCP acknowledgment, and its flow has no SACK row at this host. -/
def TcpAck (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .TcpAck header ∧
    ∀ s, (states x.hosts)[n.state_slot.val]? = some s → sacked s.tcp_receivers e.descriptor.flow true = false

/-- **What a TCP acknowledgment does to its host.** The sender takes it and may send, which is the plan `first`. If the last
    byte of a stage is acknowledged, the stages that wait for it count this (`PairStep`), before the sender sends. The
    stages that are then ready start after the segments of the sender. -/
def tcpAckReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header i gs note first b ms c, sacked input.privateState.rest.state.tcp_receivers packet.flow true = false ∧
      Credits (Brings sent) input a packet header i gs note first timer ∧
      PairStep input.privateState.rest.net packet (lastAck note header)
        ⟨gs, input.privateState.rest.state.stages, input.privateState.rest.state.next_payload_seq, i.index, noCauses, portIn input, input.privateState.rest.state.roce_selective⟩ b ∧
      Ensues input.privateState.rest.net a.target a.key.time_ns
        { boardAfter input first i b.causes with stages := b.stages, index := b.index } ms c ∧
      plan = withStarts first i c ms

/-- **The state and the event fix the step of a TCP acknowledgment.** -/
theorem tcp_ack_once {sent : Sent} {k input a plan plan' timer timer'} (one : tcpAckReplies sent k input a plan timer)
    (two : tcpAckReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, _, credits, ends, starts, rfl⟩ := one
    obtain ⟨packet', header', i', gs', note', first', b', ms', c', _, credits', ends', starts', rfl⟩ := two
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Credits.once (fun _ _ _ a b => a.once b) credits credits'
    obtain rfl := ends.once ends'
    obtain ⟨rfl, rfl⟩ := starts.once starts'
    exact ⟨rfl, rfl⟩

/-- A sender that took an acknowledgment is a TCP sender. -/
theorem tcp_sender {DCTCP : Bool} {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack}
    {stage : Bool} {g g' : RustTime.image.FlowGeneratorState} {note : scalar.tcp.Feedback}
    (run : scalar.tcp.feedback DCTCP node key flow h stage g = ok (.Ok note, g')) : ∃ t, g.kind = .Tcp t := by
  unfold scalar.tcp.feedback at run
  cases kind : g.kind with
  | Tcp t => exact ⟨t, rfl⟩
  | _ => simp [kind] at run

/-- New packets without a record change nothing of what the queue shows. -/
theorem shown_joined {α : Type} {old new : List Nat} {ps : List RustTime.image.PacketDescriptor} (f : Nat → Option α)
    (perm : new.Perm (old ++ ps.map (·.id.val))) (blank : ∀ p ∈ ps, f p.id.val = none) :
    (fun p => if p ∈ new then f p else none) = fun p => if p ∈ old then f p else none := by
  funext p
  by_cases was : p ∈ old
  · rw [ite_eq_left was, ite_eq_left (perm.mem_iff.mpr (List.mem_append_left _ was))]
  · rw [ite_eq_right was]
    split
    · rename_i now
      obtain ⟨r, is, rfl⟩ := List.mem_map.mp ((List.mem_append.mp (perm.mem_iff.mp now)).resolve_left was)
      exact blank r is
    · rfl

/-- The private state of a host after a call that rewrote one sender and the ledger of its flow. -/
theorem rest_after {indices : List stage_index.HostStageSlot} {ledger ledger' : Ledger} {net : RustTime.image.SimulationImage}
    {slot : Nat} {s s' : RustTime.image.HostState} (queue : SwitchArm.shown (s'.queue.contents.map (·.val)) (recordsOf s'.pfc) =
      SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc))
    (options : SwitchArm.visible (s'.queue.contents.map (·.val)) (optionsOf s'.tcp_receivers) =
      SwitchArm.visible (s.queue.contents.map (·.val)) (optionsOf s.tcp_receivers))
    (bitmaps : SwitchArm.visible (s'.queue.contents.map (·.val)) (bitmapsOf s'.swift_receivers) =
      SwitchArm.visible (s.queue.contents.map (·.val)) (bitmapsOf s.swift_receivers))
    (flows : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) =
      s.generators.val.any fun g => decide (g.flow = id)) :
    (row sentBits indices ledger' net slot s').rest =
      { (row sentBits indices ledger net slot s).rest with
        state := erase s', segments := (TcpLedger.slice (sends s) ledger').entries } := by
  simp only [row, queue, options, bitmaps, flows]
  rfl

/-- **The congestion control of each TCP sender is the one of its flow.** The validator checks
    it (`validate.tcp.dctcp`). -/
def Controlled (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ t f, g.kind = .Tcp t →
    scalar.image_flow net g.flow = ok (.Ok f) → TcpProof.mode t.control = f.dctcp

/-- No call changes the kind of a controller. -/
theorem Controlled.still {net : RustTime.image.SimulationImage} {x : Rust} (all : Controlled net) (still : Still net x)
    {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {g : RustTime.image.FlowGeneratorState}
    (sender : g ∈ h.generators.val) {t : RustTime.image.TcpGenerator} (kind : g.kind = .Tcp t)
    {f : RustTime.image.FlowDescriptor} (route : scalar.image_flow net g.flow = ok (.Ok f)) :
    TcpProof.mode t.control = f.dctcp := by
  have one : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem host)
  rw [still.fixed] at one
  obtain ⟨h0, host0, eq⟩ := List.mem_map.mp one
  have two : fixedOf g ∈ h.generators.val.map fixedOf := List.mem_map_of_mem sender
  rw [← eq] at two
  obtain ⟨g0, sender0, eq⟩ := List.mem_map.mp two
  have flow : g0.flow = g.flow := congrArg Prod.fst eq
  have kinds := congrArg Prod.snd eq
  unfold fixedOf at kinds
  rw [kind] at kinds
  cases kind0 : g0.kind with
  | Tcp t0 =>
    rw [kind0] at kinds
    simp only [Transport.tcp.injEq] at kinds
    rw [← kinds.1]
    exact all h0 host0 g0 sender0 t0 f kind0 (flow ▸ route)
  | _ => rw [kind0] at kinds; cases kinds

/-- **The arm for a TCP acknowledgment.** -/
theorem tcp_ack {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers) (controlled : Controlled net)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (includes : ∀ {input a plan timer}, tcpAckReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached) (begin' : Starting SPRAY image net course fix.identity reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival TcpAck := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  obtain ⟨_, _, real, _, _, on, _, issued, _, there⟩ := sync.valid
  have still := run.still there
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored, kind', unlisted⟩ := case
  obtain ⟨flow, route, ⟨hit, ran⟩ | ⟨_, here, ran⟩⟩ := tcp_ack_routed real.store stored kind' ran
  · obtain ⟨h, there', yes⟩ := sacked_host real.whole hit
    rw [unlisted h there'] at yes; cases yes
  obtain ⟨w, z, s, i, b, position, g, g', note, C, y1, out1, fills, act⟩ := credited real.whole real.store ran
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have brought' := (brought run there live.1 call stored).1
  have whole : kindOf e.descriptor.kind ≠ .roceTrimmed := by rw [kind']; simp [kindOf]
  have packet := listed.packet (run.known there _ _ (identity_whole stored whole))
  have feedback : (image.packetIdentity a.payload.val).kind = .feedback := by rw [packet]; simp [factsOf, kind', kindOf]
  have flowOf : (image.packetIdentity a.payload.val).flow = e.descriptor.flow.val := by rw [packet]; rfl
  have hostX := C.taken.host
  have inside := List.mem_of_getElem? hostX
  have sender := List.mem_of_getElem? C.generator
  have mine : g.flow = e.descriptor.flow := found_flow still hostX C.slot C.first C.generator
  obtain ⟨t0, kind0⟩ := tcp_sender C.step
  have valid : TcpProof.Host.Valid t0 := ((TcpCounts.counted_tcp kind0).mp (at_host still.counted hostX g sender)).1.valid
  have mode := controlled.still still inside sender kind0 (by rw [mine, ← still.image]; exact route)
  obtain ⟨action, t1, count, H⟩ := TcpCounts.heeded kind0 valid mode C.step
  obtain ⟨kind1, kept⟩ := H.sender
  have counts := at_host still.counted hostX g sender
  obtain ⟨counted1, fixed1⟩ := H.counted counts
  -- The ids of the packets of a state are below the counter of their node.
  have nodes : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact begin'.nodes
  have low : a.target.val < x.image.nodes.val.length := by rw [nodes, ← owner]; exact begin'.small _ mem
  let m := descriptor n
  have hostKind : m.kind = .host := (Prod.mk.inj role).1.symm
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [call]; rfl)
  have state : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have place : (hosts sentBits x)[n.state_slot.val]? =
      some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s) := by
    rw [hosts, List.getElem?_mapIdx, hostX]; rfl
  have waiting : ∀ o ∈ s.queue.contents, o.val ∈ (before.localState m).wireCopies :=
    fun o => held_queue mem hostKind sync hostX
  have differs : ∀ p, p % x.image.nodes.val.length = a.target.val →
      s.next_payload_seq.val ≤ p / x.image.nodes.val.length → p ≠ a.payload.val := by
    intro p home low' eq
    rw [nodes] at home low'
    exact new_id mem hostKind sync hostX (home.trans owner.symm) low' (eq ▸ issued.flying _ live.1 came)
  have stays : ∀ m, StoreSpec.drop (packets x) a.payload.val false = .ok m → ∀ o ∈ s.queue.contents,
      seesIn m o.val = seesIn (packets x) o.val := by
    intro m' drops o waits
    have gone := PacketEnd.ended (e := project fix.marks a) real state on live.1 came drops
    have := (gone.moved o.val).resolve_right fun away => away m mem (waiting o waits)
    have := congrArg (Option.map Resident.seen) this
    simp only [Option.map_map] at this
    exact this
  have older : ∀ o ∈ s.queue.contents, o.val % x.image.nodes.val.length = a.target.val →
      o.val / x.image.nodes.val.length < s.next_payload_seq.val := by
    intro o waits home
    rw [nodes] at home ⊢
    by_contra not
    exact new_id mem hostKind sync hostX (home.trans owner.symm) (Nat.not_lt.mp not) (issued.held m mem _ (waiting o waits))
  obtain ⟨s', g2, ps, tm, ready, O⟩ := advanced (sentBits := sentBits) C fills real.whole own named still.sent.order
    mine kept low differs stays older brought' kind' route
  have flow2 : g2.flow = g'.flow ∧ (note.request = none → g2 = g') ∧
      Counted s.roce_selective g2 ∧ fixedOf g2 = fixedOf g' ∧
      ∃ t2, g2.kind = .Tcp t2 ∧ ((tm = none ∧ t2.active_timer = t1.active_timer) ∨
        ∃ e, tm = some e ∧ t1.active_timer = none ∧ t2.active_timer = some e ∧ a.key.time_ns.val < e.deadline_ns.val) := by
    rcases O.plans with ⟨_, rfl, rfl⟩ | ⟨nodes', r, choice, v, v', plan, asks, _, rfl, prepares⟩
    · exact ⟨rfl, fun _ => rfl, counted1, rfl, t1, kind1, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨counted2, fixed2⟩ := TcpCounts.prepared counted1 prepares
      have rto := ((TcpCounts.counted_tcp kind1).mp counted1).1.rto
      have times := TcpCounts.timed kind1 rto prepares
      exact ⟨(TcpMade.prepared prepares).2, fun none' => absurd (asks.symm.trans none') (by simp), counted2, fixed2, times⟩
  obtain ⟨flow2, idle2, counted2, fixed2, t2, kind2, times⟩ := flow2
  obtain ⟨gs, count', v, line', pending, seq, shape⟩ := O.shape
  have minted : ∀ p ∈ ps, p.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧
      p.id.val / image.nodes.length < s'.next_payload_seq.val := by rw [← nodes]; exact O.minted
  have pfc : s'.pfc = s.pfc := by rw [shape]
  -- A new id has no HPCC record, so the records of the queue stay.
  have perm : (s'.queue.contents.map (·.val)).Perm (s.queue.contents.map (·.val) ++ ps.map (·.id.val)) := by
    have lined := O.joined fun o waits p is eq => by
      obtain ⟨home, low', _⟩ := O.minted p is
      exact absurd (older o waits (eq ▸ home)) (Nat.not_lt.mpr (eq ▸ low'))
    rw [show s'.queue.contents.map (·.val) = _ from congrArg Prod.fst lined]
    exact line_perm (by simp)
  have unmarked : ∀ r ∈ ps, recordIn (recordsOf s.pfc) r.id.val = none ∧ replyIn (optionsOf s.tcp_receivers) r.id.val = none ∧
      replyIn (bitmapsOf s.swift_receivers) r.id.val = none := by
    intro r is
    have none' : HostArm.held x (descriptor n) r.id.val = SideRecords.empty :=
      run.blank there _ (new_id mem hostKind sync hostX ((minted r is).1.trans owner.symm) (minted r is).2.1) _ mem
    unfold HostArm.held at none'
    rw [show (descriptor n).kind = .host from hostKind] at none'
    dsimp only at none'
    rw [show (states x.hosts)[(descriptor n).stateSlot]? = some s from hostX] at none'
    simpa only [SideRecords.empty, SideRecords.mk.injEq, Option.bind_some] using none'
  have sharedRows : s'.swift_receivers = s.swift_receivers := by rw [shape]
  have bitmaps : SwitchArm.visible (s'.queue.contents.map (·.val)) (bitmapsOf s'.swift_receivers) =
      SwitchArm.visible (s.queue.contents.map (·.val)) (bitmapsOf s.swift_receivers) := by
    rw [sharedRows]; exact shown_joined (replyIn (bitmapsOf s.swift_receivers)) perm fun r is => (unmarked r is).2.2
  have records : SwitchArm.shown (s'.queue.contents.map (·.val)) (recordsOf s'.pfc) =
      SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc) := by
    rw [pfc]; exact shown_joined (recordIn (recordsOf s.pfc)) perm fun r is => (unmarked r is).1
  have tables : s'.tcp_receivers = s.tcp_receivers := by rw [shape]
  have options : SwitchArm.visible (s'.queue.contents.map (·.val)) (optionsOf s'.tcp_receivers) =
      SwitchArm.visible (s.queue.contents.map (·.val)) (optionsOf s.tcp_receivers) := by
    rw [tables]; exact shown_joined (replyIn (optionsOf s.tcp_receivers)) perm fun r is => (unmarked r is).2.1
  have writes : s'.generators.val = s.generators.val.set position.val g2 := by rw [O.sender]; simp
  have sel : s'.roce_selective = s.roce_selective := by rw [shape]
  have flow3 : g2.flow = g.flow := flow2.trans kept
  have there1 : (s.generators.set position g').val[position.val]? = some g' := by
    rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp C.generator).1
  -- The tables of the host before the starts keep what the run says.
  have asks_not : (Idle g' → note.request = none) ∧ ((∃ t, g'.kind = .Tcp t) → Unsent g' → note.request = none) := by
    refine ⟨fun idle => ?_, fun _ unsent => ?_⟩
    · rw [H.after] at idle
      exact (H.idle counts idle).2
    · refine (H.unsent counts ⟨?_, fun u is => ?_⟩).2
      · have := unsent.1; rw [H.after] at this; exact this
      · obtain rfl : u = t0 := by simpa using is.symm.trans kind0
        have := unsent.2 _ kind1
        rwa [H.step.frame.next] at this
  have K1 := Keeps'.sender (sel := s.roce_selective) (b := boardOf x s i noCauses) C.generator fixed1
    (fun idle => (H.idle counts idle).1) (fun _ => counted1) (fun _ _ unsent => (H.unsent counts unsent).1) (standing_plain fixed1 (by rw [grid, kind0]))
  have senders1 : b.senders = s.generators.set position g' := C.ended.senders
  have K2 := Keeps'.sender (sel := s.roce_selective) (b := b) (position := position) (g := g') (g' := g2) (by rw [senders1]; exact there1) fixed2
    (fun idle => idle2 (asks_not.1 idle) ▸ idle) (fun _ => counted2) (fun t is unsent => idle2 (asks_not.2 ⟨t, is⟩ unsent) ▸ unsent) (standing_plain fixed2 (by rw [grid, kind1]))
  -- The acknowledgment keeps the ids of the sender issued, and so does its plan.
  have issued2 : IdsIssued x.image.nodes.val.length s.next_payload_seq.val g → IdsIssued x.image.nodes.val.length s'.next_payload_seq.val g2 := by
    intro old
    obtain ⟨old1, reserved⟩ := TcpIssued.acked H valid old
    rcases O.plans with ⟨_, rfl, _⟩ | ⟨nodes', r, choice, v, v', plan, asks, many, _, prepares⟩
    · exact old1.later O.grows
    · rw [← many] at old1 low ⊢
      exact TcpIssued.planned (x := { node := a.target, nodes := nodes', flow := e.descriptor.flow, now := a.key.time_ns })
        low kind1 (reserved r asks) O.grows old1 prepares
  let i' : stage_index.HostStageSlot := { i with index := b.index }
  have senders2 : s'.generators = b.senders.set position g2 := by
    rw [O.sender, senders1]
    exact alloc.vec.Vec.ext _ _ (by simp only [alloc.vec.Vec.set_val_eq, List.set_set])
  have stages2 : s'.stages = b.stages := by rw [shape]
  have K : Keeps' s.roce_selective (boardOf x s i noCauses) (boardOf y1 s' i' b.causes) :=
    (K1.trans (C.keeps.trans K2)).alike ⟨rfl, rfl, rfl⟩ ⟨senders2, stages2, rfl⟩
  have fixed : s'.generators.val.map fixedOf = s.generators.val.map fixedOf := K.fixed
  have host1 : (states y1.hosts)[n.state_slot.val]? = some s' := by
    rw [O.moved.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hostX).1]
  have index1 : (indices y1.hosts)[n.state_slot.val]? = some i' := by
    rw [O.moved.slots, List.getElem?_set_self (List.getElem?_eq_some_iff.mp C.slot).1]
  have supplied := (supplied_start mem hostKind begin'.nodes begin'.small begin'.lone sync still hostX C.slot).moved O.moved O.holds.store sel K
    C.keyed O.sorted fun o waits home => by
      rcases List.mem_append.mp (perm.mem_iff.mp (List.mem_map_of_mem (f := fun o : event.PayloadId => o.val) waits)) with was | new
      · obtain ⟨o', waits', eq⟩ := List.mem_map.mp was
        rw [← eq] at home ⊢
        exact (older o' waits' (home.trans owner)).trans_le O.grows
      · obtain ⟨p, is, eq⟩ := List.mem_map.mp new
        rw [← eq]; exact (O.minted p is).2.2
  obtain ⟨c, ms, q, last, S⟩ := stages_started supplied own host1 index1 (stage_releases act)
  have T := S.ends host1 index1
  have rests := rest_after (sentBits := sentBits) (indices := indices y1.hosts) (ledger := x.tcp_sent_segments)
    (ledger' := y1.tcp_sent_segments) (net := x.image) (slot := n.state_slot.val) (s := s) (s' := s') records options bitmaps
    (flows_of C.generator O.sender flow3)
  have single := OneSender.single begin'.lone
  have distinct0 := given.distinct still inside
  have distinct1 := flows_apart fixed distinct0
  have before' : armedOf s.roce_selective g = t0.active_timer.map shown' := by unfold armedOf; rw [kind0]; rfl
  have after' : armedOf s.roce_selective g2 = t2.active_timer.map shown' := by unfold armedOf; rw [kind2]; rfl
  have logs := O.logs g t0 C.generator mine kind0 counted1 fixed1 fun idle => (H.idle counts idle).2
  have notes : TcpBurst.Notes s.generators.val x.tcp_sent_segments y1.tcp_sent_segments ps :=
    logs.notes still.sent.order (fun j g t at' kind => still.sent.mine still
      (show (senders x)[n.state_slot.val]? = some s.generators.val by unfold senders; rw [List.getElem?_map, hostX]; rfl) at' kind)
      (fun at' at'' flow => (OneSender.still begin'.lone still hostX hostX at' at'' flow).2) O.adds
  have F : FirstPart SPRAY x y1 n.state_slot.val a s s' i' ps [] :=
    { host := hostX, moved := O.moved, slot := index1, calm := by rw [shape]; exact ⟨rfl, rfl⟩, grows := O.grows
      stock := ⟨_, O.ends, O.holds.entered, O.joined⟩, answers := by simp
      lengths := fun p stored => by
        rw [O.holds.lengths]
        by_cases new : p ∈ ps.map (·.id.val)
        · obtain ⟨r, is, rfl⟩ := List.mem_map.mp new
          have none' := (O.holds.fresh r is).1
          have other : packets w r.id.val = packets x r.id.val :=
            drop_other O.ends (differs _ (O.minted r is).1 (O.minted r is).2.1)
          rw [saved_absent none', saved_absent (other ▸ none')]
        · exact C.taken.lengths p (O.holds.kept p (fun r is eq => new (eq ▸ List.mem_map_of_mem (f := fun r : RustTime.image.PacketDescriptor => r.id.val) is)) ▸ stored)
      own := fun p is => .inr ((O.own p is).imp_right id), notes := notes
      paths := (DrawnAll.kept O.paths still.choosing (fun _ => False.elim) (by simp) : DrawnAll SPRAY x w [] [] _).more (begin'.sprayer.steers still) C.taken.net O.injects
        (fun p now was => (stored_at _ p).mpr (O.stays p ((stored_at _ p).mp now) ((stored_at _ p).mp was)))
        (fun p is => run.unnoted there _ (.inl (new_id mem hostKind sync hostX ((minted p is).1.trans owner.symm) (minted p is).2.1))) O.holds.distinct }
  -- The protocol.
  let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
    (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)
  let first : Plan Kept := advances input a (erase { s' with stages := s.stages }) (TcpLedger.slice (sends s) y1.tcp_sent_segments) ps tm ready
  have line : (TcpBurst.portOf (sends s') y1 s').queue = landedLine (sentBits := sentBits) x n.state_slot.val a s ps :=
    F.line mem hostKind owner sync live.1 call fun p is => ⟨(minted p is).1, (minted p is).2.1⟩
  have board : { boardAfter input first i b.causes with stages := b.stages, index := b.index } = boardOf y1 s' i' b.causes := by
    have port : portAfter input first = TcpBurst.portOf (sends s') y1 s' := by
      unfold portAfter
      rw [show (first.join.queue, first.waiting) = landedLine (sentBits := sentBits) x n.state_slot.val a s ps from rfl, ← line,
        show first.wake = s'.tx_ready_pending from O.wake.symm]
      unfold TcpBurst.portOf
      rw [sends_same fixed, show s'.in_service = s.in_service by rw [shape]]
      simp only [first, advances, erase, scores_withoutOptions]
      rfl
    unfold boardAfter boardOf
    rw [port, stages2]
    rfl
  have ends : PairStep x.image e.descriptor (lastAck note header)
      ⟨s.generators.set position g', s.stages, s.next_payload_seq, i.index, noCauses, portIn input, s.roce_selective⟩ b := by
    rw [port_in]; exact C.ended
  have follows := S.follows
  rw [O.moved.others.2.1, own, ← board] at follows
  have does : replies .host input a (withStarts first i c ms) (freed note) :=
    includes ⟨e.descriptor, header, i, _, note, first, b, ms, c, (sacked_withoutOptions ..).trans (unlisted s hostX), O.step, ends, follows, rfl⟩
  -- Stages start only if the last byte is acknowledged. Then the sender has begun, and has no timer.
  have over : ms ≠ [] → t2.next_sequence.val ≠ 0 ∧ t2.active_timer = none := by
    intro some'
    have causes : b.causes.causes.val ≠ [] := by
      rcases S.follows with ⟨_, none', _⟩ | ⟨causes, _⟩
      · exact absurd none' some'
      · exact causes
    have done : note.stage_completed = true := by
      by_contra not
      have last' : lastAck note header = none := by unfold lastAck; rw [if_neg not]
      have same' := C.ended
      rw [last'] at same'
      exact causes (by rw [show b = _ from same']; rfl)
    obtain ⟨all, some2, _, _⟩ := H.finished done
    have acked : t2.highest_ack = t1.highest_ack ∧ t2.total_bytes = t1.total_bytes := by
      rcases O.plans with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, prepares⟩
      · cases kind1.symm.trans kind2; exact ⟨rfl, rfl⟩
      · obtain ⟨v, is, acked⟩ := (TcpCounts.prepared_acked counted1 prepares).2.2 _ kind1
        cases kind2.symm.trans is
        obtain ⟨v, is, total⟩ := TcpCounts.same_total fixed2 kind1
        cases kind2.symm.trans is
        exact ⟨acked, total⟩
    have T2 := ((TcpCounts.counted_tcp kind2).mp counted2).1
    have flight := T2.flight
    have within := T2.within
    rw [acked.1] at flight
    rw [acked.2] at within
    refine ⟨by omega, ?_⟩
    cases timer : t2.active_timer with
    | none => rfl
    | some e =>
      have := (T2.timer e timer).1
      rw [acked.1] at this
      omega
  have own2 : g2 ∈ s'.generators.val := by rw [writes]; exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp C.generator).1)
  have at2 : (s.generators.val.set position.val g2)[position.val]? = some g2 :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp C.generator).1
  have now : (armedIn first.rest.state.roce_selective first.rest.state.generators.val).lookup g.flow.val = t2.active_timer.map shown' := by
    change (armedIn s'.roce_selective s'.generators.val).lookup _ = _
    rw [writes] at distinct1 ⊢
    rw [sel, ← flow3]; exact (armed_lookup distinct1 at2).trans after'
  have takes : (t1.active_timer = t0.active_timer ∧ note.superseded = none) ∨ (t1.active_timer = none ∧ note.superseded = t0.active_timer) := by
    rcases H.timer with ⟨same', none', _⟩ | ⟨none', all⟩
    · exact .inl ⟨same', none'⟩
    · exact .inr ⟨none', all⟩
  refine arrival_starts (sentBits := sentBits) (ops := issues a tm ready) (echoes := false) (req := note.superseded.map (cancelled n.id)) (timer := freed note)
    owned ids distinct listed begin' sized run given buf held rest' sync wf live mem owner rfl role ran' F T fixed empty
    O.writes (fun o is => ?_) ?_ ?_ O.timers
    (fun news {_ _ _ _} _ => feedback_starts once armed hostKind owner call (flow := g.flow.val) feedback (by rw [flowOf, mine])
      (host_state mem hostKind sync hostX) does (own ▸ T.begins) T.recovery T.timers (by rw [T.port]; exact news) (T.sole distinct1)
      (fun entry inside => flow3 ▸ T.begun distinct1 own2 kind2 over entry inside) ?_ (fun seq => HostExchange.ordinary
        (begin'.ordinary.here still inside sender (by simp [fixedOf, kind0, Transport.isFalcon])) ?_) fun some' => now.trans (by rw [(over some').2]; rfl))
    minted (fun p is => sized _ (Segments.fits still single hostX logs p is)) (by simp) (by simp) (fun m _ p => .inl ?_) ?_
    (ends := some .Feedback) (logged := ⟨e, stored, O.books⟩) (now := issues_due)
    (names := fun o inside wake => .inl (show _ ∈ (TcpBurst.portOf (sends s') y1 s').queue.1 by rw [line]; exact O.step.names o inside wake)) (trimmed := untrimmed stored whole (by simp)) (silenced := by simp)
  · unfold issues at is
    rcases List.mem_append.mp is with is | is
    · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp is)
      exact ⟨own.symm, .inr (.inr rfl)⟩
    · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp is)
      exact ⟨own.symm, .inl rfl⟩
  · refine Keeps'.renewed (x := x) (port := (boardOf x s i noCauses).port) K C.slot index1 rfl rfl (by rw [sel]; exact .refl _) (by rw [shape]; rfl) ⟨by rw [shape], fun _ => by rw [shape]⟩ (ids := fun old k inside => ?_)
      (agreed := fun old => by
        rw [tables, writes]
        exact Boarded.write old C.generator (fixed2.trans fixed1) fun _ _ => .inr (mine ▸ unsacked_sender (unlisted s hostX)))
    rw [show s'.generators.val = _ from writes] at inside
    rcases List.mem_or_eq_of_mem_set inside with there | rfl
    · exact (old k there).later O.grows
    · exact issued2 (old g sender)
  · cases sup : note.superseded with
    | none => simp [freed, sup, Request]
    | some t => simp [freed, sup, Request, MatchesRequest, cancelled, own, TimerToken.payload]; rfl
  · change besides _ (armedIn s'.roce_selective s'.generators.val) = _
    rw [sel, writes]; exact armed_others flow3 (fun _ _ => rfl) C.generator
  · rw [now, armed_row]
    refine Eq.mpr (congrArg (Swap _ _ · _ _ _) ((armed_lookup distinct0 C.generator).trans before')) ?_
    exact acked_swap takes times
  · exact held_host hostX O.moved.hosts O.moved.others.2.2.1 (fun _ _ => by rw [pfc]) (fun _ _ => by rw [tables]) fun _ _ => by rw [sharedRows]
  · intro R N l
    have rest : N.rest.after i' c = first.rest.after i c := by
      rw [show N.rest = _ from rests]; rfl
    have plan : withStarts { rest := N.rest, wake := N.wake, waiting := l.2, join := ⟨false, ps.map (·.id.val), [], [], l.1⟩, ops := issues a tm ready, ends := some .Feedback } i' c ms =
        withStarts first i c ms := by
      unfold withStarts
      dsimp only
      rw [rest]; rfl
    exact Eq.mpr (congrArg (fun plan => replies .host _ a plan _) plan) does
end DispatchProof.HostArm
