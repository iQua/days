import Proof.Dispatch.TcpAckStep
import Proof.Dispatch.Armed
import Proof.Dispatch.TcpArrival

/-! # The TCP case of an acknowledgment

`tcp_ack` is the whole arm for a TCP acknowledgment at its sender, from the shipped
`host_remote_arrival` to the run: new and duplicate acknowledgments, fast retransmission, and the
release and the start of the sender's timer. It holds for every form of the host store, with or
without DCTCP, in runs without per-packet spraying, for hosts without stage records. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpSend (issues)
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

/-- **An acknowledgment releases the sender's timer exactly when it replaces or drops it.**
    `old`, `mid` and `next` are the sender's timer before the call, after the acknowledgment and
    after the plan. The other senders of the host keep theirs. -/
theorem freed_effect {image : SimulationImage (family (Role Kept))} (armed : image.armedTimers = armedTimers)
    {n : NodeDescriptor} {e : Event} {st : RoleState (family (Role Kept)) n.kind}
    {r : TransitionResult (family (Role Kept)) n.kind} {a : Raw} {seq : Nat} {timer : Option RustTime.image.TcpTimerState}
    {ready : Option event.PayloadId} {old mid next sup : Option RustTime.image.TcpTimerState}
    (host : n.kind = .host) (owner : n.id = a.target.val) (time : e.key.timeNs = a.key.time_ns.val)
    (kind : e.kind = .remoteArrival) (feedback : (image.packetIdentity e.payload).kind = .feedback)
    (before : (armedAt st).lookup (image.packetIdentity e.payload).flow = old.map shown')
    (after : (armedAt r.nextState).lookup (image.packetIdentity e.payload).flow = next.map shown')
    (same : besides (image.packetIdentity e.payload).flow (armedAt r.nextState) =
      besides (image.packetIdentity e.payload).flow (armedAt st))
    (sent : r.children = emits a seq (issues a timer ready))
    (silent : r.supersededTimer = sup.map shown') (takes : (mid = old ∧ sup = none) ∨ (mid = none ∧ sup = old))
    (plans : (timer = none ∧ next = mid) ∨
      ∃ t, timer = some t ∧ mid = none ∧ next = some t ∧ a.key.time_ns.val < t.deadline_ns.val) :
    FeedbackTimerEffect image n e st r := by
  unfold FeedbackTimerEffect
  dsimp only
  rw [ite_eq_left ⟨host, kind, feedback⟩, sent, rung_of]
  have none' := none_released (image := image) (node := n) armed same
  have older : image.armedTimer n st (image.packetIdentity e.payload).flow = old.map shown' := by
    unfold SimulationImage.armedTimer; rw [armed]; exact before
  have newer : image.armedTimer n r.nextState (image.packetIdentity e.payload).flow = next.map shown' := by
    unfold SimulationImage.armedTimer; rw [armed]; exact after
  rw [older, newer]
  rcases plans with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl, rfl, later⟩
  · refine ⟨by simp, by simpa using none', ?_⟩
    rcases takes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [silent]
    · cases sup with
      | none => simp [silent]
      | some o => simp [silent, timerScheduleMatches]
  · refine ⟨by simpa [time] using later, by simpa using none', ?_⟩
    have all : sup = old := by
      rcases takes with ⟨eq, none'⟩ | ⟨_, all⟩
      · exact none'.trans eq
      · exact all
    subst all
    simp only [Option.map_some, Option.toList_some, List.cons_ne_nil, and_false, ite_false, Option.isSome_some, ite_true]
    refine ⟨silent, ?_⟩
    cases sup <;> simp [timerScheduleMatches, shown', TimerToken.canRearm, ArmedTimer.carries, owner, TimerToken.payload]

/-! ## One sender for each flow -/

/-- **A flow has one sender in the image**: at one host, and there at one place. -/
def OneSender (net : image.SimulationImage) : Prop :=
  ∀ {i j : Nat} {h k : image.HostState} {p q : Nat} {g g' : image.FlowGeneratorState},
    net.host_states.val[i]? = some h → net.host_states.val[j]? = some k → h.generators.val[p]? = some g →
    k.generators.val[q]? = some g' → g.flow = g'.flow → i = j ∧ p = q

/-- No call changes the flows of the senders, so a state of the run has one sender too. -/
theorem OneSender.still {net : image.SimulationImage} {x : Rust} (one : OneSender net) (still : Still net x)
    {i j : Nat} {h k : image.HostState} {p q : Nat} {g g' : image.FlowGeneratorState}
    (hostI : (states x.hosts)[i]? = some h) (hostJ : (states x.hosts)[j]? = some k)
    (atP : h.generators.val[p]? = some g) (atQ : k.generators.val[q]? = some g') (flow : g.flow = g'.flow) :
    i = j ∧ p = q := by
  have first : ∀ {i p : Nat} {h : image.HostState} {g : image.FlowGeneratorState}, (states x.hosts)[i]? = some h → h.generators.val[p]? = some g →
      ∃ h0 g0, net.host_states.val[i]? = some h0 ∧ h0.generators.val[p]? = some g0 ∧ g0.flow = g.flow := by
    intro i p h g host sender
    have at' := congrArg (·[i]?) still.fixed
    simp only [senders, List.map_map, List.getElem?_map, host, Option.map_some, Function.comp] at at'
    obtain ⟨h0, there, eq⟩ := Option.map_eq_some_iff.mp at'.symm
    have at' := congrArg (·[p]?) eq
    simp only [List.getElem?_map, sender, Option.map_some] at at'
    obtain ⟨g0, there', eq⟩ := Option.map_eq_some_iff.mp at'
    exact ⟨h0, g0, there, there', congrArg Prod.fst eq⟩
  obtain ⟨_, _, a, b, c⟩ := first hostI atP
  obtain ⟨_, _, a', b', c'⟩ := first hostJ atQ
  exact one a a' b b' (c.trans (flow.trans c'.symm))

/-! ## The effect of the call on the timers -/

/-- **What the released timer owes the run.** The body is a function of the row, so the result
    has the plan `plan`. -/
theorem credit_effect {image : SimulationImage (family (Role Kept))} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} (armed : image.armedTimers = armedTimers)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor} {a : Raw} {mark : Bool} {R : Row Kept}
    {plan : Plan Kept} {timer : Option ArmedTimer} {tm : Option RustTime.image.TcpTimerState} {ready : Option event.PayloadId}
    {old mid next sup : Option RustTime.image.TcpTimerState}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before)
    (mem : m ∈ image.nodes) (host : m.kind = .host) (owner : m.id = a.target.val) (kindA : a.kind = .RemoteArrival)
    (row : (hosts sentBits x)[m.stateSlot]? = some R)
    (does : replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a plan timer)
    (feedback : (image.packetIdentity a.payload.val).kind = .feedback) (ops : plan.ops = issues a tm ready)
    (was : (armedIn R.rest.state.roce_selective R.rest.state.generators.val).lookup (image.packetIdentity a.payload.val).flow = old.map shown')
    (now : (armedIn plan.rest.state.roce_selective plan.rest.state.generators.val).lookup
      (image.packetIdentity a.payload.val).flow = next.map shown')
    (same : besides (image.packetIdentity a.payload.val).flow (armedIn plan.rest.state.roce_selective plan.rest.state.generators.val) =
      besides (image.packetIdentity a.payload.val).flow (armedIn R.rest.state.roce_selective R.rest.state.generators.val))
    (silent : timer = sup.map shown') (takes : (mid = old ∧ sup = none) ∨ (mid = none ∧ sup = old))
    (plans : (tm = none ∧ next = mid) ∨
      ∃ t, tm = some t ∧ mid = none ∧ next = some t ∧ a.key.time_ns.val < t.deadline_ns.val)
    {h : model.TransitionHandler} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family (Role Kept)) m.kind}
    (call : Answers image replies h m a mark (before.localState m) seq rows req r) :
    FeedbackTimerEffect image m (wire a mark) (before.localState m) r := by
  obtain ⟨id, k, slot⟩ := m
  cases host
  have here : before.localState ⟨id, .host, slot⟩ = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := sync.arena _ mem
    replace this := List.getElem?_map.symm.trans this
    change ((hosts sentBits x)[slot]?).map _ = _ at this
    rw [show (hosts sentBits x)[slot]? = some R from row] at this
    exact (Option.some.inj this).symm
  obtain ⟨p, q, busy, marks, _, _, plan', timer', call⟩ := call
  obtain ⟨rfl, rfl⟩ := once (call.does) (by rw [here]; exact does)
  obtain rfl := call.result
  refine freed_effect armed (seq := seq.val) (timer := tm) (ready := ready) rfl owner rfl
    (by change kind a.kind = _; rw [kindA]; rfl) feedback (by rw [here]; exact was) now
    (by rw [here]; exact same) ?_ silent takes plans
  change emits a seq.val _ = _
  rw [ops]

/-! ## The case -/

/-- The packet is a TCP acknowledgment. -/
def TcpAck (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .TcpAck header

/-- What a TCP acknowledgment does to its host. -/
def tcpAckReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer => Credits (Brings sent) input a plan timer

/-- **The state and the event fix the step of a TCP acknowledgment.** -/
theorem tcp_ack_once {sent : Sent} {k input a plan plan' timer timer'} (one : tcpAckReplies sent k input a plan timer)
    (two : tcpAckReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host => exact Credits.once (fun _ _ _ a b => a.once b) one two

/-- A sender that took an acknowledgment is a TCP sender. -/
theorem tcp_sender {DCTCP : Bool} {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack}
    {stage : Bool} {g g' : RustTime.image.FlowGeneratorState} {note : scalar.tcp.Feedback}
    (run : scalar.tcp.feedback DCTCP node key flow h stage g = ok (.Ok note, g')) : ∃ t, g.kind = .Tcp t := by
  unfold scalar.tcp.feedback at run
  cases kind : g.kind with
  | Tcp t => exact ⟨t, rfl⟩
  | _ => simp [kind] at run

/-- The private state of a host after a call that rewrote one sender and the ledger of its flow. -/
theorem rest_after {indices : List stage_index.HostStageSlot} {ledger ledger' : Ledger} {net : RustTime.image.SimulationImage}
    {slot : Nat} {s s' : RustTime.image.HostState} (queue : SwitchArm.shown (s'.queue.contents.map (·.val)) (recordsOf s'.pfc) =
      SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc))
    (flows : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) =
      s.generators.val.any fun g => decide (g.flow = id)) :
    (row sentBits indices ledger' net slot s').rest =
      { (row sentBits indices ledger net slot s).rest with
        state := erase s', segments := (TcpLedger.slice (sends s) ledger').entries } := by
  simp only [row, queue, flows]
  rfl

/-- The host of the model holds the packets that wait at the shipped host. -/
theorem held_queue {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor}
    {s : RustTime.image.HostState} {o : event.PayloadId} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) (waits : o ∈ s.queue.contents) :
    o.val ∈ (before.localState m).wireCopies := by
  obtain ⟨id, k, slot⟩ := m
  cases kindM
  have arena := sync.arena _ declared
  change ((hosts sentBits x).map (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)))[slot]? = _ at arena
  have here : (hosts sentBits x)[slot]? =
      some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s) := by
    rw [hosts, List.getElem?_mapIdx, host]; rfl
  have arena := (congrArg (Option.map _) here).symm.trans ((List.getElem?_map ..).symm.trans arena)
  rw [← Option.some.inj arena]
  exact List.mem_append_left _ (List.mem_map_of_mem waits)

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
theorem tcp_ack {image : SimulationImage (family (Role Kept))} {HPCC : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC false))
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (armed : image.armedTimers = armedTimers) (one : OneSender net)
    (controlled : Controlled net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads (H := Kept) false net fits payloads).timers x y s n .HostRemoteArrival a old out →
      ∀ p t, (reads (H := Kept) false net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) false net fits payloads).counter s p → fits t)
    (includes : ∀ {input a plan timer}, tcpAckReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (run : InRun d image (reads false net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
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
  obtain ⟨e, header, stored, kind'⟩ := case
  obtain ⟨flow, route, here, ran⟩ := tcp_ack_routed real.store stored kind' ran
  obtain ⟨w, z, s, i, position, g, g', note, C, after⟩ :=
    credited real.whole real.store (fun s host => given.unstaged there s (List.mem_of_getElem? host)) ran
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have brought' := (brought run there live.1 call stored).1
  have packet := listed.packet (run.known there _ (factsOf e.descriptor)
    (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl))
  have feedback : (image.packetIdentity a.payload.val).kind = .feedback := by rw [packet]; simp [factsOf, kind', kindOf]
  have flowOf : (image.packetIdentity a.payload.val).flow = e.descriptor.flow.val := by rw [packet]; rfl
  have hostX := C.taken.host
  have inside := List.mem_of_getElem? hostX
  have sender := List.mem_of_getElem? C.generator
  have mine : g.flow = e.descriptor.flow := found_flow still hostX C.index C.first C.generator
  obtain ⟨t0, kind0⟩ := tcp_sender C.step
  have valid : TcpProof.Host.Valid t0 := ((TcpCounts.counted_tcp kind0).mp (at_host still.counted hostX g sender)).1.valid
  have mode := controlled.still still inside sender kind0 (by rw [mine, ← still.image]; exact route)
  obtain ⟨action, t1, count, H⟩ := TcpCounts.heeded kind0 valid mode C.step
  obtain ⟨kind1, kept⟩ := H.sender
  have counts := at_host still.counted hostX g sender
  obtain ⟨counted1, fixed1⟩ := H.counted counts
  -- The ids of the packets of a state are below the counter of their node.
  have nodes : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact returns.nodes
  have low : a.target.val < x.image.nodes.val.length := by rw [nodes, ← owner]; exact returns.small _ mem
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
  obtain ⟨s', g2, ps, tm, ready, O⟩ := advanced (sentBits := sentBits) C after real.whole own named still.ledger
    mine kept low differs stays older brought' kind' route
  have flow2 : g2.flow = g'.flow ∧ (Idle g' → note.request = none → Idle g2) ∧
      Counted s.roce_selective g2 ∧ fixedOf g2 = fixedOf g' ∧
      ∃ t2, g2.kind = .Tcp t2 ∧ ((tm = none ∧ t2.active_timer = t1.active_timer) ∨
        ∃ e, tm = some e ∧ t1.active_timer = none ∧ t2.active_timer = some e ∧ a.key.time_ns.val < e.deadline_ns.val) := by
    rcases O.plans with ⟨_, rfl, rfl⟩ | ⟨source, choice, fill, reserved, c, v, c', v', plan, asks, now, rfl, prepares⟩
    · exact ⟨rfl, fun idle _ => idle, counted1, rfl, t1, kind1, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨counted2, fixed2⟩ := TcpCounts.prepared counted1 prepares
      have rto := ((TcpCounts.counted_tcp kind1).mp counted1).1.rto
      have times := TcpCounts.timed kind1 rto prepares
      rw [now] at times
      exact ⟨(TcpMade.prepared prepares).2, fun _ none' => absurd none' asks, counted2, fixed2, times⟩
  obtain ⟨flow2, idle2, counted2, fixed2, t2, kind2, times⟩ := flow2
  obtain ⟨gs, c, v, q, pending, seq, shape⟩ := O.shape
  obtain ⟨rows, batch, wires, rings⟩ := O.rows
  have minted : ∀ p ∈ ps, p.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧
      p.id.val / image.nodes.length < s'.next_payload_seq.val := by rw [← nodes]; exact O.minted
  have pfc : s'.pfc = s.pfc := by rw [shape]
  -- A new id has no HPCC record, so the records of the queue stay.
  have records : SwitchArm.shown (s'.queue.contents.map (·.val)) (recordsOf s'.pfc) =
      SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc) := by
    obtain ⟨m', _, _, _, lined⟩ := O.leaves.stock
    have lined := lined fun o waits p is eq => by
      obtain ⟨home, low', _⟩ := O.minted p is
      exact absurd (older o waits (eq ▸ home)) (Nat.not_lt.mpr (eq ▸ low'))
    have perm : (s'.queue.contents.map (·.val)).Perm (s.queue.contents.map (·.val) ++ ps.map (·.id.val)) := by
      rw [show s'.queue.contents.map (·.val) = _ from congrArg Prod.fst lined]
      exact line_perm (by simp)
    funext p
    unfold SwitchArm.shown
    rw [pfc]
    by_cases was : p ∈ s.queue.contents.map (·.val)
    · rw [ite_eq_left was, ite_eq_left (perm.mem_iff.mpr (List.mem_append_left _ was))]
    · rw [ite_eq_right was]
      split
      · rename_i now
        obtain ⟨r, is, rfl⟩ := List.mem_map.mp ((List.mem_append.mp (perm.mem_iff.mp now)).resolve_left was)
        have none' := run.blank there _ (new_id mem hostKind sync hostX ((minted r is).1.trans owner.symm)
          (minted r is).2.1) _ mem
        change HostArm.held x (descriptor n) r.id.val = none at none'
        unfold HostArm.held at none'
        rw [show (descriptor n).kind = .host from hostKind] at none'
        dsimp only at none'
        rw [show (states x.hosts)[(descriptor n).stateSlot]? = some s from hostX] at none'
        exact none'
      · rfl
  have rests := rest_after (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (ledger' := shown.tcp_sent_segments) (net := x.image) (slot := n.state_slot.val) (s := s) (s' := s') records
    (flows_of C.generator O.sender (flow2.trans kept))
  have lone : ∀ j h, j ≠ n.state_slot.val → (states x.hosts)[j]? = some h → ∀ g0 ∈ h.generators.val,
      g0.flow ≠ e.descriptor.flow := by
    intro j h other at' g0 mem0 eq
    obtain ⟨q, _, at0⟩ := List.getElem_of_mem mem0
    exact other (one.still still at' hostX (List.getElem?_eq_some_iff.mpr ⟨_, at0⟩) C.generator (eq.trans mine.symm)).1
  have flowsOnce : (s.generators.val.map (·.flow)).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro p q less bound eq
    rw [List.length_map] at bound
    have atP := List.getElem?_eq_getElem (l := s.generators.val) (Nat.lt_trans less bound)
    have atQ := List.getElem?_eq_getElem (l := s.generators.val) bound
    simp only [List.getElem?_map, atP, atQ, Option.map_some, Option.some.injEq] at eq
    exact absurd (one.still still hostX hostX atP atQ eq).2 (Nat.ne_of_lt less)
  have does := includes (show tcpAckReplies fix.content .host _ a _ _ from O.step)
  have before' : armedOf s.roce_selective g = t0.active_timer.map shown' := by unfold armedOf; rw [kind0]; rfl
  have after' : armedOf s.roce_selective g2 = t2.active_timer.map shown' := by unfold armedOf; rw [kind2]; rfl
  have writes : s'.generators.val = s.generators.val.set position.val g2 := by rw [O.sender]; simp
  have sel : s'.roce_selective = s.roce_selective := by rw [shape]
  have flow3 : g2.flow = g.flow := flow2.trans kept
  have at2 : (s.generators.val.set position.val g2)[position.val]? = some g2 :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp C.generator).1
  have once2 : ((s.generators.val.set position.val g2).map (·.flow)).Nodup := by
    rw [List.map_set, flow3]
    have same' : (s.generators.val.map (·.flow))[position.val]? = some g.flow := by rw [List.getElem?_map, C.generator]; rfl
    obtain ⟨less, is⟩ := List.getElem?_eq_some_iff.mp same'
    rw [← is, List.set_getElem_self]; exact flowsOnce
  refine reacting (sentBits := sentBits) (ops := issues a tm ready) (rows := rows) (cursor := s'.next_origin_seq)
    (req := note.superseded.map (cancelled n.id)) (timer := freed note) owned ids distinct starts sized run given buf held
    rest' sync wf live mem owner rfl role ran' O.leaves empty batch wires rings lone
    (renewed_one C.generator O.sender sel (fixed2.trans fixed1) (fun idle => ?_) (fun _ => counted2) (by rw [shape]; rfl))
    ?_ ?_ (fun {seq rows req r} _ answers => ?_) minted ?_
  · obtain ⟨idle1, silent⟩ := H.idle counts idle
    exact idle2 idle1 silent
  · cases sup : note.superseded with
    | none => simp [freed, sup, Request]
    | some t => simp [freed, sup, Request, MatchesRequest, cancelled, own, TimerToken.payload]; rfl
  · rw [O.timers]
  · refine credit_effect (sup := note.superseded) (old := t0.active_timer) (mid := t1.active_timer) (next := t2.active_timer)
      armed once sync mem hostKind owner call place does feedback rfl ?_ ?_ ?_ rfl ?_ ?_ answers
    · rw [flowOf, ← mine]; exact (armed_lookup flowsOnce C.generator).trans before'
    · rw [flowOf, ← mine, ← flow3]
      change (armedIn s'.roce_selective s'.generators.val).lookup _ = _
      rw [sel, writes]; exact (armed_lookup once2 at2).trans after'
    · rw [flowOf, ← mine]
      change besides _ (armedIn s'.roce_selective s'.generators.val) = _
      rw [sel, writes]; exact armed_others flow3 (fun _ _ => rfl) C.generator
    · rcases H.timer with ⟨same', none', _⟩ | ⟨none', all⟩
      · exact .inl ⟨same', none'⟩
      · exact .inr ⟨none', all⟩
    · rcases times with ⟨none', same'⟩ | ⟨e, one', two, three, four⟩
      · exact .inl ⟨none', same'⟩
      · exact .inr ⟨e, one', two, three, four⟩
  · intro R N l
    have eq : ({ rest := N.rest, wake := N.wake, waiting := l.2
                 join := ⟨false, ps.map (·.id.val), [], [], l.1⟩, ops := issues a tm ready } : Plan Kept) =
        advances (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a (erase s')
          (TcpLedger.slice (sends s) shown.tcp_sent_segments) ps tm ready := by
      rw [show N.rest = _ from rests, show N.wake = _ from O.wake]
      rfl
    exact Eq.mpr (congrArg (fun plan => replies .host _ a plan _) eq) does

end DispatchProof.HostArm
