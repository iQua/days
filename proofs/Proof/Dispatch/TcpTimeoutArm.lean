import Proof.Dispatch.TcpRows
import Proof.Dispatch.HostJoin
import Proof.Dispatch.TimeoutRoute
import Proof.Dispatch.Split

/-! # The arm of a TCP timeout

`tcp_timeouts` proves the arm of `HostRetransmissionTimeout` on the shipped handler
for a TCP timer, stale or due, in runs without spraying and without HPCC. The payload of
a TCP timer is a data packet, which may have left the host or the store. So the
dispatcher sends every timer without a queue pair's token to TCP
(`dispatched_tcp`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm
open TcpTimeout (Moved Ready moved timeouts timeouts_unique)

variable {sentBits : SentBits}

/-- The rows of one call, in D1i's form. -/
theorem _root_.DispatchProof.TcpTimeout.Moved.seats {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {t : scalar.HostTables}
    {h h2 : RustTime.image.HostState} {ps : List RustTime.image.PacketDescriptor} {plan : Plan Kept} {blank out : Children}
    (M : Moved sentBits x y node a t h h2 ps plan blank out) (real : Real (hostStorage sentBits) x)
    (table : x.hosts = .Table t) (hostAt : t.states.val[node.state_slot.val]? = some h) (mark : Bool) :
    Seats sentBits x y node.state_slot.val (row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h)
      (row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2)
      plan.join mark h.next_origin_seq plan.ops.length := by
  obtain ⟨whole, net, switches, _, _⟩ := M.same
  obtain ⟨busy, departed, _⟩ := M.port
  obtain ⟨rows, batch, wires, _⟩ := M.sent
  have count : h2.next_origin_seq.val = h.next_origin_seq.val + plan.ops.length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  have news : plan.join.fresh ++ plan.join.later = ps.map (·.id.val) := by rw [M.join]; simp
  refine
    { old := ?_, own := M.hosts, switches := ?_, same := ?_, start := rfl, whole := whole
      single := fun s mem => real.single s (switches ▸ mem), store := M.store, net := net
      absent := fun p mem => ?_, enter := fun p mem => ?_, kept := fun p old e' now => ?_ }
  · have here : (hosts sentBits x)[node.state_slot.val]? =
        some (row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h) := by
      simp only [hosts, List.getElem?_mapIdx, table, states, indices, hostAt, Option.map_some]
    exact here
  · change y.switch_states.val.mapIdx _ = x.switch_states.val.mapIdx _
    rw [switches, M.tables.1, M.tables.2, net]
  · rw [M.join]
    simp only [row, busy, departed, count]
  · rw [news] at mem
    obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
    exact M.absent d inside
  · rw [news] at mem
    obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, M.enters d inside, by rw [M.join]; simp [(M.data d inside).1], rfl⟩
  · rw [news] at old
    have now := (M.kept p old).symm.trans now
    exact ⟨e', now, .refl _, rfl, rfl⟩

/-- **The arm of a TCP timeout**, in runs without spraying and without HPCC. `tcp`
    says that the dispatcher sends the timer to the TCP handler. `ready` collects
    what the handler needs of a reached state. `starts` says that the data of a flow
    starts at the host with the flow's sender. -/
theorem tcp_timeouts {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (nodes : net.nodes.val.length = image.nodes.length)
    (tcp : ∀ {x y s n a old out}, reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = .RetransmissionTimeout → Real (hostStorage sentBits) x →
      d.ops.dispatch_into x n .HostRetransmissionTimeout a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧
        scalar.host.timeout.TransitionState.host_tcp_timeout false x n a blank = ok (.Ok (), y, out))
    (tabled : ∀ {x s}, reached x s → ∃ t, x.hosts = .Table t)
    (ready : ∀ {x s t h} {n : RustTime.image.NodeDescriptor} {a : Raw}, reached x s → x.hosts = .Table t →
      t.states.val[n.state_slot.val]? = some h → project fix.marks a ∈ s.pending → a.kind = .RetransmissionTimeout →
      n.id = a.target → Ready x n a t h)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (HostArm.states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads false net fits payloads).timers x y s n .HostRetransmissionTimeout a old out →
      ∀ p t, (reads (H := Kept) false net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) false net fits payloads).counter s p → fits t)
    (run : InRun d image (reads false net fits payloads) course fix .HostRetransmissionTimeout
      (Queues image timeouts) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image timeouts) fix.marks .HostRetransmissionTimeout := by
  refine ⟨Queues.protocol ids oracle, ?_⟩
  intro x shown before n h' a old children slot this sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real : Real (hostStorage sentBits) x := sync.valid.2.2.1
  have called : Call d image fix.marks (reads (H := Kept) false net fits payloads).timers x shown before n
      .HostRetransmissionTimeout a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have told := run.marked there called
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have shape : handler .HostRetransmissionTimeout = (.host, .retransmissionTimeout) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RetransmissionTimeout := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  obtain ⟨t, table⟩ := tabled there
  obtain ⟨blank, empty, ran⟩ := tcp there live kindA real ran
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  rw [slotted] at read
  obtain ⟨h, hostAt⟩ : ∃ h, t.states.val[n.state_slot.val]? = some h := by
    have fits := sync.valid.2.1 _ mem
    have size : ((hostStorage sentBits).rows x .host).length = t.states.val.length := by
      refine List.length_mapIdx.trans ?_
      rw [table]; rfl
    exact ⟨_, List.getElem?_eq_getElem (size ▸ fits)⟩
  have stateAt : (HostArm.states x.hosts)[n.state_slot.val]? = some h := by rw [table]; exact hostAt
  have still := run.still there
  have lengths : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact nodes
  -- A queued packet with an id of this host is older than its counter.
  have rowAt : ((hostStorage sentBits).rows x .host)[n.state_slot.val]? =
      some (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h) := by
    change (hosts sentBits x)[n.state_slot.val]? = _
    simp only [hosts, List.getElem?_mapIdx, table, states, indices, hostAt, Option.map_some]
  have here := input read rowAt
  have older : ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = n.id.val →
      p.val / x.image.nodes.val.length < h.next_payload_seq.val := by
    intro p waits mine
    rw [lengths] at mine ⊢
    have := sync.valid.2.2.2.2.2.2.2.1.held _ mem p.val
      (by rw [here]; exact List.mem_append_left _ (List.mem_map_of_mem waits)) _ mem
      ((owner.trans (congrArg (·.val) own).symm).trans mine.symm)
    rw [here] at this
    exact this
  have sorted : TcpLedger.Ordered x.tcp_sent_segments.entries := still.ledger
  have rowHere : (hosts sentBits x)[n.state_slot.val]? = _ := rowAt
  obtain ⟨h2, ps, plan, M⟩ := moved (sentBits := sentBits) real.whole table real.store hostAt own
    (ready there table hostAt live.1 kindA own) (still.counted.row rowHere) sorted older ran
  have seats := M.seats real table hostAt (fix.marks a)
  obtain ⟨rows, batch, wires, sent⟩ := M.sent
  obtain ⟨_, netY, switches, timers, sprayY⟩ := M.same
  have news : plan.join.fresh ++ plan.join.later = ps.map (·.id.val) := by rw [M.join]; simp
  have unissued : ∀ q ∈ ps, ¬Below image (reads (H := Kept) false net fits payloads).counter before q.id.val := by
    intro q inside below
    obtain ⟨l, r, _⟩ := M.numbered q inside
    rw [lengths] at l r
    have := below _ mem ((owner.trans (congrArg (·.val) own).symm).trans l.symm)
    rw [here] at this
    have this : q.id.val / image.nodes.length < h.next_payload_seq.val := this
    omega
  have stored : ∀ q ∈ ps, (reads (H := Kept) false net fits payloads).identity shown q.id.val = some (factsOf q) :=
    fun q inside => by
      change (packets shown q.id.val).map _ = _
      rw [show packets shown q.id.val = _ from M.enters q inside]; rfl
  have silent : fix.marks a = false := run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])
  have grows : (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h).rest.payloads ≤
      (row sentBits t.indices.val shown.tcp_sent_segments shown.image n.state_slot.val h2).rest.payloads := M.grows
  refine Seats.shown (plan := plan) seats ?apart (filled there) owned ids distinct run.quiet told buf held rest' sync wf live
    mem owner (by rw [shape, kindA]; rfl) ?event (by simp [kindA]) (by simp [kindA]) (by simp [kindA]) ?stays ?arrives ?order
    grows (by rw [news]; exact M.distinct) ?counted (by rw [M.join]) ?brought ?own ?again ?starts ?heads ?home (run.booked there) (run.carried there)
    empty batch wires (by rw [here]; exact M.does) M.wake M.rest M.waiting timers still (KeepsPaths.of netY sprayY) M.renewed M.flag M.sorted ?shows ?fit
    ?queued ?records stays
  case apart =>
    refine ⟨fun p old => .inl ?_, fun p f old at' gone => .inl ⟨f, ?_, gone⟩⟩
    · rw [news] at old
      exact congrArg (Option.map resident) (M.kept p old)
    · rw [news] at old
      exact (M.kept p old).symm.trans at'
  case event => rw [silent]; intro on; cases on
  case stays => rw [M.join]; simp
  case arrives => rw [M.join]; simp
  case order =>
    rw [M.join]
    refine M.order.trans (List.Perm.of_eq ?_)
    change _ = h.queue.contents.map (·.val) ++ [] ++ ps.map (·.id.val)
    rw [List.append_nil]
  case counted =>
    intro p inside
    rw [news] at inside
    obtain ⟨q, drawn, rfl⟩ := List.mem_map.mp inside
    obtain ⟨l, r, u⟩ := M.numbered q drawn
    rw [lengths] at l r u
    exact ⟨l.trans ((congrArg (·.val) own).trans owner.symm), r, u⟩
  case brought =>
    rw [M.join]
    refine List.filterMap_eq_nil_iff.mpr fun r inside => ?_
    rcases (sent r inside).2.2 with k | k <;> simp [Join.brings, k]
  case own =>
    intro r inside
    obtain ⟨target, plain, kind | kind⟩ := sent r inside
    · exact ⟨target, plain, .inl kind⟩
    · exact ⟨target, plain, .inr (.inr (.inl kind))⟩
  case again =>
    intro r inside _ _ books
    have := And.left books
    obtain ⟨_, _, k | k⟩ := sent r inside <;> simp [Recorded.wire, EventProof.wire, k, kind] at this
  case starts =>
    intro p inside
    rw [news] at inside
    obtain ⟨q, drawn, rfl⟩ := List.mem_map.mp inside
    obtain ⟨_, data, sender⟩ := M.data q drawn
    exact starts there mem rfl stateAt (run.made there called _ _ (stored q drawn) (unissued q drawn)) data sender
  case heads =>
    intro r inside is
    obtain ⟨_, _, k | k⟩ := sent r inside <;> rw [is] at k <;> cases k
  case home => rw [M.join]; simp
  case shows =>
    intro p old
    rw [news] at old
    exact .inl (by unfold content; rw [show packets shown p = packets x p from M.kept p old])
  case fit =>
    intro p inside f at'
    rw [news] at inside
    obtain ⟨q, drawn, rfl⟩ := List.mem_map.mp inside
    exact sized there called _ _ (by simp [reads, at']) (unissued q drawn)
  case queued =>
    intro p inside
    rw [M.join] at inside
    obtain ⟨q, drawn, rfl⟩ := List.mem_map.mp (by simpa [Join.own] using inside : p ∈ ps.map (·.id.val))
    have at' : packets shown q.id.val = _ := M.enters q drawn
    refine ⟨⟨_, at', ?_⟩, ?_⟩
    · simp [Facts.travels, factsOf, (M.data q drawn).2.1, PacketKind.deliveryLane]
    · unfold chosenPath decodes
      rw [at']
      simp [Result.match.ok]
  case records =>
    intro m _ p
    left
    refine held_host (slot := n.state_slot.val) (t := h) (t' := h2) stateAt M.states switches fun _ _ => ?_
    rw [M.port.2.2]

/-- What the scheduling results need of this arm. -/
theorem tcp_timeouts_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    (machine : MachineState (family (Role Kept))) : Lawful image choice (Queues image timeouts) :=
  Queues.lawful timeouts_unique machine

/-- The timer carries no queue pair's token: its packet is gone or is not one. -/
def Tokenless (HPCC : Bool) (x : Rust) (a : Raw) : Prop :=
  ∀ e, packets x a.payload.val = some e → ¬Token HPCC e.descriptor.kind

/-- **The shipped dispatcher runs the TCP handler** for a timer without a token. -/
theorem dispatched_tcp {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (real : Real (hostStorage sentBits) x) (tokenless : Tokenless HPCC x a)
    (run : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout HPCC SPRAY x node a
      blank = ok (.Ok (), y, out)) :
    scalar.host.timeout.TransitionState.host_tcp_timeout SPRAY x node a blank = ok (.Ok (), y, out) := by
  have branch : ∀ {HPCC SELECTIVE : Bool}, Tokenless HPCC x a →
      scalar.host.timeout.TransitionState.host_retransmission_timeout HPCC SPRAY SELECTIVE x node a blank =
        ok (.Ok (), y, out) →
      scalar.host.timeout.TransitionState.host_tcp_timeout SPRAY x node a blank = ok (.Ok (), y, out) := by
    intro HPCC SELECTIVE tokenless run
    unfold scalar.host.timeout.TransitionState.host_retransmission_timeout at run
    obtain ⟨o, got, run⟩ := bound run
    have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
      StoreProof.reads x.packets real.store a.payload
    have eq := same (get.symm.trans got)
    have there : packets x a.payload.val = o.map StoreProof.entryOf := by
      simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, eq]
    cases o with
    | none =>
      obtain ⟨t, picked, run⟩ := bound run
      obtain rfl := same picked
      exact run
    | some r =>
      obtain ⟨t, picked, run⟩ := bound run
      have kinds : t = some r.descriptor.kind := by
        simp only [core.option.Option.map,
          scalar.host.timeout.TransitionState.host_retransmission_timeout.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ResidentPacketPacketKind.call_once]
          at picked
        obtain ⟨m, read, picked⟩ := bound picked
        rw [← same picked, ← same read]
      have other : ¬(r.descriptor.kind = .RocePacingTimer ∨ HPCC = true ∧ r.descriptor.kind = .HpccPacingTimer) :=
        tokenless _ there
      rw [kinds] at run
      cases k : r.descriptor.kind with
      | RocePacingTimer => exact absurd (.inl k) other
      | HpccPacingTimer =>
        cases HPCC with
        | true => exact absurd (.inr ⟨rfl, k⟩) other
        | false => rw [k] at run; exact run
      | _ => rw [k] at run; exact run
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout at run
  split at run
  · rename_i selective
    unfold scalar.host.timeout.TransitionState.host_retransmission_timeout_selective at run
    refine branch (HPCC := false) (fun e stored token => ?_) run
    rcases token with kind | ⟨on, _⟩
    · exact tokenless e stored (.inl kind)
    · cases on
  · exact branch tokenless run

/-- The timers with a queue pair's token. -/
def Ticks (image : SimulationImage (family (Role Kept))) (a : Raw) : Prop :=
  (image.packetIdentity a.payload.val).kind = .rocePacingTimer

/-- What a host timeout does: the timeout of a queue pair for a token, and the TCP
    timeout for any other timer. -/
abbrev Timeout (image : SimulationImage (family (Role Kept))) : Body (family (Role Kept)) :=
  Split (Ticks image) (Alarms image (Renews (tokenFlow image) anyQp)) (Queues image timeouts)

/-- **The arm of `HostRetransmissionTimeout` for RoCE and TCP together**, on the
    shipped dispatcher: Go-back-N, selective repeat and TCP, in any mix. Runs with
    HPCC, Swift or spraying are in `token_timeouts` and `swift_timeouts`, without
    TCP. `ready` collects what the TCP handler needs of a reached state. -/
theorem host_timeouts {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (nodes : net.nodes.val.length = image.nodes.length)
    (routes : Routes d .HostRetransmissionTimeout
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false false))
    (tokens : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .RetransmissionTimeout →
      Ticks image a → ∃ e, packets x a.payload.val = some e ∧ e.descriptor.kind = .RocePacingTimer)
    (flagged : ∀ {x s}, reached x s → x.has_selective_roce = false →
      ∀ h ∈ states x.hosts, h.roce_selective = none)
    (listed : Listed image fix.identity)
    (spares : ∀ {net flow pfc sel position g a new}, anyQp net flow pfc sel position g a (some new) →
      g.flow = flow → Counted sel g → Spares sel g new)
    (tabled : ∀ {x s}, reached x s → ∃ t, x.hosts = .Table t)
    (ready : ∀ {x s t h} {n : RustTime.image.NodeDescriptor} {a : Raw}, reached x s → x.hosts = .Table t →
      t.states.val[n.state_slot.val]? = some h → project fix.marks a ∈ s.pending → a.kind = .RetransmissionTimeout →
      n.id = a.target → Ready x n a t h)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads false net fits payloads).timers x y s n .HostRetransmissionTimeout a old out →
      ∀ p t, (reads (H := Kept) false net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) false net fits payloads).counter s p → fits t)
    (run : InRun d image (reads false net fits payloads) course fix .HostRetransmissionTimeout (Timeout image) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Timeout image) fix.marks .HostRetransmissionTimeout := by
  refine Arm.split ?_ ?_
  · refine queue_pair_timeouts owned ids oracle distinct (fun {x _ _ _ _ _ _} there live due real ran => ?_) listed spares
      (run.only fun on call => .inl ⟨on, call⟩) (buf.only _) held rest'
    obtain ⟨on, ran⟩ := Driver.only_ran ran
    obtain ⟨blank, empty, ran⟩ := routes ran
    obtain ⟨e, stored, kind⟩ := tokens there live.1 due on
    obtain ⟨z, same, ran⟩ := dispatched real stored (.inl kind) (flagged there) (by simp) ran
    exact ⟨blank, z, empty, ⟨e, stored, by simp [kind, kindOf, Deferred]⟩, same, ran⟩
  · refine tcp_timeouts owned ids oracle distinct nodes (fun {x _ _ _ a _ _} there _ _ real ran => ?_) tabled ready filled
      starts (fun there call => sized there call.whole.2) (run.only fun off call => .inr ⟨off, call⟩) (buf.only _) held rest'
    obtain ⟨off, ran⟩ := Driver.only_ran ran
    obtain ⟨blank, empty, ran⟩ := routes ran
    refine ⟨blank, empty, dispatched_tcp real (HPCC := false) (fun e stored token => off ?_) ran⟩
    unfold Ticks
    rw [listed.packet (run.known there _ _ (by simp only [reads, stored, Option.map_some]; rfl))]
    rcases token with kind | ⟨on, _⟩
    · simp [factsOf, kind, kindOf]
    · cases on

/-- What the scheduling results need of a host timeout. -/
theorem host_timeouts_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    (machine : MachineState (family (Role Kept))) : Lawful image choice (Timeout image) :=
  (timeouts_lawful machine).split (tcp_timeouts_lawful machine)

end DispatchProof.HostArm
