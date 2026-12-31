import Proof.Dispatch.TcpRows
import Proof.Dispatch.HostJoin
import Proof.Dispatch.HostCase
import Proof.Dispatch.TimeoutRoute
import Proof.Dispatch.Split

/-! # The arm of a TCP timeout

`tcp_timeouts` proves the arm of `HostRetransmissionTimeout` on the shipped handler
for a TCP timer, stale or due, with and without per-packet spraying. The payload of
a TCP timer is a data packet, which may have left the host or the store. So the
dispatcher sends every timer without a queue pair's token to TCP
(`dispatched_tcp`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm
open TcpTimeout (Moved Ready moved timeouts timeouts_unique)

variable {sentBits : SentBits}

/-- The rows of one call, in D1i's form. -/
theorem _root_.DispatchProof.TcpTimeout.Moved.seats {SPRAY : Bool} {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {t : scalar.HostTables}
    {h h2 : RustTime.image.HostState} {ps : List RustTime.image.PacketDescriptor} {plan : Plan Kept} {blank out : Children}
    (M : Moved SPRAY sentBits x y node a t h h2 ps plan blank out) (real : Real (hostStorage sentBits) x)
    (table : tableOf x.hosts = some t) (hostAt : t.states.val[node.state_slot.val]? = some h) (mark : Bool) :
    Seats sentBits x y node.state_slot.val (row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h)
      (row sentBits t.indices.val y.tcp_sent_segments y.image node.state_slot.val h2)
      plan.join mark h.next_origin_seq plan.ops.length := by
  obtain ⟨whole, net, switches, _⟩ := M.same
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
      absent := fun p mem => ?_, enter := fun p mem => ?_, kept := fun p old e' now => ?_
      intact := fun p mem => ?_, lengths := fun p _ => congrFun M.lengths p }
  · have here : (hosts sentBits x)[node.state_slot.val]? =
        some (row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h) := by
      simp only [hosts, List.getElem?_mapIdx, table_states table, table_indices table, hostAt, Option.map_some]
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
    exact ⟨_, M.enters d inside, by rw [M.join]; simp [(M.data d inside).1], rfl, rfl⟩
  · rw [news] at old
    have now := (M.kept p old).symm.trans now
    exact ⟨e', now, .refl _, rfl, rfl⟩
  · rw [news] at mem
    obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
    rintro ⟨e, now, cut⟩
    obtain rfl := Option.some.inj ((M.enters d inside).symm.trans now)
    rw [(M.data d inside).2.1] at cut; cases cut

/-! ## One sender for each flow -/

/-- **A flow has one sender in the image**: at one host, and there at one place. -/
def OneSender (net : RustTime.image.SimulationImage) : Prop :=
  ∀ {i j : Nat} {h k : RustTime.image.HostState} {p q : Nat} {g g' : RustTime.image.FlowGeneratorState},
    net.host_states.val[i]? = some h → net.host_states.val[j]? = some k → h.generators.val[p]? = some g →
    k.generators.val[q]? = some g' → g.flow = g'.flow → i = j ∧ p = q

theorem OneSender.single {net : RustTime.image.SimulationImage} (one : OneSender net) : Edges.Single net := by
  intro s inS g inG s' inS' g' inG' flow
  obtain ⟨i, hostI⟩ := List.mem_iff_getElem?.mp inS
  obtain ⟨j, hostJ⟩ := List.mem_iff_getElem?.mp inS'
  obtain ⟨p, atP⟩ := List.mem_iff_getElem?.mp inG
  obtain ⟨q, atQ⟩ := List.mem_iff_getElem?.mp inG'
  obtain ⟨rfl, rfl⟩ := one hostI hostJ atP atQ flow
  obtain rfl := Option.some.inj (hostI.symm.trans hostJ)
  exact Option.some.inj (atP.symm.trans atQ)

/-- No call changes the flows of the senders, so a state of the run has one sender too. -/
theorem OneSender.still {net : RustTime.image.SimulationImage} {x : Rust} (one : OneSender net) (still : Still net x)
    {i j : Nat} {h k : RustTime.image.HostState} {p q : Nat} {g g' : RustTime.image.FlowGeneratorState}
    (hostI : (HostArm.states x.hosts)[i]? = some h) (hostJ : (HostArm.states x.hosts)[j]? = some k)
    (atP : h.generators.val[p]? = some g) (atQ : k.generators.val[q]? = some g') (flow : g.flow = g'.flow) :
    i = j ∧ p = q := by
  have first : ∀ {i p : Nat} {h : RustTime.image.HostState} {g : RustTime.image.FlowGeneratorState}, (HostArm.states x.hosts)[i]? = some h → h.generators.val[p]? = some g →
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

/-- **What the timeout needs of the state**, from what the run says of it. -/
theorem ready_of {net : RustTime.image.SimulationImage} {x : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw}
    {t : scalar.HostTables} {h : RustTime.image.HostState} (one : OneSender net) (still : Still net x)
    (table : tableOf x.hosts = some t) (hostAt : t.states.val[node.state_slot.val]? = some h)
    (declared : node.id.val < x.image.nodes.val.length)
    (unused : ∀ id, id % x.image.nodes.val.length = node.id.val → h.next_payload_seq.val ≤ id / x.image.nodes.val.length →
      recordIn (HostArm.recordsOf h.pfc) id = none ∧ replyIn (HostArm.optionsOf h.tcp_receivers) id = none ∧
      replyIn (HostArm.bitmapsOf h.swift_receivers) id = none) : Ready x node a t h := by
  have eq : HostArm.states x.hosts = t.states.val := table_states table
  have here : (HostArm.states x.hosts)[node.state_slot.val]? = some h := eq ▸ hostAt
  refine ⟨fun g mem s kind => ((TcpCounts.counted_tcp kind).mp (at_host still.counted here g mem)).1.valid, declared,
    fun position q g k atP finds atQ => ?_, fun g mem j h' other apart g' mem' flow => ?_, unused⟩
  · obtain ⟨i, index, first⟩ := finds
    have index : (HostArm.indices x.hosts)[node.state_slot.val]? = some i := by rw [table_indices table]; exact index
    have flow := found_flow still here index first atQ
    exact UScalar.eq_of_val_eq (one.still still here here atQ atP flow).2
  · obtain ⟨p, _, atP⟩ := List.getElem_of_mem mem
    obtain ⟨q, _, atQ⟩ := List.getElem_of_mem mem'
    exact apart (one.still still (eq ▸ other) here (List.getElem?_eq_some_iff.mpr ⟨_, atQ⟩)
      (List.getElem?_eq_some_iff.mpr ⟨_, atP⟩) flow).1

/-- **The arm of a TCP timeout**, with and without spraying. `tcp`
    says that the dispatcher sends the timer to the TCP handler. `one` and `small` are
    facts about the image, and so is `sprayer`: with spraying there is a sprayer. `starts` says that the data of a flow
    starts at the host with the flow's sender. -/
theorem tcp_timeouts {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length)
    (tcp : ∀ {x y s n a old out}, reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = .RetransmissionTimeout → Real (hostStorage sentBits) x →
      d.ops.dispatch_into x n .HostRetransmissionTimeout a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧
        scalar.host.timeout.TransitionState.host_tcp_timeout SPRAY x n a blank = ok (.Ok (), y, out))
    (sprayer : Sprayer SPRAY net)
    (tabled : ∀ {x s}, reached x s → ∃ t, tableOf x.hosts = some t)
    (one : OneSender net) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (HostArm.states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout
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
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      .HostRetransmissionTimeout a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have told := run.marked there called
  have cuts := run.cuts there called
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
      exact List.length_mapIdx.trans (congrArg List.length (table_states table))
    exact ⟨_, List.getElem?_eq_getElem (size ▸ fits)⟩
  have stateAt : (HostArm.states x.hosts)[n.state_slot.val]? = some h := by rw [table_states table]; exact hostAt
  have still := run.still there
  have lengths : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact nodes
  -- A queued packet with an id of this host is older than its counter.
  have rowAt : ((hostStorage sentBits).rows x .host)[n.state_slot.val]? =
      some (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h) := by
    change (hosts sentBits x)[n.state_slot.val]? = _
    simp only [hosts, List.getElem?_mapIdx, table_states table, table_indices table, hostAt, Option.map_some]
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
  have sorted : TcpLedger.Ordered x.tcp_sent_segments.entries := still.sent.order
  have rowHere : (hosts sentBits x)[n.state_slot.val]? = _ := rowAt
  have unused : ∀ id, id % x.image.nodes.val.length = n.id.val → h.next_payload_seq.val ≤ id / x.image.nodes.val.length →
      recordIn (HostArm.recordsOf h.pfc) id = none ∧ replyIn (HostArm.optionsOf h.tcp_receivers) id = none ∧
      replyIn (HostArm.bitmapsOf h.swift_receivers) id = none := by
    intro p home low
    rw [lengths] at home low
    have fresh : ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter before p := by
      intro below
      have := below _ mem ((owner.trans (congrArg (·.val) own).symm).trans home.symm)
      rw [here] at this
      exact absurd this (Nat.not_lt.mpr low)
    have none' : HostArm.held x _ p = SideRecords.empty := run.blank there p fresh _ mem
    unfold HostArm.held at none'
    dsimp only at none'
    rw [stateAt] at none'
    exact ⟨congrArg SideRecords.hops none', congrArg SideRecords.sack none', congrArg SideRecords.bitmap none'⟩
  obtain ⟨h2, ps, plan, M⟩ := moved (sentBits := sentBits) real.whole table real.store hostAt own
    (ready_of one still table hostAt
      (by rw [lengths, congrArg (·.val) own, ← owner]; exact small _ mem) unused) (still.counted.row rowHere) sorted older ran
  have seats := M.seats real table hostAt (fix.marks a)
  obtain ⟨rows, batch, wires, sent⟩ := M.sent
  obtain ⟨_, netY, switches, timers⟩ := M.same
  have news : plan.join.fresh ++ plan.join.later = ps.map (·.id.val) := by rw [M.join]; simp
  have unissued : ∀ q ∈ ps, ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter before q.id.val := by
    intro q inside below
    obtain ⟨l, r, _⟩ := M.numbered q inside
    rw [lengths] at l r
    have := below _ mem ((owner.trans (congrArg (·.val) own).symm).trans l.symm)
    rw [here] at this
    have this : q.id.val / image.nodes.length < h.next_payload_seq.val := this
    omega
  -- A new id has no choice yet, so each new packet gets its path here.
  have drawn := (sprayer.steers still).injected (back := fun _ => True) M.injects (fun q inside => run.unnoted there _ (.inl (unissued q inside))) M.distinct
  have stored : ∀ q ∈ ps, (reads (H := Kept) SPRAY net fits payloads).identity shown q.id.val = some (factsOf q) :=
    fun q inside => identity_whole (M.enters q inside) (by rw [show kindOf q.kind = _ from (M.data q inside).2.1]; decide)
  have silent : fix.marks a = false := run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])
  have grows : (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h).rest.payloads ≤
      (row sentBits t.indices.val shown.tcp_sent_segments shown.image n.state_slot.val h2).rest.payloads := M.grows
  refine Seats.shown (plan := plan) seats ?apart (filled there) owned ids distinct run.quiet told buf held rest' sync wf live
    mem owner (by rw [shape, kindA]; rfl) ?event (by simp [kindA]) (by simp [kindA]) (by simp [kindA]) ?stays ?arrives ?order
    grows (by rw [news]; exact M.distinct) ?counted (by rw [M.join]) ?brought ?own ?again ?starts ?heads ?home ?onward (run.booked there) (run.carried there)
    empty batch wires (by rw [here]; exact M.does.seen rfl rfl rfl rfl rfl) M.wake M.rest M.waiting timers still
    (drawn.preserves M.store fun p mem => by
      obtain ⟨q, is, rfl⟩ := List.mem_map.mp mem
      exact .inl (M.absent q is)) (fun p now => (drawn.noted p now).imp_right fun inside => ?noted) M.renewed M.flag M.form (.logs still one.single stateAt M.logs) ?shows ?fit ?laters
    ?queued ?records M.does.due_now ?holds ?logs stays cuts (fun o inside wake => .inl (M.does.names o inside wake)) run.mode
    ⟨ps, M.books, ?books, drawn.drives M.distinct (fun q is => .inr (M.data q is).2.1) nofun⟩
  case holds =>
    rintro _ ((is | is) | books)
    · change kind a.kind = _ at is; rw [kindA] at is; cases is
    · change kind a.kind = _ at is; rw [kindA] at is; cases is
    · have is : kind a.kind = _ := books.1
      rw [kindA] at is; cases is
  case logs =>
    refine seats.logs (fun p inside => by
      rw [news] at inside; obtain ⟨q, is, rfl⟩ := List.mem_map.mp inside; exact unissued q is) M.adds
      fun q inside => ⟨⟨_, M.enters q inside, rfl⟩, ?_⟩
    rw [M.join]
    exact M.order.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem inside))
  case apart =>
    refine ⟨fun p old => .inl ?_, fun p f old at' gone => .inl ⟨f, ?_, gone⟩, fun p old gone => ?_⟩
    rotate_right
    · rw [news] at old
      unfold content at gone ⊢
      rw [show packets shown p = packets x p from M.kept p old]; exact gone
    · rw [news] at old
      exact congrArg (Option.map resident) (M.kept p old)
    · rw [news] at old
      exact (M.kept p old).symm.trans at'
  case noted =>
    rw [M.join]
    exact M.order.mem_iff.mpr (List.mem_append_right _ inside)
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
    · exact .inl ⟨target, plain, .inl kind⟩
    · exact .inl ⟨target, plain, .inr (.inr (.inl kind))⟩
  case laters =>
    intro r inside is
    obtain ⟨_, _, k | k⟩ := sent r inside <;> rw [is] at k <;> cases k
  case onward =>
    intro r inside is
    obtain ⟨_, _, k | k⟩ := sent r inside <;> rw [is] at k <;> cases k
  case again =>
    intro r inside _ _ books
    have := And.left books
    obtain ⟨_, _, k | k⟩ := sent r inside <;> simp [Recorded.wire, EventProof.wire, k, kind] at this
  case starts =>
    intro p inside
    rw [news] at inside
    obtain ⟨q, drawn, rfl⟩ := List.mem_map.mp inside
    obtain ⟨_, data, sender⟩ := M.data q drawn
    exact starts there mem rfl stateAt (run.made there called _ _ (stored q drawn) (unissued q drawn)
      (sized _ (Segments.fits still one.single stateAt M.logs q drawn))) data sender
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
    rw [show packets shown q.id.val = _ from M.enters q drawn] at at'
    cases at'
    exact sized _ (Segments.fits still one.single stateAt M.logs q drawn)
  case queued =>
    intro p inside
    rw [M.join] at inside
    obtain ⟨q, isNew, rfl⟩ := List.mem_map.mp (by simpa [Join.own] using inside : p ∈ ps.map (·.id.val))
    have at' : packets shown q.id.val = _ := M.enters q isNew
    refine ⟨⟨_, at', ?_⟩, ?_⟩
    · simp [Facts.travels, factsOf, (M.data q isNew).2.1, PacketKind.deliveryLane]
    · exact drawn.chosen netY isNew at'
  case books =>
    rw [silent]
    refine sourced_same listed (by rw [M.join]; simp [Join.own]) fun q isNew => ?_
    refine ⟨run.made there called _ _ (stored q isNew) (unissued q isNew)
      (sized _ (Segments.fits still one.single stateAt M.logs q isNew)), (M.data q isNew).1, fun marked => ?_⟩
    obtain ⟨l, r, _⟩ := M.numbered q isNew
    rw [lengths] at l r
    have := sync.valid.2.2.2.2.2.2.2.1.held _ mem _ ((sync.valid.2.2.2.2.1.marks _ mem).2 _ marked).1 _ mem
      ((owner.trans (congrArg (·.val) own).symm).trans l.symm)
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr r)
  case records =>
    intro m _ p
    left
    exact held_host (slot := n.state_slot.val) (t := h) (t' := h2) stateAt M.states switches (fun _ _ => by rw [M.port.2.2.1])
      (fun _ _ => by rw [M.port.2.2.2.1]) (fun _ _ => by rw [M.port.2.2.2.2])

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

/-- What a host timeout does: the timeout of a queue pair for a token, and the TCP
    timeout for any other timer. -/
abbrev Timeout (image : SimulationImage (family (Role Kept))) : Body (family (Role Kept)) :=
  Split (fun _ a _ => Ticks image a) (Alarms image (Renews (tokenFlow image) anyQp)) (Queues image timeouts)

/-- **The arm of `HostRetransmissionTimeout` for RoCE and TCP together**, on the
    shipped dispatcher: Go-back-N, selective repeat, HPCC and TCP, in any mix that the
    validator accepts (`apart`). With spraying the segment that is sent again gets
    a new path. Runs with Swift are in `swift_host_timeouts`. -/
theorem host_timeouts {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (nodes : net.nodes.val.length = image.nodes.length)
    (routes : Routes d .HostRetransmissionTimeout
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout HPCC SPRAY))
    (tokens : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .RetransmissionTimeout →
      Ticks image a → ∃ e, packets x a.payload.val = some e ∧ Token HPCC e.descriptor.kind)
    (apart : HPCC = true → net.host_states.val.any (·.roce_selective.isSome) = false)
    (listed : Listed image fix.identity) (validTokens : Tokens image net)
    (spares : ∀ {net flow sel position g a new}, anyQp net flow sel position g a (some new) →
      g.flow = flow → Counted sel g → Spares sel g new)
    (sprayer : Sprayer SPRAY net)
    (tabled : ∀ {x s}, reached x s → ∃ t, tableOf x.hosts = some t)
    (one : OneSender net) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout (Timeout image) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Timeout image) fix.marks .HostRetransmissionTimeout := by
  refine Arm.split (on := fun _ _ a => Ticks image a) (fun _ _ _ _ => .rfl) ?_ ?_
  · refine queue_pair_timeouts owned ids oracle distinct validTokens (fun {x _ _ _ _ _ _} there live due real _ ran => ?_) listed spares
      (run.only fun _ _ on call => .inl ⟨on, call⟩) (buf.only _) held rest'
    obtain ⟨on, ran⟩ := Driver.only_ran ran
    obtain ⟨blank, empty, ran⟩ := routes ran
    obtain ⟨e, stored, token⟩ := tokens there live.1 due on
    obtain ⟨z, same, ran⟩ := dispatched real stored token (run.still there).plain (fun hpcc => (run.still there).flag.trans (apart hpcc)) ran
    exact ⟨blank, z, empty, ⟨e, stored, by rcases token with kind | ⟨_, kind⟩ <;> simp [kind, kindOf, Deferred]⟩, same, ran⟩
  · refine tcp_timeouts owned ids oracle distinct listed nodes (fun {x _ _ _ a _ _} there _ _ real ran => ?_) sprayer tabled one small filled
      starts sized (run.only fun _ _ off call => .inr ⟨off, call⟩) (buf.only _) held rest'
    obtain ⟨off, ran⟩ := Driver.only_ran ran
    obtain ⟨blank, empty, ran⟩ := routes ran
    refine ⟨blank, empty, dispatched_tcp real (HPCC := HPCC) (fun e stored token => off ?_) ran⟩
    unfold Ticks
    rw [listed.packet (run.known there _ _ (identity_whole stored (by rcases token with kind | ⟨_, kind⟩ <;> simp [kind, kindOf])))]
    rcases token with kind | ⟨_, kind⟩ <;> simp [factsOf, kind, kindOf]

/-- What the scheduling results need of a host timeout. -/
theorem host_timeouts_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    (machine : MachineState (family (Role Kept))) : Lawful image choice (Timeout image) :=
  (timeouts_lawful machine).split (tcp_timeouts_lawful machine)

end DispatchProof.HostArm
