import Proof.Dispatch.TcpMoved
import Proof.Dispatch.Retimes
import Proof.Dispatch.Scope
import Proof.Dispatch.TokenKind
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
open TcpTimeout (Moved Ready timeouts timeouts_unique)

variable {sentBits : SentBits}

/-- The rows of one call, in D1i's form. -/
theorem _root_.DispatchProof.TcpTimeout.Moved.seats {SPRAY : Bool} {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {t : scalar.HostTables}
    {h h2 : RustTime.image.HostState} {ps : List RustTime.image.PacketDescriptor} {plan : Plan Kept} {blank out : Children}
    {moves : RoleState (family (Role Kept)) .host → Raw → Plan Kept → Prop} {gone : List scalar.SupersededTimer}
    (M : Moved moves gone SPRAY sentBits x y node a t h h2 ps plan blank out) (real : Real (hostStorage sentBits) x)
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
      single := by rw [switches, net]; exact real.single, store := M.store, net := net
      absent := fun p mem => ?_, enter := fun p mem => ?_, kept := fun p old e' now => ?_
      intact := fun p mem => ?_, lengths := fun p _ => congrFun M.lengths p }
  · have here : (hosts sentBits x)[node.state_slot.val]? =
        some (row sentBits t.indices.val x.tcp_sent_segments x.image node.state_slot.val h) := by
      simp only [hosts, List.getElem?_mapIdx, table_states table, table_indices table, hostAt, Option.map_some]
    exact here
  · change y.switch_states.val.mapIdx _ = x.switch_states.val.mapIdx _
    rw [switches, M.tables.1, M.tables.2, net]
  · rw [M.join]
    simp only [row, busy, departed, count]; rfl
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

/-- What the shipped handler of a timer is called with: `x` in the forms that the row lemmas read. -/
structure Ringing (x : Rust) (node : RustTime.image.NodeDescriptor) (a : Raw) (t : scalar.HostTables) (h : RustTime.image.HostState) : Prop where
  whole : x.local_node = none
  table : tableOf x.hosts = some t
  store : SourceTick.Inv x.packets
  host : t.states.val[node.state_slot.val]? = some h
  owner : node.id = a.target
  ready : Ready x node a t h
  counted : ∀ g ∈ h.generators.val, Counted h.roce_selective g
  boards : Boarded h.generators.val (scores h.tcp_receivers)
  sorted : TcpLedger.Ordered x.tcp_sent_segments.entries
  older : ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = node.id.val → p.val / x.image.nodes.val.length < h.next_payload_seq.val

/-- `note` of the row of a host, for a host. -/
def OnRow (note : Kept → Raw → List RustTime.image.PacketDescriptor → Prop) : ∀ k, RoleState (family (Role Kept)) k → Raw → List RustTime.image.PacketDescriptor → Prop
  | .host, st, a, ps => note st.privateState.rest a ps
  | .switch, _, _, _ => False

/-- **The arm of a timer of TCP senders**, with and without spraying, for a body that `into` makes from `Queues`. `calls` says what the
    handler of the timer does (`Moved`), and which timers these are. `note` says which packets it makes. The run gives each of them its identity. `one` and `small` are
    facts about the image, and so is `sprayer`: with spraying there is a sprayer. `starts` says that the data of a flow
    starts at the host with the flow's sender. -/
theorem timer_moves {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} {arm : model.TransitionHandler}
    {body : Body (family (Role Kept))} {moves : Retimer (Role Kept)} {note : Kept → Raw → List RustTime.image.PacketDescriptor → Prop} {scope : MachineState (family (Role Kept)) → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity) (tokens : Tokens image net)
    (nodes : net.nodes.val.length = image.nodes.length)
    (timely : ∀ {req}, TcpTimeout.Timely fun st b plan => moves .host st b plan req)
    (calls : ∀ {x y s n a old out}, scope s → reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      handler arm = ((descriptor n).kind, kind a.kind) → descriptor n ∈ image.nodes → Real (hostStorage sentBits) x →
      d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
      (descriptor n).kind = .host ∧ (a.kind = .RetransmissionTimeout ∨ a.kind = .PacingTimer ∧ ¬Deferred (image.packetIdentity a.payload.val).kind) ∧
        ∃ blank, blank.val = [] ∧ ∀ {t h}, Ringing x n a t h →
          ∃ h2 ps plan req, Moved (fun st b plan => moves .host st b plan req) req.toList SPRAY sentBits x y n a t h h2 ps plan blank out ∧
            note (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h).rest a ps)
    (into : ∀ {x y s n a old out seq rows req r}, scope s → reached x s →
      Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y s n arm a old out → y.superseded_timers.val = req.toList →
      (∃ ps, OnRow note _ (s.localState (descriptor n)) a ps ∧ ∀ q ∈ ps, fix.identity q.id.val = some (factsOf q) ∧
        ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter s q.id.val) →
      Queues image (fun k st b plan => moves k st b plan req) arm (descriptor n) a (fix.marks a) (s.localState (descriptor n)) seq rows none r →
      body arm (descriptor n) a (fix.marks a) (s.localState (descriptor n)) seq rows req { r with supersededTimer := Model.retired req })
    (sprayer : Sprayer SPRAY net)
    (tabled : ∀ {x s}, reached x s → ∃ t, tableOf x.hosts = some t)
    (one : OneSender net) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (HostArm.states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesFrom buf image body fix.marks arm scope := by
  intro x shown before n h' a old children slot prior this _ sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real : Real (hostStorage sentBits) x := sync.valid.2.2.1
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      h' a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have told := run.marked there called
  have cuts := run.cuts there called
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  obtain ⟨kindN, kindA, blank, empty, ran'⟩ := calls prior there live role mem real ran
  have enters := fun {seq rows req r} => into (seq := seq) (rows := rows) (req := req) (r := r) prior there called
  obtain ⟨t, table⟩ := tabled there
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
  obtain ⟨h2, ps, plan, req, M, noted⟩ := ran' ⟨real.whole, table, real.store, hostAt, own, ready_of one still table hostAt
    (by rw [lengths, congrArg (·.val) own, ← owner]; exact small _ mem) unused, still.counted.row rowHere, at_host still.boarded stateAt, sorted, older⟩
  have idle : x.superseded_timers.val = [] := sync.valid.1
  have timers' : shown.superseded_timers.val = req.toList := M.same.2.2.2.trans (by rw [idle, List.nil_append])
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
  have told' : ∃ ps, OnRow note _ (before.localState ⟨id, .host, n.state_slot.val⟩) a ps ∧ ∀ q ∈ ps, fix.identity q.id.val = some (factsOf q) ∧
      ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter before q.id.val :=
    ⟨ps, by rw [here]; exact noted, fun q inside => ⟨run.made there called _ _ (stored q inside) (unissued q inside)
      (sized _ (Segments.fits still one.single stateAt M.logs q inside)), unissued q inside⟩⟩
  have silent : fix.marks a = false := run.quiet a (by rcases kindA with k | ⟨k, _⟩ <;> simp [k]) (by rcases kindA with k | ⟨k, _⟩ <;> simp [k]) (by rcases kindA with k | ⟨k, _⟩ <;> simp [k])
  have grows : (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h).rest.payloads ≤
      (row sentBits t.indices.val shown.tcp_sent_segments shown.image n.state_slot.val h2).rest.payloads := M.grows
  refine Seats.placed (plan := plan) (body := body) (req := req) (timer := Model.retired req) (plans := fun k st b plan => moves k st b plan req) seats ?apart (filled there) owned ids distinct run.quiet told buf held rest' sync wf live
    mem owner role ?event (by rcases kindA with k | ⟨k, _⟩ <;> simp [k]) (by rcases kindA with k | ⟨k, _⟩ <;> simp [k]) (by rcases kindA with k | ⟨k, _⟩ <;> simp [k]) ?stays ?arrives ?order
    grows (by rw [news]; exact M.distinct) ?counted (by rw [M.join]) ?brought ?own ?again ?starts ?heads ?home ?onward (run.booked there) (run.carried there)
    empty batch wires (by rw [here]; exact timely.seen M.does rfl rfl rfl rfl rfl) M.wake M.rest M.waiting timers (fun call => enters timers' told' call) still
    (drawn.preserves M.store fun p mem => by
      obtain ⟨q, is, rfl⟩ := List.mem_map.mp mem
      exact .inl (M.absent q is)) (fun p now => (drawn.noted p now).imp_right fun inside => ?noted) M.renewed M.flag M.form (.logs still one.single stateAt M.logs) ?shows ?fit ?laters
    ?queued ?records (timely.due_now M.does) ?holds ?logs stays cuts (fun o inside wake => .inl (timely.names M.does o inside wake)) run.mode
    ⟨ps, M.books, ?books, drawn.drives M.distinct (fun q is => .inr (M.data q is).2.1) nofun⟩
  case holds =>
    rintro _ ((is | is) | books)
    · change kind a.kind = _ at is; rcases kindA with k | ⟨k, _⟩ <;> rw [k] at is <;> cases is
    · change kind a.kind = _ at is; rcases kindA with k | ⟨k, _⟩ <;> rw [k] at is <;> cases is
    · rcases kindA with k | ⟨_, k⟩
      · have is : kind a.kind = _ := books.1
        rw [k] at is; cases is
      · exact absurd books.2 k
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
    rcases (sent r inside).2.2 with k | k | ⟨k, _⟩ <;> simp [Join.brings, k]
  case own =>
    intro r inside
    obtain ⟨target, plain, kind | kind | ⟨kind, e, tick, eq⟩⟩ := sent r inside
    · exact .inl ⟨target, plain, .inl kind⟩
    · exact .inl ⟨target, plain, .inr (.inr (.inl kind))⟩
    · exact .inl ⟨target, plain, .inr (.inl ⟨kind, eq ▸ .inl (tokens.departing still (List.mem_of_getElem? stateAt) tick)⟩)⟩
  case laters =>
    intro r _ _ later
    rw [M.join] at later; cases later
  case onward =>
    intro r inside is
    obtain ⟨_, _, k | k | ⟨k, _⟩⟩ := sent r inside <;> rw [is] at k <;> cases k
  case again =>
    intro r inside _ _ books
    have := And.left books
    obtain ⟨_, _, k | k | ⟨k, e, tick, eq⟩⟩ := sent r inside
    · simp [Recorded.wire, EventProof.wire, k, kind] at this
    · simp [Recorded.wire, EventProof.wire, k, kind] at this
    · have token := tokens.departing still (List.mem_of_getElem? stateAt) tick
      have note : Deferred (image.packetIdentity r.event.payload.val).kind := And.right books
      rw [eq, token] at note; simp [Deferred] at note
  case starts =>
    intro p inside
    rw [news] at inside
    obtain ⟨q, drawn, rfl⟩ := List.mem_map.mp inside
    obtain ⟨_, data, sender⟩ := M.data q drawn
    exact starts there mem rfl stateAt (run.made there called _ _ (stored q drawn) (unissued q drawn)
      (sized _ (Segments.fits still one.single stateAt M.logs q drawn))) data sender
  case heads =>
    intro r inside is
    obtain ⟨_, _, k | k | ⟨k, _⟩⟩ := sent r inside <;> rw [is] at k <;> cases k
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

/-- **The arm of a TCP timeout**, with and without spraying. `tcp`
    says that the dispatcher sends the timer to the TCP handler. `one` and `small` are
    facts about the image, and so is `sprayer`: with spraying there is a sprayer. `starts` says that the data of a flow
    starts at the host with the flow's sender. -/
theorem tcp_timeouts {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity) (tokens : Tokens image net)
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
  refine ⟨Queues.protocol ids oracle, HandlesFrom.everywhere (timer_moves (scope := fun _ => True) (moves := fun k st b plan req => timeouts k st b plan ∧ req = none) (note := fun _ _ _ => True)
    owned ids oracle distinct listed tokens nodes
    ⟨fun M => TcpTimeout.Timeouts.due_now M.1, fun M => TcpTimeout.Timeouts.names M.1, fun M a1 a2 a3 a4 a5 => ⟨TcpTimeout.Timeouts.seen M.1 a1 a2 a3 a4 a5, M.2⟩⟩
    (fun {x y s n a old out} _ there live role _ real ran => ?_)
    (fun {x y s n a old out seq rows req r} _ _ _ _ _ call => ?_) sprayer tabled one small filled starts sized run buf held rest')⟩
  · have kindA : a.kind = .RetransmissionTimeout := by
      have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
    obtain ⟨blank, empty, ran⟩ := tcp there live kindA real ran
    refine ⟨(Prod.mk.inj role).1.symm, .inl kindA, blank, empty, fun E => ?_⟩
    obtain ⟨h2, ps, plan, M⟩ := TcpTimeout.moved (sentBits := sentBits) E.whole E.table E.store E.host E.owner E.ready E.counted E.boards E.sorted E.older ran
    exact ⟨h2, ps, plan, none, { M with does := ⟨M.does, rfl⟩ }, trivial⟩
  · obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain rfl := call.does.2
    have eq := call.result
    subst eq
    exact ⟨p, q, busy, marks, _, _, plan, { call with does := call.does.1 }⟩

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
abbrev Timeout (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content) : Body (family (Role Kept)) :=
  Split (fun _ a _ => PairTimed image loaded a) (Alarms image (Renews (tokenFlow image) anyQp)) (Queues image timeouts)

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
      Ticks image a → ∃ u e, fix.loaded a.payload.val = some u ∧ packets x a.payload.val = some e ∧ e.descriptor = u.2 ∧
        (Token HPCC u.2.kind ∨ u.2.kind = .TcpPacingTimer))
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
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout (Timeout image fix.loaded) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Timeout image fix.loaded) fix.marks .HostRetransmissionTimeout := by
  refine Arm.split (on := fun _ _ a => PairTimed image fix.loaded a) (fun _ _ _ _ => .rfl) ?_ ?_
  · refine queue_pair_timeouts owned ids oracle distinct validTokens (fun {x _ _ _ _ _ _} there live due real _ ran => ?_) listed spares
      (run.only fun _ _ on call => .inl ⟨on, call⟩) (buf.only _) held rest'
    obtain ⟨on, ran⟩ := Driver.only_ran ran
    obtain ⟨blank, empty, ran⟩ := routes ran
    obtain ⟨u, e, loaded, stored, eq, token⟩ := tokens there live.1 due on.1
    have token : Token HPCC e.descriptor.kind := eq ▸ token.resolve_right fun is => on.2 ⟨on.1, u, loaded, is⟩
    obtain ⟨z, same, ran⟩ := dispatched real stored token (run.still there).plain (fun hpcc => (run.still there).flag.trans (apart hpcc)) ran
    exact ⟨blank, z, empty, ⟨e, stored, by rcases token with kind | ⟨_, kind⟩ <;> simp [kind, kindOf, Deferred]⟩, same, ran⟩
  · refine tcp_timeouts owned ids oracle distinct listed validTokens nodes (fun {x _ _ _ a _ _} there live due real ran => ?_) sprayer tabled one small filled
      starts sized (run.only fun _ _ off call => .inr ⟨off, call⟩) (buf.only _) held rest'
    obtain ⟨off, ran⟩ := Driver.only_ran ran
    obtain ⟨blank, empty, ran⟩ := routes ran
    refine ⟨blank, empty, dispatched_tcp real (HPCC := HPCC) (fun e stored token => off ?_) ran⟩
    have ticks : Ticks image a := ?_
    · obtain ⟨u, e', loaded, stored', eq, _⟩ := tokens there live.1 due ticks
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      refine ⟨ticks, fun ⟨_, u', loaded', is⟩ => ?_⟩
      obtain rfl := Option.some.inj (loaded.symm.trans loaded')
      rw [← eq] at is
      rcases token with kind | ⟨_, kind⟩ <;> cases is.symm.trans kind
    unfold Ticks
    rw [listed.packet (run.known there _ _ (identity_whole stored (by rcases token with kind | ⟨_, kind⟩ <;> simp [kind, kindOf])))]
    rcases token with kind | ⟨_, kind⟩ <;> simp [factsOf, kind, kindOf]

/-- What the scheduling results need of a host timeout. -/
theorem host_timeouts_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {loaded : Nat → Option Content} (machine : MachineState (family (Role Kept))) : Lawful image choice (Timeout image loaded) :=
  (timeouts_lawful machine).split (tcp_timeouts_lawful machine)

end DispatchProof.HostArm
