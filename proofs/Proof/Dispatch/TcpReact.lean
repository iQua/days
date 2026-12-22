import Proof.Dispatch.ArrivalArm
import Proof.Dispatch.HostCase
import Proof.Dispatch.TcpTimeoutArm

/-! # An arrival at a TCP sender that sends segments, from the shipped state to the run

`reacting` is the run-level half of an acknowledgment. The packet ends, several segments join
the queue, the ledger of one flow changes, a timer may be released, and a timer may start.
`answering` (`HostCase.lean`) is the same for arrivals that queue at most one answer and keep
the ledger. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpTimeout (sends)
open TcpSend (Enter)

variable {sentBits : SentBits}

/-- **What a call did that took a packet and queued the segments `ps` of `flow`.** `s` becomes
    `s'` at one host. The packet in service stays. `mark` is the new stage index of the host,
    if the call changed it. -/
structure Advanced (x y : Rust) (slot : Nat) (a : Raw) (flow : event.FlowId) (s s' : image.HostState)
    (ps : List image.PacketDescriptor) (ops : List scalar.ChildEmission)
    (mark : Option stage_index.HostStageSlot := none) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : layout y.hosts = relaid x.hosts slot mark
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = none
  net : y.image = x.image
  aside : TcpLedger.Aside flow x.tcp_sent_segments.entries y.tcp_sent_segments.entries
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  /-- The packet ended in `m`, and then the segments entered and joined the queue. -/
  stock : ∃ m, StoreSpec.drop (packets x) a.payload.val false = .ok m ∧ (∀ p ∈ ps, m p.id.val = none) ∧
    packets y = Enter a.key.time_ns m ps ∧
    ((∀ o ∈ s.queue.contents, ∀ p ∈ ps, o.val ≠ p.id.val) →
      (s'.queue.contents.map (·.val), (s'.queue.contents.map (·.val)).map (seesIn (packets y))) =
        line a.key.time_ns (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn m)) ps)
  distinct : (ps.map (·.id.val)).Nodup
  data : ∀ p ∈ ps, p.ecn_marked = false ∧ kindOf p.kind = .data ∧ sends s p.flow = true
  paths : KeepsPaths x y
  grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val
  busy : s'.in_service = s.in_service
  departed : s'.departed_packets = s.departed_packets
  records : s'.pfc = s.pfc
  cursor : s'.next_origin_seq.val = s.next_origin_seq.val + ops.length

/-- The queue of the host and what its packets show, after the segments joined. -/
def queueWith {sentBits : SentBits} (x : Rust) (slot : Nat) (a : Raw) (s : image.HostState)
    (ps : List image.PacketDescriptor) : List Nat × List Seen :=
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s
  line a.key.time_ns (R.queue, R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen) ps

/-- **The run-level half of an arrival that sends segments.** `does` is the protocol, on the
    host's row before the call. `lone` says that no other host sends the flow, and `starts` that
    the data of a flow starts at the host with its sender. -/
theorem reacting {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler}
    {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads (H := Kept) false net fits payloads).timers x y s n arm a old out →
      ∀ p t, (reads (H := Kept) false net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) false net fits payloads).counter s p → fits t)
    (run : InRun d image (reads false net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s' : RustTime.image.HostState} {ops : List scalar.ChildEmission} {flow : event.FlowId}
    {ps : List RustTime.image.PacketDescriptor} {mark : Option stage_index.HostStageSlot}
    {rows : List Recorded} {cursor : U64} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Advanced x shown n.state_slot.val a flow s s' ps ops mark) (empty : blank.val = [])
    (batch : Batch a s.next_origin_seq blank rows cursor children)
    (wires : rows.map Recorded.wire = emits a s.next_origin_seq.val ops)
    (rings : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .TxReady ∨ row.event.kind = .RetransmissionTimeout))
    (lone : ∀ j h, j ≠ n.state_slot.val → (states x.hosts)[j]? = some h → ∀ g ∈ h.generators.val, g.flow ≠ flow)
    (renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) shown.tcp_sent_segments x.image n.state_slot.val s').rest)
    (segments : Segments net shown.tcp_sent_segments)
    (request : Request req (wire a (fix.marks a)) timer)
    (released : shown.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (releases : ∀ {seq rows req r}, r.supersededTimer = timer →
      Replied image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (minted : ∀ p ∈ ps, p.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧
      p.id.val / image.nodes.length < s'.next_payload_seq.val)
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      let N := row sentBits (reindexed x.hosts n.state_slot.val mark) shown.tcp_sent_segments x.image n.state_slot.val s'
      let l := queueWith (sentBits := sentBits) x n.state_slot.val a s ps
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        { rest := N.rest, wake := N.wake, waiting := l.2
          join := ⟨false, ps.map (·.id.val), [], [], l.1⟩, ops := ops } timer) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  obtain ⟨_, range, real, fine, sound', on, ticking, issued, lining, there⟩ := sync.valid
  have called : Call d image fix.marks (reads (H := Kept) false net fits payloads).timers x shown before n
      arm a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have pending := fun {r : TransitionResult (family (Role Kept)) (descriptor n).kind}
      (same : r.supersededTimer = timer) => run.released (r := r) there called
    (req := req) (by change shown.superseded_timers.val = _; rw [released, show x.superseded_timers.val = [] from sync.valid.1]; rfl)
    (same ▸ request)
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RemoteArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
  let N := row sentBits (reindexed x.hosts n.state_slot.val mark) shown.tcp_sent_segments x.image n.state_slot.val s'
  have old : (hosts sentBits x)[n.state_slot.val]? = some R := by
    rw [hosts, List.getElem?_mapIdx, F.host]; rfl
  have state : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := state mid mem
    change (hosts sentBits x)[n.state_slot.val]?.map _ = _ at this
    rw [old] at this
    exact (Option.some.inj this).symm
  obtain ⟨m, drops, absent, enters, lined⟩ := F.stock
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [kindA]; rfl)
  have gone := PacketEnd.ended (e := project fix.marks a) real state on live.1 came drops
  let new := ps.map (·.id.val)
  -- A segment has a new id. So it was not stored, and it is not the packet that ends.
  have unissued : ∀ p ∈ ps, ¬Below image (counters payloads) before p.id.val := by
    intro p inside below
    obtain ⟨home, low, _⟩ := minted p inside
    have := below mid mem (show mid.id = _ from owner.trans home.symm)
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr low)
  have fresh : ∀ p ∈ ps, packets x p.id.val = none := by
    intro p inside
    refine (drop_other drops fun eq => ?_).symm.trans (absent p inside)
    exact unissued p inside (eq ▸ issued.flying _ live.1 came)
  -- An older packet has the entry that the end of the arriving packet left.
  have stay : ∀ p, p ∉ new → packets shown p = m p := fun p other => by rw [enters]; exact Enter.other other
  have entry : ∀ p ∈ ps, packets shown p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩ :=
    fun p inside => by rw [enters]; exact Enter.here inside F.distinct
  have mine : ∀ {p}, p ∈ new ↔ ∃ q ∈ ps, q.id.val = p := List.mem_map
  have waits : ∀ p ∈ R.queue, p ∉ new ∧ (packets shown p).map resident = (packets x p).map resident := by
    intro p inside
    have wired : p ∈ (before.localState mid).wireCopies := by rw [here]; exact List.mem_append_left _ inside
    have older : p ∉ new := fun isNew => by
      obtain ⟨q, is, rfl⟩ := mine.mp isNew
      exact unissued q is (issued.held mid mem _ wired)
    refine ⟨older, ?_⟩
    rw [stay p older]
    exact (gone.moved p).resolve_right fun away => away mid mem wired
  let l := queueWith (sentBits := sentBits) x n.state_slot.val a s ps
  have queue : N.queue = l.1 ∧ N.queue.map (fun p => ((hostStorage sentBits).table shown p).map Resident.seen) = l.2 := by
    have was : (s.queue.contents.map (·.val)).map (seesIn m) =
        (s.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen := by
      refine List.map_congr_left fun p inside => ?_
      rw [seesIn_table]
      have := (waits p inside).2
      rw [stay p (waits p inside).1] at this
      have := congrArg (Option.map Resident.seen) this
      simp only [Option.map_map] at this
      exact this
    have both := lined fun o waiting p inside eq =>
      (waits o.val (List.mem_map_of_mem waiting)).1 (mine.mpr ⟨p, inside, eq.symm⟩)
    rw [was] at both
    refine ⟨congrArg Prod.fst both, Eq.trans ?_ (congrArg Prod.snd both)⟩
    exact List.map_congr_left fun p _ => seesIn_table sentBits shown p
  let plan : Plan Kept :=
    { rest := N.rest, wake := N.wake, waiting := l.2, join := ⟨false, new, [], [], l.1⟩, ops := ops }
  have onlyFresh : ∀ p, p ∈ plan.join.fresh ++ plan.join.later ↔ p ∈ new := by simp [plan]
  have E : Seats sentBits x shown n.state_slot.val R N plan.join (fix.marks a) s.next_origin_seq plan.ops.length :=
    { old := old
      own := hosts_ledger F.hosts F.slots F.net F.aside lone
      switches := by
        change shown.switch_states.val.mapIdx (SwitchArm.row sentBits shown.switch_queue_bytes shown.switch_pfc_orders
          shown.image) = x.switch_states.val.mapIdx (SwitchArm.row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)
        rw [F.switches.1, F.switches.2.1, F.switches.2.2, F.net]
      same := by
        have busy : N.busy = R.busy := by simp only [N, R, row, F.busy]
        have sent : N.sent = R.sent := by simp only [N, R, row, F.busy]
        have departed : N.departed = R.departed := by simp only [N, R, row, F.departed]
        have cursor : N.cursor = s.next_origin_seq.val + ops.length := F.cursor
        change N = { R with queue := l.1, wake := N.wake, cursor := s.next_origin_seq.val + ops.length, rest := N.rest }
        rw [← queue.1, ← cursor, ← busy, ← sent, ← departed]
      start := rfl
      whole := F.whole.trans real.whole.symm
      single := F.switches.1 ▸ real.single
      store := F.store
      net := F.net
      absent := fun p inside => by
        obtain ⟨q, is, rfl⟩ := mine.mp ((onlyFresh p).mp inside)
        exact fresh q is
      enter := fun p inside => by
        obtain ⟨q, is, rfl⟩ := mine.mp ((onlyFresh p).mp inside)
        exact ⟨_, entry q is, (F.data q is).1.trans (by simp [plan]), rfl⟩
      kept := fun p other e' now => by
        rw [stay p fun inside => other ((onlyFresh p).mpr inside)] at now
        obtain ⟨e, was, same', _, transmitters, _⟩ := gone.kept p e' now
        exact ⟨e, was, same' ▸ .refl _, by rw [same'], transmitters⟩ }
  have even : R.queue.length = (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen).length := by simp
  have order : l.1.Perm (R.queue ++ new) := line_perm (ps := ps) even
  have apart : Apart sentBits image x shown before plan.join :=
    { moved := fun p other => by
        change (packets shown p).map resident = _ ∨ _
        rw [stay p fun inside => other ((onlyFresh p).mpr inside)]
        exact gone.moved p
      ended := fun p e' other now done => by
        have older : p ∉ new := fun inside => other ((onlyFresh p).mpr inside)
        rw [stay p older] at now
        obtain ⟨e, was, _, _, _, final⟩ := gone.kept p e' now
        rcases final done with before' | rfl
        · exact .inl ⟨e, was, before'⟩
        · refine .inr ⟨fun waits => ?_, gone.away⟩
          rcases List.mem_append.mp (order.mem_iff.mp waits) with waited | isNew
          · exact gone.away mid mem (by rw [here]; exact waited)
          · exact older isNew }
  have waiting : plan.waiting = plan.join.queue.map fun p => ((hostStorage sentBits).table shown p).map Resident.seen := by
    change l.2 = l.1.map _
    rw [← queue.1]; exact queue.2.symm
  have does : replies .host (before.localState mid) a plan timer := by rw [here]; exact does
  have stored : ∀ q ∈ ps, (reads (H := Kept) false net fits payloads).identity shown q.id.val = some (factsOf q) :=
    fun q inside => by
      change (packets shown q.id.val).map _ = _
      rw [entry q inside]; rfl
  refine E.answers (SPRAY := false) (net := net) (fits := fits) (rows := rows) (blank := blank) (req := req)
    apart (given.filled (run.still there)) owned ids distinct run.quiet buf held rest' sync wf live mem owner
    (by rw [shape, kindA]; rfl) (run.valid there _ live.1) kindA rfl ?soon ?order F.grows
    (by simpa [plan] using F.distinct) ?counted (by simp [plan]) ?brought ?own ?again ?starts (run.booked there) (run.carried there) empty batch
    wires does request (fun same call => pending same (releases same call)) rfl rfl waiting released (run.still there)
    F.paths renewed F.flag (congrArg Prod.snd F.slots) segments ?shows ?fit ?queued ?records next
  case soon =>
    intro row inside is
    rcases (rings row inside).2.2 with k | k <;> rw [k] at is <;> cases is
  case order => simpa [plan, Join.own] using order
  case counted =>
    intro p inside
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyFresh p).mp inside)
    exact ⟨(minted q is).1.trans owner.symm, (minted q is).2⟩
  case brought =>
    change rows.filterMap plan.join.brings = []
    refine List.filterMap_eq_nil_iff.mpr fun row inside => ?_
    rcases (rings row inside).2.2 with wake | timer
    · simp [Join.brings, wake]
    · simp [Join.brings, timer]
  case own =>
    intro row inside
    obtain ⟨target, plain, wake | timer⟩ := rings row inside
    · exact ⟨target, plain, .inl wake⟩
    · exact ⟨target, plain, .inr (.inr (.inl timer))⟩
  case again =>
    intro row inside _ _ booked
    have := booked.1
    rcases (rings row inside).2.2 with k | k <;> simp [Recorded.wire, EventProof.wire, k, kind] at this
  case starts =>
    intro p inside
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyFresh p).mp inside)
    obtain ⟨_, data, sender⟩ := F.data q is
    exact starts there mem rfl F.host (run.made there called _ _ (stored q is) (unissued q is)
      (sized there called _ _ (stored q is) (unissued q is))) data sender
  case fit =>
    intro p inside e at'
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyFresh p).mp inside)
    exact sized there called _ _ (by simp [reads, at']) (unissued q is)
  case shows =>
    intro p old
    by_cases eq : p = a.payload.val
    · exact .inr (.inr (.inl ⟨came, eq.symm⟩))
    · refine .inl ?_
      unfold content
      rw [stay p fun inside => old ((onlyFresh p).mpr inside), drop_other drops eq]
  case queued =>
    intro p inside
    have inside : p ∈ new := by simpa [plan, Join.own] using inside
    obtain ⟨q, is, rfl⟩ := mine.mp inside
    refine ⟨⟨_, entry q is, by simp [Facts.travels, factsOf, (F.data q is).2.1, PacketKind.deliveryLane]⟩, ?_⟩
    unfold chosenPath decodes
    rw [entry q is]
    simp [Result.match.ok]
  case records =>
    intro m _ p
    exact .inl (held_host F.host F.hosts F.switches.1 fun _ _ => by rw [F.records])

end DispatchProof.HostArm
