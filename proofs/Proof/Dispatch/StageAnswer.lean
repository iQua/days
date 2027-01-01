import Proof.Dispatch.StageTimers
import Proof.Dispatch.TimerOwners
import Proof.Dispatch.StageArrival
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.TcpPlan

/-! # An arrival that starts stages

The last acknowledged byte of a stage, and the bytes that a stage waits for, can make other
stages of the host ready. They start in the same call. `EndStarts` is this last part of the call.
`staging` is the run-level half of the whole call: the part before it (`Answering`), then the
starts. A stage may be that of a TCP sender, whose first window then joins the queue. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-- **The last part of a call: the starts `ms`**, from `x`, where the host is `s` with the index
    `i`, to `y`, where it has the tables `c`. `q` is the new queue. -/
structure EndStarts (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (s : image.HostState) (i : stage_index.HostStageSlot)
    (c : Board) (ms : List Begun) (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) (last : U64)
    (mid out : Children) : Prop where
  keeps : Keeps' s.roce_selective (boardOf x s i noCauses) c
  recovery : SameRecovery s.roce_selective c.pairs
  begins : AllBegin (tickersOf (scores s.tcp_receivers)) x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next
  begets : ∀ p ∈ ms.filterMap Begun.packet, Begets s.generators.val s.stages.val p.kind p.flow
  timers : (armedIn s.roce_selective c.senders.val).Perm (armedIn s.roce_selective s.generators.val ++ ms.flatMap Begun.armed)
  stays : ∀ {p : Nat} {g : image.FlowGeneratorState} {t}, s.generators.val[p]? = some g → g.kind = .Tcp t →
    t.next_sequence.val ≠ 0 → ¬ WithBbr (scores s.tcp_receivers) g.flow → c.senders.val[p]? = some g
  /-- With spraying each segment gets its path. -/
  row : Rewritten x y node.state_slot.val (c.host s q last) { i with index := c.index } (drawing SPRAY (ms.flatMap Begun.burst))
    (ms.flatMap Begun.burst)
  queue : c.port.queue = line a.key.time_ns (TcpBurst.portOf (sends s) x s).queue (ms.flatMap Begun.burst)
  port : c.port = TcpBurst.portOf (sends s) y (c.host s q last)
  holds : Holds' x y a (ms.flatMap Begun.made)
  writes : Writes a s.next_origin_seq last mid out (ms.flatMap Begun.ops)
  notes : TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments (ms.flatMap Begun.burst)
  /-- Each wake is for a packet of the queue. -/
  woken : ∀ o ∈ ms.flatMap Begun.ops, o.kind = .TxReady → o.payload.val ∈ c.port.queue.1
  issued : (boardOf x s i noCauses).Ids x.image.nodes.val.length → c.Ids x.image.nodes.val.length
  /-- The senders still agree with their scoreboards. -/
  agreed : Boarded c.senders.val (scores (c.host s q last).tcp_receivers)

/-- **The starts after the counters.** From `x` to `x1` the host counted for its stages. -/
theorem StageStarts.after {SPRAY : Bool} {x x1 y : Rust} {node : image.NodeDescriptor} {a : Raw} {s s1 : image.HostState} {i i1 : stage_index.HostStageSlot}
    {causes : scalar.PendingCauses} {c : Board} {ms : List Begun}
    {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64} {before out : Children}
    (S : StageStarts SPRAY x1 y node a s1 i1 causes c ms q last before out)
    (counts : s1 = { s with stages := s1.stages }) (index : i1 = { i with index := i1.index })
    (R : Rewritten x x1 node.state_slot.val s1 i1) (same' : ∃ hs, x1 = { x with hosts := hs })
    (K : Keeps' s.roce_selective (boardOf x s i noCauses) (boardOf x1 s1 i1 causes)) :
    EndStarts SPRAY x y node a s i c ms q last before out := by
  obtain ⟨hs, eq⟩ := same'
  have stored : packets x1 = packets x := by rw [eq]
  have ledger : x1.tcp_sent_segments = x.tcp_sent_segments := by rw [eq]
  generalize s1.stages = stages at counts
  generalize i1.index = index' at index
  subst counts index
  have port : TcpBurst.portOf (sends s) x1 { s with stages := stages } = TcpBurst.portOf (sends s) x s := by
    unfold TcpBurst.portOf; rw [stored, ledger]
  exact
    { keeps := K.trans S.keeps
      recovery := S.follows.recovery
      begins := R.others.2.1 ▸ S.begins
      begets := fun p inside => (S.begets p inside).earlier (fun _ g at' idle => ⟨g, at', rfl, idle⟩) rfl K.planned
      timers := S.timers, stays := S.stays, row := R.trans S.row
      queue := by rw [S.follows.queued.1, ← port]; rfl
      port := S.port
      holds := ⟨S.holds.store, fun p mem => by rw [← stored]; exact S.holds.fresh p mem,
        fun id other => by rw [← stored]; exact S.holds.kept id other, S.holds.distinct, by rw [S.holds.lengths, eq]⟩
      writes := S.writes
      notes := by rw [← ledger]; exact S.notes
      woken := S.follows.woken (by simp [boardOf, TcpBurst.portOf]) S.begins
      issued := by have := S.issued; rw [R.others.2.1] at this; exact this
      agreed := S.agreed }

/-- The starts of a call that counted before. -/
theorem StageStarts.ends {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {s : image.HostState} {i : stage_index.HostStageSlot}
    {causes : scalar.PendingCauses} {c : Board} {ms : List Begun}
    {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64} {before out : Children}
    (S : StageStarts SPRAY x y node a s i causes c ms q last before out) (host : (states x.hosts)[node.state_slot.val]? = some s)
    (index : (indices x.hosts)[node.state_slot.val]? = some i) : EndStarts SPRAY x y node a s i c ms q last before out :=
  S.after rfl rfl (.refl host index) ⟨_, rfl⟩ ((Keeps'.refl (boardOf x s i noCauses)).alike ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)

/-- What the run knows of the host before the starts, it knows after them. -/
theorem Renewed.starts {before : Kept} {is is' : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : image.SimulationImage} {slot : Nat} {s : image.HostState} {i : stage_index.HostStageSlot} {x : Rust} {c : Board}
    {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    (R : Renewed before (row sentBits is ledger net slot s).rest) (K : Keeps' s.roce_selective (boardOf x s i noCauses) c)
    (recovery : SameRecovery s.roce_selective c.pairs)
    (old : is[slot]? = some i) (new : is'[slot]? = some { i with index := c.index }) (grows : before.payloads ≤ s.next_payload_seq.val)
    (ids : (boardOf x s i noCauses).Ids before.net.nodes.val.length → c.Ids before.net.nodes.val.length)
    (agreed : Boarded c.senders.val (scores (c.host s q last).tcp_receivers))
    (port : c.port.boards = scores (c.host s q last).tcp_receivers) :
    Renewed before (row sentBits is' ledger' net' slot (c.host s q last)).rest where
  rests j g at' idle := by
    obtain ⟨g1, at1, flow1, idle1⟩ := R.rests j g at' idle
    obtain ⟨g2, at2, flow2, idle2⟩ := K.rests j g1 at1 idle1
    exact ⟨g2, at2, flow2.trans flow1, idle2⟩
  counted all g mem := (K.counted (R.counted all) g mem).of_record (recovery.record _)
  fixed := K.fixed.trans R.fixed
  records := recovery.records.trans R.records
  planned := K.planned.trans R.planned
  sacks := by
    refine Eq.trans ?_ R.sacks
    simp only [row, erase, scores_withoutOptions, Board.host, scores_rescored_isSome]
  tickers := by
    refine Eq.trans ?_ R.tickers
    simp only [row, erase, scores_withoutOptions]
    exact (congrArg tickersOf port.symm).trans K.tickers
  unreleased old := by
    have := R.unreleased old
    simp only [row, erase, scores_withoutOptions] at this ⊢
    rw [← port]; exact K.unreleased this
  table := by
    refine Eq.trans ?_ R.table
    simp only [othersOf, row, old, new, Option.map_some]
    exact congrArg some K.table
  indexed := by
    refine ⟨fun count joins viewed v is => ?_, Eq.trans ?_ R.indexed.2⟩
    case refine_2 =>
      simp only [othersOf, row, old, new, Option.map_some]
      exact congrArg some K.heard
    have now : some c.index.stage_views = some v := by
      rw [← is]; simp only [othersOf, row, new, Option.map_some]
    obtain rfl := Option.some.inj now
    refine K.indexed joins (R.indexed.1 (by simpa using congrArg List.length R.fixed) joins viewed i.index.stage_views ?_)
    simp only [othersOf, row, old, Option.map_some]
  received := R.received
  replies := by
    change (receiversOf (erase (c.host s q last))).fixed = _
    rw [receivers_erased, show receiversOf (c.host s q last) = receiversOf s by simp only [receiversOf, Board.host, tcpRows_rescored],
      ← receivers_erased s]
    exact R.replies
  issued _ all := ids (R.issued grows all)
  boarded _ := by
    simp only [row, erase, scores_withoutOptions]
    exact agreed
  attended old round := by
    obtain ⟨there, turns⟩ := R.attended old round
    refine ⟨there.same K.stands, ?_⟩
    have many : c.senders.val.length = s.generators.val.length := by simpa [boardOf] using congrArg List.length K.fixed
    change turnsOf c.senders.val.length _ = true
    rw [many]; exact turns

/-- **What the start of a stage needs of the run.** All but `starts` and `opening` are facts about the image. -/
structure Starting (SPRAY : Bool) (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) (course : Course)
    (identity : Nat → Option SwitchArm.Facts) (reached : Reached Kept) : Prop where
  nodes : net.nodes.val.length = image.nodes.length
  small : ∀ m ∈ image.nodes, m.id < image.nodes.length
  tokens : Tokens image net
  ordinary : TimerOwners image net
  lone : OneSender net
  /-- With spraying, the image has a sprayer. -/
  sprayer : Sprayer SPRAY net
  /-- The sender of a compute stage has packets of 0 bytes. -/
  timers : EmptyTimers net
  /-- The data and the messages of a flow start at the host with its sender. -/
  starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
    (states x.hosts)[m.stateSlot]? = some h → identity p = some f → Deferred f.kind →
    TcpTimeout.sends h f.flow = true → m.id ∈ course p
  pinned : Pinned image net
  /-- The LPs issued the ids that the image names. -/
  opening : ∀ {x s}, reached x s → ∀ p ∈ initialPayloadIds image, Below image (counters payloads) s p

/-- The state before the starts is the one before the call, with one host changed. -/
theorem Answering.moved {x x1 : Rust} {slot : Nat} {a : Raw} {s s1 : image.HostState} {reply : Option image.PacketDescriptor}
    {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot} {i : stage_index.HostStageSlot}
    (F : Answering x x1 slot a s s1 reply ops mark) (whole : x.local_node = none) (index : (indices x1.hosts)[slot]? = some i) :
    HostMoved x x1 slot s1 i where
  hosts := F.hosts
  slots := by
    have eq : indices x1.hosts = reindexed x.hosts slot mark := congrArg Prod.fst F.slots
    rw [eq] at index ⊢
    cases mark with
    | none =>
      obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp index
      exact (here ▸ (List.set_getElem_self inside).symm :)
    | some j =>
      have inside := (List.getElem?_eq_some_iff.mp index).1
      simp only [reindexed, List.length_set] at inside
      simp only [reindexed, List.getElem?_set_self inside, Option.some.injEq] at index
      rw [← index]
  form := congrArg Prod.snd F.slots
  others := ⟨F.whole.trans whole.symm, F.net, F.switches.1, F.switches.2.1, F.switches.2.2, F.flag⟩

/-- **What the starts need after the first part of a call**: the senders keep their flows and their counters, and
    the packet that joined the queue is new. -/
theorem Answering.supplied {x x1 : Rust} {node : event.NodeId} {slot : Nat} {a : Raw} {s s1 : image.HostState} {reply : Option image.PacketDescriptor}
    {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot} {i i1 : stage_index.HostStageSlot} {causes : scalar.PendingCauses}
    (F : Answering x x1 slot a s s1 reply ops mark) (old : Supplied x node s i noCauses) (index : (indices x1.hosts)[slot]? = some i1)
    (fixed : s1.generators.val.map fixedOf = s.generators.val.map fixedOf) (table : i1.index.generators_by_flow = i.index.generators_by_flow)
    (counted : ∀ g ∈ s1.generators.val, Counted s1.roce_selective g) (unreleased : Unreleased (scores s1.tcp_receivers) s1.generators.val s1.stages.val)
    (agrees : Boarded s1.generators.val (scores s1.tcp_receivers)) (keyed : Keyed causes)
    (minted : ∀ r ∈ reply, r.id.val % x.image.nodes.val.length = node.val → r.id.val / x.image.nodes.val.length < s1.next_payload_seq.val) :
    Supplied x1 node s1 i1 causes where
  whole := F.whole
  store := F.store
  low := by rw [F.net]; exact old.low
  sorted := by rw [F.ledger]; exact old.sorted
  older := fun o waits home => by
    rw [F.net] at home ⊢
    have older := fun waits : o ∈ s.queue.contents => (old.older o waits home).trans_le F.grows
    have lined := F.queue
    cases reply with
    | none => exact older (by rw [← show s1.queue.contents = s.queue.contents from lined]; exact waits)
    | some r =>
      have lined : s1.queue.contents = SourceTick.placed _ r a.key.time_ns s.queue.contents := lined
      rw [lined] at waits
      unfold SourceTick.placed at waits
      rcases List.eq_or_mem_of_mem_insertIdx waits with rfl | waits
      · exact minted r rfl home
      · exact older waits
  counted := counted
  unreleased := unreleased
  agrees := agrees
  sound :=
    { keyed
      finds := by
        intro t flow position g is first at'
        obtain ⟨g', there, same'⟩ := same_at fixed at'
        exact (congrArg Prod.fst same').trans (old.sound.finds ((congrArg some table).symm.trans is) first there)
      sole := by
        intro p q g g' one two flow
        obtain ⟨h, there, same1⟩ := same_at fixed one
        obtain ⟨h', there', same2⟩ := same_at fixed two
        exact old.sound.sole there there' (((congrArg Prod.fst same1).symm.trans flow).trans (congrArg Prod.fst same2)) }

/-- The rows of a call fix its events. -/
theorem wires_proposed {a : Raw} {seq : Nat} {rows : List Recorded} {ops : List scalar.ChildEmission}
    (wires : rows.map Recorded.wire = emits a seq ops) (plain : ∀ row ∈ rows, row.marked = false) :
    rows.map proposed = ops.map fun o => (o.target, o.kind, o.payload, o.time_ns, false) := by
  refine List.ext_getElem? fun j => ?_
  have here := congrArg (·[j]?) wires
  unfold emits at here
  simp only [List.getElem?_map, List.getElem?_mapIdx] at here ⊢
  cases at' : rows[j]? with
  | none => cases at2 : ops[j]? with
    | none => rfl
    | some o => rw [at', at2] at here; cases here
  | some row => cases at2 : ops[j]? with
    | none => rw [at', at2] at here; cases here
    | some o =>
      rw [at', at2] at here
      simp only [Option.map_some, Option.some.injEq, Recorded.wire, EventProof.wire, Event.mk.injEq] at here
      obtain ⟨key, target, kind', payload, _⟩ := here
      have time := congrArg EventKey.timeNs key
      simp only [Option.map_some, proposed, Option.some.injEq, Prod.mk.injEq]
      refine ⟨UScalar.eq_of_val_eq target, ?_, UScalar.eq_of_val_eq payload, UScalar.eq_of_val_eq time, plain row (List.mem_of_getElem? at')⟩
      cases one : row.event.kind <;> cases two : o.kind <;> rw [one, two] at kind' <;> first | rfl | cases kind'

/-- What an arrival with at most one answer does to the store: its packet ends in `m`, and the answer enters. -/
theorem Answering.entered {x x1 : Rust} {slot : Nat} {a : Raw} {s s1 : image.HostState} {reply : Option image.PacketDescriptor}
    {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot} (F : Answering x x1 slot a s s1 reply ops mark) :
    ∃ m, StoreSpec.drop (packets x) a.payload.val false = .ok m ∧ Entered' m (packets x1) a reply.toList := by
  obtain ⟨m, drops, _, enters⟩ := F.stock
  refine ⟨m, drops, ?_⟩
  cases reply with
  | none => rw [show packets x1 = m from enters]; exact .refl _ a
  | some r =>
    obtain ⟨blank', enters⟩ := enters
    have enters : packets x1 = m.put r.id.val ⟨r, some a.key.time_ns.val, ⟨0, false⟩⟩ := enters
    refine ⟨fun p is => ?_, fun id other => ?_, by simp⟩
    · obtain rfl : p = r := by simpa using is
      exact ⟨blank', by rw [enters]; simp [StoreSpec.Map.put]⟩
    · rw [enters]
      simp [StoreSpec.Map.put, Ne.symm (other r (by simp))]

/-- The answer joins the line of the host. -/
theorem Answering.lined {x x1 : Rust} {slot : Nat} {a : Raw} {s s1 : image.HostState} {reply : Option image.PacketDescriptor}
    {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot} (F : Answering x x1 slot a s s1 reply ops mark)
    {m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} (entered : Entered' m (packets x1) a reply.toList)
    (apart : ∀ o ∈ s.queue.contents, ∀ p ∈ reply.toList, o.val ≠ p.id.val) :
    (TcpBurst.portOf (sends s1) x1 s1).queue =
      line a.key.time_ns (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn m)) reply.toList := by
  have same' : ∀ o ∈ s.queue.contents, seesIn (packets x1) o.val = seesIn m o.val := fun o waits => by
    unfold seesIn; rw [entered.kept _ fun p is eq => apart o waits p is eq.symm]
  have queue := F.queue
  cases reply with
  | none =>
    have queue : s1.queue.contents = s.queue.contents := queue
    change (_, _) = (_, _)
    rw [queue]
    refine Prod.ext rfl (List.map_congr_left fun p inside => ?_)
    obtain ⟨o, waits, rfl⟩ := List.mem_map.mp inside
    exact same' o waits
  | some r =>
    exact entered_line (m := m) (m' := packets x1) queue
      (fun p inside => by
        rw [← same' p inside]
        unfold seesIn
        change _ = ((StoreProof.storeView x1.packets p.val).map StoreProof.entryOf).map _
        rw [Option.map_map]; rfl) same' (by unfold seesIn; rw [(entered.fresh r (by simp)).2]; rfl)

/-- **The line of the host after the answer**, from what the model's host shows before the call. -/
theorem answered_line {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course} {reached : Reached Kept}
    {x x1 : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor} {a : Raw} {marks : Mark} {s s1 : RustTime.image.HostState}
    {reply : Option RustTime.image.PacketDescriptor} {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot}
    (F : Answering x x1 m.stateSlot a s s1 reply ops mark) (declared : m ∈ image.nodes) (kindM : m.kind = .host) (owner : m.id = a.target.val)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (pending : project marks a ∈ before.pending) (came : a.kind = .RemoteArrival)
    (minted : ∀ r ∈ reply, r.id.val % image.nodes.length = a.target.val ∧ s.next_payload_seq.val ≤ r.id.val / image.nodes.length) :
    (TcpBurst.portOf (sends s1) x1 s1).queue = queueAfter (sentBits := sentBits) x m.stateSlot a s reply := by
  obtain ⟨m', drops, entered⟩ := F.entered
  have issued := sync.valid.2.2.2.2.2.2.2.1
  have waits := waits_seen declared kindM sync F.host pending came drops
  rw [F.lined entered fun o waiting p is eq => ?_]
  · change _ = HostArm.line _ (_, (s.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen) _
    refine congrArg (fun w => HostArm.line a.key.time_ns (s.queue.contents.map (·.val), w) reply.toList) (List.map_congr_left fun p inside => ?_)
    obtain ⟨o, waiting, rfl⟩ := List.mem_map.mp inside
    rw [waits o waiting, seesIn_table]
  · obtain ⟨home, above⟩ := minted p (by simpa using is)
    exact new_id declared kindM sync F.host (home.trans owner.symm) above (eq ▸ issued.held _ declared _ (held_queue declared kindM sync F.host waiting))

/-- **The board after the plan of an answer** is the one of the host after it. -/
theorem Answering.board {x x1 : Rust} {slot : Nat} {a : Raw} {s s1 : image.HostState}
    {reply : Option image.PacketDescriptor} {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot}
    {marks : List stage_index.HostStageSlot} (F : Answering x x1 slot a s s1 reply ops mark)
    {first : Plan Kept} {i : stage_index.HostStageSlot} {causes : scalar.PendingCauses}
    (line : (TcpBurst.portOf (sends s1) x1 s1).queue = queueAfter (sentBits := sentBits) x slot a s reply)
    (senders : s1.generators.val.map fixedOf = s.generators.val.map fixedOf)
    (queue : (first.join.queue, first.waiting) = queueAfter (sentBits := sentBits) x slot a s reply) (wake : first.wake = s1.tx_ready_pending)
    (state : first.rest.state = erase s1)
    (segments : first.rest.segments = (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s).rest.segments) :
    boardAfter (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) (row sentBits marks x.tcp_sent_segments x.image slot s))
      first i causes = boardOf x1 s1 i causes := by
  unfold boardAfter boardOf portAfter
  rw [state, queue, ← line, wake, segments]
  unfold TcpBurst.portOf
  rw [F.busy, F.ledger, sends_same senders, show scores (erase s1).tcp_receivers = scores s1.tcp_receivers from scores_withoutOptions _]
  rfl

/-- The packet in service at a host is one of its packets in the model. -/
theorem held_busy {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor}
    {s : RustTime.image.HostState} {p : Nat} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) (busy : p ∈ (s.in_service.map (·.val)).toList) :
    p ∈ (before.localState m).wireCopies := by
  have here := host_state declared kindM sync host
  obtain ⟨id, k, slot⟩ := m
  cases kindM
  rw [eq_of_heq here]
  exact List.mem_append_right _ busy

/-- **The segments `ps` that a call puts into the queue of a host**, for the timers of the host. `st` is the state
    of the model before the call. -/
structure NewSegments (image : SimulationImage (family (Role Kept))) (st : RoleState (family (Role Kept)) .host) (queue : List Nat)
    (ps : List RustTime.image.PacketDescriptor) : Prop where
  data : ∀ q ∈ ps, (image.packetIdentity q.id.val).kind = .data ∧ (image.packetIdentity q.id.val).flow = q.flow.val
  new : ∀ q ∈ ps, q.id.val ∉ st.wireCopies ∧ q.id.val ∉ initialPayloadIds image ∧ q.id.val ∉ (armedAt st).map fun entry => entry.2.token.payload
  waits : ∀ q ∈ ps, q.id.val ∈ queue

/-- The timer of a TCP sender has the id of its attempt, and any other timer has the token of its pair. -/
theorem armed_token {sel : Option RustTime.roce_selective.HostSelectiveRoceState} {g : RustTime.image.FlowGeneratorState} {timer : ArmedTimer}
    (armed : armedOf sel g = some timer) :
    (∃ t e, g.kind = .Tcp t ∧ t.active_timer = some e ∧ timer.token.payload = e.attempt.val) ∨
      ∃ token, tokenIn (fixedOf g) = some token ∧ timer.token.payload = token.val := by
  have one {token : event.PayloadId} {d : U64} {on : Bool} (armed : pinned token d on = some timer) : timer.token.payload = token.val := by
    unfold pinned at armed
    split at armed
    · cases armed; rfl
    · cases armed
  unfold armedOf at armed
  cases kind : g.kind <;> simp only [kind, reduceCtorEq] at armed
  case Tcp t =>
    obtain ⟨e, is, rfl⟩ := Option.map_eq_some_iff.mp armed
    exact .inl ⟨t, e, rfl, is, rfl⟩
  case Falcon h =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp armed
    exact .inr ⟨h.pacing_timer_payload, by simp only [fixedOf, kind, tokenIn], rfl⟩
  all_goals exact .inr ⟨_, by simp only [fixedOf, kind, tokenIn], one armed⟩

/-- The id of a new segment is none that the host uses for a timer or holds. -/
theorem new_segments {SPRAY : Bool} {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {course : Course}
    {identity : Nat → Option SwitchArm.Facts} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (begin' : Starting SPRAY image net course identity reached) (listed : Listed image identity) {x : Rust} {before : MachineState (family (Role Kept))}
    {m : NodeDescriptor} {s : RustTime.image.HostState} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (still : Still net x) (host : (states x.hosts)[m.stateSlot]? = some s) {queue : List Nat} {ps : List RustTime.image.PacketDescriptor}
    (segments : ∀ q ∈ ps, kindOf q.kind = .data ∧ identity q.id.val = some (factsOf q))
    (minted : ∀ q ∈ ps, q.id.val % image.nodes.length = m.id ∧ s.next_payload_seq.val ≤ q.id.val / image.nodes.length)
    (waits : ∀ q ∈ ps, q.id.val ∈ queue) :
    NewSegments image (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image m.stateSlot s)) queue ps := by
  have data : ∀ q ∈ ps, (image.packetIdentity q.id.val).kind = .data ∧ (image.packetIdentity q.id.val).flow = q.flow.val := by
    intro q is
    obtain ⟨kind', here⟩ := segments q is
    rw [listed.packet here]; exact ⟨kind', rfl⟩
  refine ⟨data, fun q is => ?_, waits⟩
  obtain ⟨home, above⟩ := minted q is
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have young := new_id declared kindM sync host home above
  refine ⟨fun wired => ?_, fun first => young (begin'.opening there _ first), fun timed => ?_⟩
  · refine young (sync.valid.2.2.2.2.2.2.2.1.held m declared _ ?_)
    have here := host_state declared kindM sync host
    obtain ⟨id, k, slot⟩ := m
    cases kindM
    rw [eq_of_heq here]; exact wired
  · obtain ⟨⟨f, timer⟩, inside, eq⟩ := List.mem_map.mp timed
    rw [armed_row] at inside
    obtain ⟨g, sender, shown⟩ := List.mem_filterMap.mp inside
    obtain ⟨timer', armed, both⟩ := Option.map_eq_some_iff.mp shown
    cases both
    -- The timer of a TCP sender has the id of an attempt, and any other timer has a token of the image.
    have own := List.mem_of_getElem? host
    rcases armed_token armed with ⟨t, e, kind, is, same⟩ | ⟨token, is, same⟩
    · have low := ((at_host still.issued host g sender t kind).2.2 e is).2
      rw [begin'.nodes, ← same, eq] at low
      exact absurd above (Nat.not_le.mpr low)
    · exact young (eq ▸ same ▸ begin'.opening there _ (begin'.pinned.here still own sender is))

/-- **The first part of an arrival**, before any stage starts. The packet ended, and the packets `ps` joined the queue.
    `rs` are those of them that answer the arriving packet. The others are segments. -/
structure FirstPart (SPRAY : Bool) (x x1 : Rust) (slot : Nat) (a : Raw) (s s1 : image.HostState) (i : stage_index.HostStageSlot)
    (ps rs : List image.PacketDescriptor) : Prop where
  host : (states x.hosts)[slot]? = some s
  moved : HostMoved x x1 slot s1 i
  slot : (indices x1.hosts)[slot]? = some i
  calm : s1.in_service = s.in_service ∧ s1.departed_packets = s.departed_packets
  grows : s.next_payload_seq.val ≤ s1.next_payload_seq.val
  /-- The packet ended in `m`, and then `ps` entered. -/
  stock : ∃ m, StoreSpec.drop (packets x) a.payload.val false = .ok m ∧ Entered' m (packets x1) a ps ∧
    ((∀ o ∈ s.queue.contents, ∀ p ∈ ps, o.val ≠ p.id.val) → (TcpBurst.portOf (sends s1) x1 s1).queue =
      line a.key.time_ns (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn m)) ps)
  /-- The first part saves no length. -/
  lengths : ∀ p, packets x1 p ≠ none → saved x1.packets p = saved x.packets p
  answers : ∀ r ∈ rs, r ∈ ps
  own : ∀ p ∈ ps, p ∈ rs ∨ p.ecn_marked = false ∧ sends s p.flow = true ∧ kindOf p.kind = .data
  notes : TcpBurst.Notes s.generators.val x.tcp_sent_segments x1.tcp_sent_segments ps
  /-- With spraying each segment has its path. -/
  paths : DrawnAll SPRAY x x1 ps rs (Echoes x a.payload)

/-- **The line of the host after the first part**, from what the model's host shows before the call. -/
theorem FirstPart.line {SPRAY : Bool} {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course} {reached : Reached Kept}
    {x x1 : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor} {a : Raw} {marks : Mark} {s s1 : RustTime.image.HostState}
    {i : stage_index.HostStageSlot} {ps rs : List RustTime.image.PacketDescriptor}
    (F : FirstPart SPRAY x x1 m.stateSlot a s s1 i ps rs) (declared : m ∈ image.nodes) (kindM : m.kind = .host) (owner : m.id = a.target.val)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (pending : project marks a ∈ before.pending) (came : a.kind = .RemoteArrival)
    (minted : ∀ p ∈ ps, p.id.val % image.nodes.length = a.target.val ∧ s.next_payload_seq.val ≤ p.id.val / image.nodes.length) :
    (TcpBurst.portOf (sends s1) x1 s1).queue = landedLine (sentBits := sentBits) x m.stateSlot a s ps := by
  obtain ⟨m', drops, entered, lined⟩ := F.stock
  have issued := sync.valid.2.2.2.2.2.2.2.1
  have waits := waits_seen declared kindM sync F.host pending came drops
  rw [lined fun o waiting p is eq => ?_]
  · change _ = HostArm.line _ (_, (s.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen) _
    refine congrArg (fun w => HostArm.line a.key.time_ns (s.queue.contents.map (·.val), w) ps) (List.map_congr_left fun p inside => ?_)
    obtain ⟨o, waiting, rfl⟩ := List.mem_map.mp inside
    rw [waits o waiting, seesIn_table]
  · obtain ⟨home, above⟩ := minted p is
    exact new_id declared kindM sync F.host (home.trans owner.symm) above (eq ▸ issued.held _ declared _ (held_queue declared kindM sync F.host waiting))

/-- **The run-level half of an arrival that sends segments and may start stages.** `F` is the call without the
    starts, `T` are the starts, and `does` is the protocol of both. -/
theorem arrival_starts {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x x1 shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children mid blank : Children} {s s1 : RustTime.image.HostState} {ops : List scalar.ChildEmission}
    {ps rs : List RustTime.image.PacketDescriptor} {echoes : Bool}
    {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun}
    {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : FirstPart SPRAY x x1 n.state_slot.val a s s1 i ps rs) (T : EndStarts SPRAY x1 shown n a s1 i c ms q last mid children)
    (senders : s1.generators.val.map fixedOf = s.generators.val.map fixedOf)
    (empty : blank.val = []) (first : Writes a s.next_origin_seq s1.next_origin_seq blank mid ops)
    (kinds : ∀ o ∈ ops, o.target = n.id ∧ (o.kind = .TxReady ∨
      o.kind = .PacingTimer ∧ (image.packetIdentity o.payload.val).kind = .rocePacingTimer ∨ o.kind = .RetransmissionTimeout))
    (renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (indices x1.hosts) x1.tcp_sent_segments x.image n.state_slot.val s1).rest)
    (request : Request req (wire a (fix.marks a)) timer)
    (released : x1.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (releases : NewSegments image (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)) (q.contents.map (·.val)) (ms.flatMap Begun.burst) →
      ∀ {seq rows req r}, r.supersededTimer = timer →
      DispatchProof.Model.Replied image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (minted : ∀ r ∈ ps, r.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
      r.id.val / image.nodes.length < s1.next_payload_seq.val)
    (small : ∀ r ∈ ps, fits (factsOf r)) (sound : ∀ r ∈ rs, r.ecn_marked = (fix.marks a && echoes) ∧ kindOf r.kind = .feedback ∧
      a.target.val ∈ course r.id.val)
    (echo : echoes = true → ∀ r ∈ rs, (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity r.id.val).kind = .feedback ∧
      (image.packetIdentity r.id.val).flow = (image.packetIdentity a.payload.val).flow)
    (records : ∀ m ∈ image.nodes, ∀ p, HostArm.held x1 m p = HostArm.held x m p ∨
      m = descriptor n ∧ (p ∈ s1.queue.contents.map (·.val) ++
        (s.in_service.map (·.val)).toList ∨ Arrives (wire a (fix.marks a)) ∧ a.payload.val = p))
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      let N := row sentBits (indices x1.hosts) x1.tcp_sent_segments x.image n.state_slot.val s1
      let l := landedLine (sentBits := sentBits) x n.state_slot.val a s ps
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        (withStarts { rest := N.rest, wake := N.wake, waiting := l.2
                      join := ⟨false, ps.map (·.id.val), [], if echoes then rs.map (·.id.val) else [], l.1⟩, ops := ops, ends := ends } i c ms) timer)
    (logged : Logged x x1 a ends ps) (now : ∀ o ∈ ops, o.kind = .TxReady → o.time_ns = a.key.time_ns)
    (names : ∀ o ∈ ops, o.kind = .TxReady →
      o.payload.val ∈ s1.queue.contents.map (·.val) ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (silenced : ends = some .Trimmed → echoes = false) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have issued := sync.valid.2.2.2.2.2.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      arm a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have still := run.still there
  have kindN : (descriptor n).kind = .host := by rw [shape] at role; exact (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RemoteArrival := by
    rw [shape] at role
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have low : n.id.val < image.nodes.length := begin'.small _ mem
  have net1 : x1.image = net := F.moved.others.2.1.trans still.image
  have size : x1.image.nodes.val.length = image.nodes.length :=
    (congrArg (fun m : RustTime.image.SimulationImage => m.nodes.val.length) net1).trans begin'.nodes
  have host1 : (states x1.hosts)[n.state_slot.val]? = some s1 := by
    rw [F.moved.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.host).1]
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [kindA]; rfl)
  have rests : ∀ (j : Nat) (g : RustTime.image.FlowGeneratorState), s.generators.val[j]? = some g → Idle g →
      ∃ g' : RustTime.image.FlowGeneratorState, s1.generators.val[j]? = some g' ∧ g'.flow = g.flow ∧ Idle g' := renewed.rests
  -- The new packets of the starts.
  have issue := T.begins.minted
  have windows := T.begins.windows
  have numbered : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet, p.id.val % image.nodes.length = a.target.val ∧
      s1.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧ p.id.val / image.nodes.length < c.next.val := by
    intro p inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨numbered, _⟩ := windows p inside
      rw [size] at numbered
      exact ⟨numbered.1.trans owner, numbered.2⟩
    · obtain ⟨count, number, counts, id, above, below, _⟩ := issue.2 p inside
      rw [made id, nodes_total counts, size, idOf_mod low, idOf_div low]
      exact ⟨owner, above, below⟩
  have unissued : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet, ¬Below image (counters payloads) before p.id.val :=
    fun p inside => new_id mem kindN sync F.host ((numbered p inside).1.trans owner.symm) (F.grows.trans (numbered p inside).2.1)
  have foreign : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet, p.id.val ≠ a.payload.val := fun p inside eq =>
    unissued p inside (eq ▸ issued.flying _ live.1 came)
  have madeIn : ∀ {p}, p ∈ ms.flatMap Begun.made ↔ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet := (made_perm ms).mem_iff
  -- The answer.
  obtain ⟨m, drops, entered, lined⟩ := F.stock
  -- A new packet of the starts was not stored before the call.
  have older : ∀ p, packets shown p ≠ none → packets x p ≠ none → packets x1 p ≠ none := by
    intro p now was
    by_cases inside : ∃ r ∈ ms.flatMap Begun.made, r.id.val = p
    · obtain ⟨r, is, rfl⟩ := inside
      have blank' := (T.holds.fresh r is).1
      refine absurd ?_ was
      refine (drop_other drops (foreign r (madeIn.mp is))).symm.trans ?_
      by_cases answer : ∃ t ∈ ps, t.id.val = r.id.val
      · obtain ⟨t, isT, eq⟩ := answer
        rw [← eq]; exact (entered.fresh t isT).1
      · rw [← entered.kept _ fun t isT eq => answer ⟨t, isT, eq⟩]; exact blank'
    · rw [← T.holds.kept p fun r is eq => inside ⟨r, is, eq⟩]; exact now
  have L := landed (rs := rs) (b := boardOf x1 s1 i noCauses) F.host real.whole F.moved F.calm F.grows
    (sends_same senders) drops entered lined F.lengths F.answers F.own (fun keep off => F.notes.aside keep fun g mem _ _ => off g mem) rfl rfl T.queue
    (F.moved.others.2.1 ▸ T.begins) T.row T.port T.holds T.notes
  -- With spraying each segment of the starts gets its path.
  have drawn : DrawnAll SPRAY x shown (ps ++ ms.flatMap Begun.burst) rs (Echoes x a.payload) :=
    F.paths.more (begin'.sprayer.steers still) F.moved.others.2.1 T.row.injects
      (fun p now was => (stored_at _ p).mpr (older p ((stored_at _ p).mp now) ((stored_at _ p).mp was)))
      (fun d is => run.unnoted there _ (.inl (unissued d (List.mem_append_left _ is)))) (by
        have := L.distinct
        rw [List.map_append, List.nodup_append] at this
        exact this.1)
  obtain ⟨_, _, newer, _⟩ := L.stock
  have fitting : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet, Edges.Fits net (factsOf p) := fun p inside =>
    (List.mem_append.mp inside).elim (T.begins.windows_fit still (OneSender.single begin'.lone) F.host rests senders p) fun inside =>
      start_fits begin'.timers still F.host ((T.begets p inside).earlier renewed.rests renewed.fixed renewed.planned)
  have fit : ∀ p ∈ (ps ++ ms.flatMap Begun.burst) ++ ms.filterMap Begun.packet, fits (factsOf p) := by
    intro p inside
    rw [List.append_assoc] at inside
    rcases List.mem_append.mp inside with inside | inside
    · exact small p inside
    · exact sized _ (fitting p inside)
  have token : ∀ t, TimerToken s1.generators.val (tickersOf (scores s1.tcp_receivers)) t → (image.packetIdentity t.val).kind = .rocePacingTimer := by
    rintro t (is | ⟨flow, is⟩)
    · obtain ⟨g, inside, is⟩ := tokens_fixed senders is
      exact begin'.tokens.here still (List.mem_of_getElem? F.host) inside is
    · have same := renewed.tickers
      simp only [row, erase, scores_withoutOptions] at same
      exact begin'.tokens.departing still (List.mem_of_getElem? F.host) (same ▸ is)
  have timed : ∀ p ∈ ms.filterMap Begun.packet, Deferred (image.packetIdentity p.id.val).kind := fun p inside => by
    have now : (reads (H := Kept) SPRAY net fits payloads).identity shown p.id.val = some (factsOf p) := by
      refine identity_whole (newer p (List.mem_append_right _ inside)).2 fun cut => ?_
      obtain ⟨_, _, _, _, _, _, which, _⟩ := issue.2 p inside
      change kindOf p.kind = _ at cut
      rcases which with k | k <;> rw [k] at cut <;> cases cut
    rw [listed.packet (run.made there called _ _ now (unissued p (List.mem_append_right _ inside)) (fit p (List.mem_append_right _ inside)))]
    obtain ⟨_, _, _, _, _, _, which, _⟩ := issue.2 p inside
    rcases which with k | k <;> simp only [factsOf, k]
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨rung, brought⟩ := starts_ring (image := image) T.begins token timed
  have segments : ∀ p ∈ ms.flatMap Begun.burst, kindOf p.kind = .data ∧ fix.identity p.id.val = some (factsOf p) := fun p inside => by
    have every := List.mem_append_left (ms.filterMap Begun.packet) (List.mem_append_right ps inside)
    have now : (reads (H := Kept) SPRAY net fits payloads).identity shown p.id.val = some (factsOf p) := by
      refine identity_whole (newer p every).2 fun cut => ?_
      obtain ⟨_, _, _, _, _, _, _, _, _, _, data, _⟩ := windows p inside
      change kindOf p.kind = _ at cut
      rw [data] at cut; cases cut
    obtain ⟨_, _, _, _, _, _, _, _, _, _, data, _⟩ := windows p inside
    exact ⟨by rw [data]; rfl, run.made there called _ _ now (unissued p (List.mem_append_left _ inside)) (fit p every)⟩
  let laters := (ms.filterMap Begun.packet).map (·.id.val)
  have silent : landedRung laters ops = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun o isOp => ?_
    rcases (kinds o isOp).2 with k | ⟨k, token⟩ | k <;> rw [k]
    refine if_neg fun isNew => not_deferred token ?_
    obtain ⟨p, is, eq⟩ := List.mem_map.mp isNew
    rw [← eq]; exact timed p is
  -- The queue.
  have line1 : (TcpBurst.portOf (sends s1) x1 s1).queue = landedLine (sentBits := sentBits) x n.state_slot.val a s ps :=
    F.line mem kindN owner sync live.1 kindA fun r is => ⟨(minted r is).1, (minted r is).2.1⟩
  have line2 : landedLine (sentBits := sentBits) x n.state_slot.val a s (ps ++ ms.flatMap Begun.burst) = c.port.queue := by
    rw [T.queue, line1]
    unfold landedLine line
    rw [List.foldl_append]
  have joined : (q.contents.map (·.val)).Perm (s1.queue.contents.map (·.val) ++ (ms.flatMap Begun.burst).map (·.id.val)) := by
    have eq : q.contents.map (·.val) = c.port.queue.1 := by rw [T.port]; rfl
    rw [eq, T.queue]
    exact line_perm (by simp [TcpBurst.portOf])
  -- The new stage index of the host.
  have slots : n.state_slot.val < (indices x.hosts).length := by
    have := (List.getElem?_eq_some_iff.mp F.slot).1
    rwa [F.moved.slots, List.length_set] at this
  have slot2 : (reindexed x.hosts n.state_slot.val (some { i with index := c.index }))[n.state_slot.val]? =
      some { i with index := c.index } := List.getElem?_set_self slots
  obtain ⟨_, _, sw, _, _, released', _⟩ := T.row.others
  refine landing (SPRAY := SPRAY) (sentBits := sentBits) (rs := rs) (echoes := echoes) (req := req) (timer := timer)
    (ops := ops ++ ms.flatMap Begun.ops) (last := last) (ends := ends)
    owned ids distinct listed begin'.starts fit run (fun there => given.filled (run.still there)) buf held rest' sync wf live mem owner shape role ran
    L drawn empty (first.trans T.writes) rfl ?rings ?brought ?lone (renewed.starts T.keeps T.recovery F.slot slot2 F.grows (by have := T.issued; rw [F.moved.others.2.1] at this; exact this) T.agreed (congrArg (·.boards) T.port)) ?segments request
    (by rw [released']; exact released) (releases ?news) ?minted sound echo (.inr ?records) ?does (logged.then T.row.books)
    (fun o inside is => (List.mem_append.mp inside).elim (fun inside => now o inside is) fun inside => T.begins.due o inside is)
    (F.notes.adds.trans T.notes.adds) ?names trimmed silenced
  case names =>
    intro o inside wake
    rcases List.mem_append.mp inside with inside | inside
    · exact (names o inside wake).imp_left fun waits => joined.mem_iff.mpr (List.mem_append_left _ waits)
    · have := T.woken o inside wake
      rw [T.port] at this; exact .inl this
  case rings =>
    intro o inside
    rcases List.mem_append.mp inside with inside | inside
    · exact ⟨(kinds o inside).1, (kinds o inside).2.elim .inl fun k => k.elim (fun k => .inr (.inr ⟨k.1, .inr k.2⟩)) fun k => .inr (.inl k)⟩
    · exact rung o inside
  case brought =>
    unfold landedRung at brought silent ⊢
    rw [List.filterMap_append, silent]; exact brought
  case lone =>
    intro j h other host g inside g' inside' flow
    obtain ⟨p, atP⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨r, atR⟩ := List.mem_iff_getElem?.mp inside'
    exact other (OneSender.still begin'.lone still host F.host atP atR flow).1
  case segments =>
    exact TcpBurst.Notes.segments still (OneSender.single begin'.lone) F.host (F.notes.trans (TcpBurst.Notes.fixed senders T.notes))
  case news =>
    refine new_segments begin' listed mem kindN sync still F.host segments (fun p inside => ?_) fun p inside =>
      joined.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem inside))
    obtain ⟨home, above, _⟩ := numbered p (List.mem_append_left _ inside)
    exact ⟨home.trans owner.symm, F.grows.trans above⟩
  case minted =>
    intro p inside
    rw [List.append_assoc] at inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨home, above, below⟩ := minted p inside
      exact ⟨home, above, below.trans_le issue.1⟩
    · obtain ⟨home, above, below⟩ := numbered p inside
      exact ⟨home, F.grows.trans above, below⟩
  case records =>
    intro m declared p
    rw [held_host host1 T.row.hosts sw (fun _ _ => rfl) fun _ _ => by simp only [Board.host, optionsOf_rescored]]
    refine (records m declared p).imp_right fun ⟨eq, waits⟩ => ⟨eq, waits.imp_left fun waits => ?_⟩
    rcases List.mem_append.mp waits with waits | busy
    · exact List.mem_append_left _ (joined.mem_iff.mpr (List.mem_append_left _ waits))
    · exact List.mem_append_right _ busy
  case does =>
    intro R N' l _ _ _
    -- A segment that joined the queue has no HPCC record and no SACK blocks.
    have none' : ∀ r ∈ ms.flatMap Begun.burst, r.id.val ∉ s1.queue.contents.map (·.val) →
        recordIn (recordsOf s1.pfc) r.id.val = none ∧ replyIn (optionsOf s1.tcp_receivers) r.id.val = none ∧
        replyIn (bitmapsOf s1.swift_receivers) r.id.val = none := by
      intro r is was
      have is := List.mem_append_left (ms.filterMap Begun.packet) is
      have none' : HostArm.held x1 (descriptor n) r.id.val = SideRecords.empty := by
        rcases records _ mem r.id.val with same' | ⟨_, waits | ⟨_, eq⟩⟩
        · exact same'.trans (run.blank there _ (unissued r is) _ mem)
        · rcases List.mem_append.mp waits with waits | busy
          · exact absurd waits was
          · exact absurd (issued.held _ mem _ (held_busy mem kindN sync F.host busy)) (unissued r is)
        · exact absurd eq.symm (foreign r is)
      unfold HostArm.held at none'
      rw [kindN] at none'
      dsimp only at none'
      rw [show (states x1.hosts)[(descriptor n).stateSlot]? = some s1 from host1] at none'
      simpa only [SideRecords.empty, SideRecords.mk.injEq, Option.bind_some] using none'
    have same_side {α : Type} (f : Nat → Option α)
        (blank : ∀ r ∈ ms.flatMap Begun.burst, r.id.val ∉ s1.queue.contents.map (·.val) → f r.id.val = none) :
        (fun p => if p ∈ q.contents.map (·.val) then f p else none) = fun p => if p ∈ s1.queue.contents.map (·.val) then f p else none := by
      funext p
      by_cases was : p ∈ s1.queue.contents.map (·.val)
      · rw [ite_eq_left was, ite_eq_left (joined.mem_iff.mpr (List.mem_append_left _ was))]
      · rw [ite_eq_right was]
        split
        · rename_i now
          obtain ⟨r, is, rfl⟩ := List.mem_map.mp ((List.mem_append.mp (joined.mem_iff.mp now)).resolve_left was)
          exact blank r is was
        · rfl
    have same_records : N'.rest.records = (row sentBits (indices x1.hosts) x1.tcp_sent_segments x.image n.state_slot.val s1).rest.records :=
      same_side (recordIn (recordsOf s1.pfc)) fun r is was => (none' r is was).1
    have same_options : N'.rest.options = (row sentBits (indices x1.hosts) x1.tcp_sent_segments x.image n.state_slot.val s1).rest.options := by
      change SwitchArm.visible _ (optionsOf (rescored c.port.boards s1.tcp_receivers)) = SwitchArm.visible _ (optionsOf s1.tcp_receivers)
      rw [optionsOf_rescored]
      exact same_side (replyIn (optionsOf s1.tcp_receivers)) fun r is was => (none' r is was).2.1
    have same_bitmaps : N'.rest.bitmaps = (row sentBits (indices x1.hosts) x1.tcp_sent_segments x.image n.state_slot.val s1).rest.bitmaps :=
      same_side (replyIn (bitmapsOf s1.swift_receivers)) fun r is was => (none' r is was).2.2
    have rest := after_starts (sentBits := sentBits) (marks1 := indices x1.hosts) (segs1 := x1.tcp_sent_segments)
      slot2 T.keeps.fixed T.port same_records same_options same_bitmaps
    have wake : N'.wake = c.port.wake := by rw [T.port]; rfl
    have plan : ({ rest := N'.rest, wake := N'.wake, waiting := l.2
                   join := ⟨false, (ps ++ ms.flatMap Begun.burst).map (·.id.val), (ms.filterMap Begun.packet).map (·.id.val),
                     if echoes then rs.map (·.id.val) else [], l.1⟩
                   ops := ops ++ ms.flatMap Begun.ops, ends := ends } : Plan Kept) =
        withStarts { rest := (row sentBits (indices x1.hosts) x1.tcp_sent_segments x.image n.state_slot.val s1).rest
                     wake := s1.tx_ready_pending, waiting := (landedLine (sentBits := sentBits) x n.state_slot.val a s ps).2
                     join := ⟨false, ps.map (·.id.val), [], if echoes then rs.map (·.id.val) else [],
                       (landedLine (sentBits := sentBits) x n.state_slot.val a s ps).1⟩
                     ops := ops, ends := ends } i c ms := by
      rw [rest, wake, show l = c.port.queue from line2, List.map_append]; rfl
    exact Eq.mpr (congrArg (fun plan => replies .host _ a plan _) plan) does

/-- An arrival with at most one answer is a first part. -/
theorem Answering.first {SPRAY : Bool} {x x1 : Rust} {slot : Nat} {a : Raw} {s s1 : image.HostState} {reply : Option image.PacketDescriptor}
    {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot} {i : stage_index.HostStageSlot}
    (F : Answering x x1 slot a s s1 reply ops mark) (whole : x.local_node = none) (choosing : Choosing x) (index : (indices x1.hosts)[slot]? = some i)
    (paths : ∀ r ∈ reply, HasPath SPRAY x x1 r) :
    FirstPart SPRAY x x1 slot a s s1 i reply.toList reply.toList := by
  obtain ⟨m, drops, entered⟩ := F.entered
  exact ⟨F.host, F.moved whole index, index, ⟨F.busy, F.departed⟩, F.grows, ⟨m, drops, entered, F.lined entered⟩, F.lengths, fun _ is => is, fun _ is => .inl is,
    by rw [F.ledger]; exact .refl _ _ _, .kept F.paths choosing
      (fun _ ⟨r, is, who⟩ => ⟨r, by rw [is]; exact List.mem_singleton_self r, who⟩) (by simpa using paths)⟩

/-- **The run-level half of an arrival with at most one answer, which may start stages.** `F` is the call without the
    starts, `T` are the starts, and `does` is the protocol of both. -/
theorem staging {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x x1 shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children mid blank : Children} {s s1 : RustTime.image.HostState} {ops : List scalar.ChildEmission}
    {reply : Option RustTime.image.PacketDescriptor} {echoes : Bool} {mark : Option stage_index.HostStageSlot}
    {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun}
    {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Answering x x1 n.state_slot.val a s s1 reply ops mark) (T : EndStarts SPRAY x1 shown n a s1 i c ms q last mid children)
    (slot : (indices x1.hosts)[n.state_slot.val]? = some i) (senders : s1.generators.val.map fixedOf = s.generators.val.map fixedOf)
    (empty : blank.val = []) (batch : Batch a s.next_origin_seq blank rows s1.next_origin_seq mid)
    (wires : rows.map Recorded.wire = emits a s.next_origin_seq.val ops)
    (rings : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ (row.event.kind = .TxReady ∨
      row.event.kind = .PacingTimer ∧ (image.packetIdentity row.event.payload.val).kind = .rocePacingTimer ∨
        row.event.kind = .RetransmissionTimeout))
    (renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s1).rest)
    (request : Request req (wire a (fix.marks a)) timer)
    (released : x1.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (releases : NewSegments image (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)) (q.contents.map (·.val)) (ms.flatMap Begun.burst) →
      ∀ {seq rows req r}, r.supersededTimer = timer →
      DispatchProof.Model.Replied image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (minted : ∀ r ∈ reply, r.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
      r.id.val / image.nodes.length < s1.next_payload_seq.val)
    (paths : ∀ r ∈ reply, HasPath SPRAY x x1 r)
    (sound : ∀ r ∈ reply, r.ecn_marked = (fix.marks a && echoes) ∧ kindOf r.kind = .feedback ∧ fits (factsOf r) ∧
      a.target.val ∈ course r.id.val)
    (echo : echoes = true → ∀ r ∈ reply, (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity r.id.val).kind = .feedback ∧
      (image.packetIdentity r.id.val).flow = (image.packetIdentity a.payload.val).flow)
    (records : ∀ m ∈ image.nodes, ∀ p, HostArm.held x1 m p = HostArm.held x m p ∨
      m = descriptor n ∧ (p ∈ s1.queue.contents.map (·.val) ++
        (s.in_service.map (·.val)).toList ∨ Arrives (wire a (fix.marks a)) ∧ a.payload.val = p))
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      let N := row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s1
      let l := queueAfter (sentBits := sentBits) x n.state_slot.val a s reply
      let new := reply.toList.map (·.id.val)
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        (withStarts { rest := N.rest, wake := N.wake, waiting := l.2
                      join := ⟨false, new, [], if echoes then new else [], l.1⟩, ops := ops, ends := ends } i c ms) timer)
    (logged : Logged x x1 a ends reply.toList) (now : ∀ o ∈ ops, o.kind = .TxReady → o.time_ns = a.key.time_ns)
    (names : ∀ o ∈ ops, o.kind = .TxReady →
      o.payload.val ∈ s1.queue.contents.map (·.val) ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (silenced : ends = some .Trimmed → echoes = false) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have eq : indices x1.hosts = reindexed x.hosts n.state_slot.val mark := congrArg Prod.fst F.slots
  have parts := wires_proposed wires fun row inside => (rings row inside).2.1
  have line : ∀ slot, landedLine (sentBits := sentBits) x slot a s reply.toList = queueAfter (sentBits := sentBits) x slot a s reply := fun _ => rfl
  refine arrival_starts owned ids distinct listed begin' sized run given buf held rest' sync wf live mem owner shape role ran
    (F.first real.whole (run.still sync.valid.2.2.2.2.2.2.2.2.2).choosing slot paths) T senders empty ⟨rows, batch, wires, parts⟩ (fun o isOp => ?_) (by rw [eq, F.ledger]; exact renewed)
    request released releases (fun r is => minted r (by simpa using is)) (fun r is => (sound r (by simpa using is)).2.2.1)
    (fun r is => ?_) (fun on r is => echo on r (by simpa using is)) records (by rw [eq, F.ledger]; exact does) logged now names trimmed silenced
  · have there' : (o.target, o.kind, o.payload, o.time_ns, false) ∈ rows.map proposed := parts ▸ List.mem_map_of_mem isOp
    obtain ⟨row, inside, eq⟩ := List.mem_map.mp there'
    simp only [proposed, Prod.mk.injEq] at eq
    obtain ⟨target, kind', payload, _, _⟩ := eq
    obtain ⟨one, _, three⟩ := rings row inside
    rw [kind', payload] at three
    exact ⟨by rw [← target, one, own], three⟩
  · obtain ⟨one, two, _, four⟩ := sound r (by simpa using is)
    exact ⟨one, two, four⟩

end DispatchProof.HostArm
