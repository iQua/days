import Proof.Dispatch.StageArrival
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.TcpPlan

/-! # An arrival that starts stages

The last acknowledged byte of a stage, and the bytes that a stage waits for, can make other
stages of the host ready. They start in the same call. `Starts` is this last part of the call.
`staging` is the run-level half of the whole call: the part before it (`Answering`), then the
starts. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes
open SourceTick (Look)
open TcpTimeout (spot place_spot)

variable {sentBits : SentBits}

/-- **The last part of a call: the starts `ms`**, from `x`, where the host is `s` with the index
    `i`, to `y`, where it has the tables `c`. -/
structure Starts (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (s : image.HostState) (i : stage_index.HostStageSlot)
    (c : Board) (ms : List Begun) (last : U64) (mid out : Children) : Prop where
  keeps : Keeps' s.roce_selective (boardOf s i noCauses) c
  begins : AllBegin x.image node.id s.generators.val s.next_payload_seq ms c.next
  row : Rewritten x y node.state_slot.val (c.host s last) { i with index := c.index }
  stored : Holds' x y a (ms.filterMap Begun.packet)
  begets : ∀ p ∈ ms.filterMap Begun.packet, Begets s.generators.val s.stages.val p.kind p.flow
  writes : Writes a s.next_origin_seq last mid out (ms.filterMap Begun.op)

/-- What the run knows of the host before the starts, it knows after them. -/
theorem Renewed.starts {before : Kept} {is is' : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : image.SimulationImage} {slot : Nat} {s : image.HostState} {i : stage_index.HostStageSlot} {c : Board} {last : U64}
    (R : Renewed before (row sentBits is ledger net slot s).rest) (K : Keeps' s.roce_selective (boardOf s i noCauses) c)
    (old : is[slot]? = some i) (new : is'[slot]? = some { i with index := c.index }) :
    Renewed before (row sentBits is' ledger' net' slot (c.host s last)).rest where
  rests j g at' idle := by
    obtain ⟨g1, at1, flow1, idle1⟩ := R.rests j g at' idle
    obtain ⟨g2, at2, flow2, idle2⟩ := K.rests j g1 at1 idle1
    exact ⟨g2, at2, flow2.trans flow1, idle2⟩
  counted all := K.counted (R.counted all)
  fixed := K.fixed.trans R.fixed
  records := R.records
  planned := K.planned.trans R.planned
  unreleased old := K.unreleased (R.unreleased old)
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
  replies := R.replies

/-- The private state after the starts, from the one before them. -/
theorem row_starts {is is' : List stage_index.HostStageSlot} {ledger : Ledger} {net : image.SimulationImage} {slot : Nat}
    {s : image.HostState} {i : stage_index.HostStageSlot} {c : Board} {last : U64}
    (K : Keeps' s.roce_selective (boardOf s i noCauses) c) (new : is'[slot]? = some { i with index := c.index }) :
    (row sentBits is' ledger net slot (c.host s last)).rest = (row sentBits is ledger net slot s).rest.after i c := by
  have flows : ∀ f, (c.senders.val.any fun g => decide (g.flow = f)) = s.generators.val.any fun g => decide (g.flow = f) := by
    have reads : ∀ (l : List image.FlowGeneratorState) f, (l.any fun g => decide (g.flow = f)) =
        (l.map fixedOf).any fun q => decide (q.1 = f) := fun l f => by rw [List.any_map]; rfl
    intro f
    rw [reads, reads, show c.senders.val.map fixedOf = s.generators.val.map fixedOf from K.fixed]
  simp only [row, Board.host, flows, Kept.after, new]
  rfl

/-- **A step with the starts after it.** The new packets come later, with their timers. -/
def withStarts (plan : Plan Kept) (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun) : Plan Kept :=
  { plan with
    rest := plan.rest.after i c
    join := { plan.join with later := (ms.filterMap Begun.packet).map (·.id.val) }
    ops := plan.ops ++ ms.filterMap Begun.op }

/-- The place of a packet in the queue does not depend on packets that are not in the queue. -/
theorem placed_apart {look look' : Look} {packet : image.PacketDescriptor} {time : U64} {q : List event.PayloadId}
    (same' : ∀ p ∈ q, (look' p).map StoreProof.entryOf = (look p).map StoreProof.entryOf) :
    SourceTick.placed look' packet time q = SourceTick.placed look packet time q := by
  have seen : ∀ o : Option scalar.ResidentPacket, o.map TcpTimeout.shows =
      (o.map StoreProof.entryOf).map fun e => (e.sourceTime, { e.descriptor with ecn_marked := false }) := by
    intro o; cases o <;> rfl
  unfold SourceTick.placed
  rw [place_spot, place_spot]
  exact congrArg (fun l => q.insertIdx (spot packet time l) packet.id)
    (List.map_congr_left fun p inside => by rw [seen, seen, same' p inside])

/-- **The whole call, as one step**: what its first part did, with the starts after it. `apart` says
    that the new packets of the starts do not wait in the queue and were not stored before. -/
theorem Answering.starts {x x1 y : Rust} {node : image.NodeDescriptor} {a : Raw} {s s1 : image.HostState}
    {reply : Option image.PacketDescriptor} {ops : List scalar.ChildEmission} {mark : Option stage_index.HostStageSlot}
    {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {last : U64} {mid out : Children}
    (F : Answering x x1 node.state_slot.val a s s1 reply ops mark) (T : Starts x1 y node a s1 i c ms last mid out)
    (grows : s1.next_payload_seq.val ≤ c.next.val)
    (count : last.val = s1.next_origin_seq.val + (ms.filterMap Begun.op).length)
    (apart : ∀ p ∈ ms.filterMap Begun.packet, packets x p.id.val = none ∧ p.id ∉ s.queue.contents) :
    Answering x y node.state_slot.val a s (c.host s1 last) reply (ops ++ ms.filterMap Begun.op)
      (some { i with index := c.index }) (ms.filterMap Begun.packet) := by
  obtain ⟨hs, ps, trace, probe, same'⟩ := T.row.others
  have others : y.switch_states = x1.switch_states ∧ y.switch_queue_bytes = x1.switch_queue_bytes ∧
      y.switch_pfc_orders = x1.switch_pfc_orders ∧ y.local_node = x1.local_node ∧ y.image = x1.image ∧
      y.tcp_sent_segments = x1.tcp_sent_segments ∧ y.has_selective_roce = x1.has_selective_roce ∧ y.spray = x1.spray := by
    rw [same']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨sw1, sw2, sw3, whole, net, ledger, flag, spray⟩ := others
  have kept := fun {p : Nat} (old : p ∉ (ms.filterMap Begun.packet).map (·.id.val)) =>
    T.stored.kept p fun q inside eq => old (List.mem_map.mpr ⟨q, inside, eq⟩)
  have after : packets y = added (packets x1) a (ms.filterMap Begun.packet) := by
    funext p
    by_cases inside : p ∈ (ms.filterMap Begun.packet).map (·.id.val)
    · obtain ⟨q, is, rfl⟩ := List.mem_map.mp inside
      rw [added_new T.stored.distinct is, (T.stored.fresh q is).2]
    · rw [added_other inside, kept inside]
  refine ⟨F.host, by rw [T.row.hosts, F.hosts, List.set_set], ?_, ?_, whole.trans F.whole, net.trans F.net, ledger.trans F.ledger,
    flag.trans F.flag, T.stored.store, ?_, ?_, ?_, F.grows.trans grows, F.busy, F.departed, ?_⟩
  · refine Prod.ext ?_ (T.row.form.trans (congrArg Prod.snd F.slots))
    refine T.row.slots.trans ?_
    have first : indices x1.hosts = reindexed x.hosts node.state_slot.val mark := congrArg Prod.fst F.slots
    rw [first]
    cases mark with
    | none => rfl
    | some j => exact List.set_set ..
  · exact ⟨sw1.trans F.switches.1, sw2.trans F.switches.2.1, sw3.trans F.switches.2.2⟩
  · obtain ⟨m, drops, _, enters⟩ := F.stock
    refine ⟨m, drops, fun r inside => ?_, ?_⟩
    · have before := (T.stored.fresh r inside).1
      cases reply with
      | none => rw [← before]; exact (congrFun enters _).symm
      | some q =>
        by_cases eq : r.id.val = q.id.val
        · rw [eq]; exact enters.1
        · rw [← before, enters.2]
          simp [added, StoreSpec.Map.put, eq]
    · cases reply with
      | none =>
        dsimp only at enters ⊢
        rw [after, enters]; rfl
      | some q =>
        dsimp only at enters ⊢
        refine ⟨enters.1, ?_⟩
        rw [after, enters.2]; rfl
  · have lined := F.queue
    cases reply with
    | none => exact lined
    | some r =>
      refine Eq.trans lined (placed_apart fun p inside => ?_).symm
      exact kept fun new => by
        obtain ⟨q, is, eq⟩ := List.mem_map.mp new
        exact (apart q is).2 (UScalar.eq_of_val_eq eq ▸ inside)
  · have step := KeepsPaths.of net spray
    refine ⟨step.choosing ∘ F.paths.choosing, fun choosing d now was => ?_, step.sprays.trans F.paths.sprays⟩
    have old : d.id.val ∉ (ms.filterMap Begun.packet).map (·.id.val) := fun new => by
      obtain ⟨q, is, eq⟩ := List.mem_map.mp new
      have blank := (apart q is).1
      rw [eq] at blank
      exact was (by rw [← StoreProof.storeView_eq]; exact Option.map_eq_none_iff.mp blank)
    have here : StoreProof.storeMap StoreProof.payloadOf x1.packets d.id.val ≠ none := by
      rw [← StoreProof.storeView_eq] at now ⊢
      intro blank
      have : packets y d.id.val = none := (kept old).trans (Option.map_eq_none_iff.mpr blank)
      exact now (Option.map_eq_none_iff.mp this)
    exact (step.path (F.paths.choosing choosing) d now here).trans (F.paths.path choosing d here was)
  · change last.val = _
    rw [count, F.cursor, List.length_append]; omega

/-- The id of a packet that waits at a host was given before. -/
theorem waiting_below {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor}
    {s : RustTime.image.HostState} {p : Nat} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) (waits : p ∈ s.queue.contents.map (·.val)) :
    Below image (counters payloads) before p := by
  have here := host_state declared kindM sync host
  have held := sync.valid.2.2.2.2.2.2.2.1.held m declared p
  obtain ⟨id, k, slot⟩ := m
  cases kindM
  rw [eq_of_heq here] at held
  exact held (List.mem_append_left _ waits)

/-- What the model reads of an event is in its proposal. -/
private def bringsNamed (later : List Nat) (q : event.NodeId × event.EventKind × event.PayloadId × U64 × Bool) : Option Nat :=
  match q.2.1 with
  | .PacingTimer => if q.2.2.1.val ∈ later then some q.2.2.1.val else none
  | _ => none

/-- **What the start of a stage needs of the run.** All but `starts` are facts about the image. -/
structure Starting (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) (course : Course)
    (identity : Nat → Option SwitchArm.Facts) (reached : Reached Kept) : Prop where
  nodes : net.nodes.val.length = image.nodes.length
  small : ∀ m ∈ image.nodes, m.id < image.nodes.length
  tokens : Tokens image net
  lone : OneSender net
  /-- No TCP sender is a stage of a collective. -/
  plain : ∀ s ∈ net.host_states.val, NoTcpStage s
  /-- The sender of a compute stage has packets of 0 bytes. -/
  timers : EmptyTimers net
  /-- The data and the messages of a flow start at the host with its sender. -/
  starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
    (states x.hosts)[m.stateSlot]? = some h → identity p = some f → Deferred f.kind →
    TcpTimeout.sends h f.flow = true → m.id ∈ course p

/-- The tables of a host in a run are those that the starts need. `s'` is the host after a call that
    changed neither a flow nor a plan. -/
theorem Starting.sound {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {course : Course}
    {identity : Nat → Option SwitchArm.Facts} {reached : Reached Kept} (given : Starting image net course identity reached)
    {x : Rust} (still : Still net x) {slot : Nat} {s s' : RustTime.image.HostState} {i i' : stage_index.HostStageSlot}
    (host : (states x.hosts)[slot]? = some s) (index : (indices x.hosts)[slot]? = some i)
    (fixed : s'.generators.val.map fixedOf = s.generators.val.map fixedOf) (stages : planned s'.stages.val = planned s.stages.val)
    (table : i'.index.generators_by_flow = i.index.generators_by_flow) : Sound (boardOf s' i' noCauses) where
  keyed := keyed_none
  finds := by
    intro t flow position g is first at'
    obtain ⟨g', there, same'⟩ := same_at fixed at'
    exact (congrArg Prod.fst same').trans (at_host still.finds host (by rw [index]; exact (congrArg some table).symm.trans is) first there)
  sole := by
    intro p q g g' one two flow
    obtain ⟨h, there, same1⟩ := same_at fixed one
    obtain ⟨h', there', same2⟩ := same_at fixed two
    exact (OneSender.still given.lone still host host there there'
      (((congrArg Prod.fst same1).symm.trans flow).trans (congrArg Prod.fst same2))).2
  plain := by
    intro p g r t one two is
    have senders' := congrArg (·[slot]?) still.fixed
    have others' := congrArg (·[slot]?) still.planned
    have here : (senders x)[slot]? = some s.generators.val := by unfold senders; rw [List.getElem?_map, host]; rfl
    have there : ∃ o, (others x)[slot]? = some o ∧ o.stages = s.stages.val := by
      unfold others; rw [List.getElem?_mapIdx, host]; exact ⟨_, rfl, rfl⟩
    obtain ⟨o, there, eq⟩ := there
    simp only [List.getElem?_map, here, there, Option.map_some] at senders' others'
    obtain ⟨s0, first, same0⟩ := Option.map_eq_some_iff.mp senders'.symm
    rw [first, Option.map_some, Option.some.injEq, eq] at others'
    obtain ⟨g1, at1, same1⟩ := same_at (fixed.trans same0.symm) one
    obtain ⟨r1, at2, same2⟩ := same_at (f := fun o : Option RustTime.image.CollectiveStage => o.map plannedOf)
      (stages.trans others') two
    cases r1 with
    | none => simp at same2
    | some r1 =>
      obtain ⟨t', is'⟩ := tcp_fixed same1 is
      exact given.plain s0 (List.mem_of_getElem? first) at1 at2 is'

/-- **The run-level half of an arrival that may start stages.** `F` is the call without the
    starts, `T` are the starts, and `does` is the protocol of both. -/
theorem staging {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (begin' : Starting image net course fix.identity reached)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x x1 shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children mid blank : Children} {s s1 : RustTime.image.HostState} {ops : List scalar.ChildEmission}
    {reply : Option RustTime.image.PacketDescriptor} {echoes : Bool} {mark : Option stage_index.HostStageSlot}
    {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {last : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Answering x x1 n.state_slot.val a s s1 reply ops mark) (T : Starts x1 shown n a s1 i c ms last mid children)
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
    (releases : ∀ {seq rows req r}, r.supersededTimer = timer →
      DispatchProof.Model.Replied image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (minted : ∀ r ∈ reply, r.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
      r.id.val / image.nodes.length < s1.next_payload_seq.val)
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
                      join := ⟨false, new, [], if echoes then new else [], l.1⟩, ops := ops } i c ms) timer) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have issued := sync.valid.2.2.2.2.2.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      arm a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have still := run.still there
  have kindN : (descriptor n).kind = .host := by rw [shape] at role; exact (Prod.mk.inj role).1.symm
  have low : n.id.val < image.nodes.length := begin'.small _ mem
  let ps := ms.filterMap Begun.packet
  have issue := T.begins.minted
  have net1 : x1.image = net := F.net.trans still.image
  have numbered : ∀ p ∈ ps, p.id.val % image.nodes.length = a.target.val ∧
      s1.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧ p.id.val / image.nodes.length < c.next.val := by
    intro p inside
    obtain ⟨count, number, counts, id, above, below, _⟩ := issue.2 p inside
    have size : count.val = image.nodes.length := by
      rw [SwitchReady.nodes_val counts]
      exact (congrArg (fun m : RustTime.image.SimulationImage => m.nodes.val.length) net1).trans begin'.nodes
    rw [made id, size, idOf_mod low, idOf_div low]
    exact ⟨congrArg _ own, above, below⟩
  have unissued : ∀ p ∈ ps, ¬Below image (counters payloads) before p.id.val := fun p inside =>
    new_id mem kindN sync F.host ((numbered p inside).1.trans owner.symm) (F.grows.trans (numbered p inside).2.1)
  have came : Arrives (project fix.marks a) := .inl (by
    change kind a.kind = _; rw [shape] at role; exact (Prod.mk.inj role).2.symm)
  have foreign : ∀ p ∈ ps, p.id.val ≠ a.payload.val := fun p inside eq =>
    unissued p inside (eq ▸ issued.flying _ live.1 came)
  -- A new packet was not stored before the call, and it does not wait in the queue.
  have older : ∀ p ∈ ps, packets x p.id.val = none := by
    intro p inside
    obtain ⟨m, drops, _, enters⟩ := F.stock
    refine (drop_other drops (foreign p inside)).symm.trans ?_
    have blank' := (T.stored.fresh p inside).1
    cases reply with
    | none => exact (congrFun enters _).symm.trans blank'
    | some q =>
      by_cases eq : p.id.val = q.id.val
      · rw [eq]; exact enters.1
      · rw [← blank', enters.2]; simp [added, StoreSpec.Map.put, eq]
  have waits : ∀ p ∈ ps, p.id ∉ s.queue.contents := by
    intro p inside waiting
    exact unissued p inside (waiting_below mem kindN sync F.host (List.mem_map_of_mem waiting))
  have entry : ∀ p ∈ ps, packets shown p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩ :=
    fun p inside => (T.stored.fresh p inside).2
  have now : ∀ p ∈ ps, (reads (H := Kept) SPRAY net fits payloads).identity shown p.id.val = some (factsOf p) := by
    intro p inside
    change (packets shown p.id.val).map _ = _; rw [entry p inside]; rfl
  have fit : ∀ p ∈ ps, fits (factsOf p) := fun p inside =>
    sized _ (start_fits begin'.timers still F.host ((T.begets p inside).earlier renewed.rests renewed.fixed renewed.planned))
  have identity : ∀ p ∈ ps, fix.identity p.id.val = some (factsOf p) := fun p inside =>
    run.made there called _ _ (now p inside) (unissued p inside) (fit p inside)
  have deferred : ∀ p ∈ ps, Deferred (kindOf p.kind) := by
    intro p inside
    obtain ⟨_, _, _, _, _, _, which, _⟩ := issue.2 p inside
    rcases which with k | k <;> rw [k]
    · exact .inl rfl
    · exact .inr rfl
  have timed : ∀ p ∈ ps, Deferred (image.packetIdentity p.id.val).kind := fun p inside => by
    rw [listed.packet (identity p inside)]; exact deferred p inside
  have bare : ∀ t, TokenIn s1.generators.val t → (image.packetIdentity t.val).kind = .rocePacingTimer := by
    intro t is
    obtain ⟨g, inside, is⟩ := tokens_fixed senders is
    exact begin'.tokens.here still (List.mem_of_getElem? F.host) inside is
  let new := ps.map (·.id.val)
  have mine : ∀ {p}, p ∈ new ↔ ∃ q ∈ ps, q.id.val = p := List.mem_map
  -- The events of the starts.
  obtain ⟨rows', batch', wires', parts⟩ := T.writes
  obtain ⟨brings, each⟩ := T.begins.events (fun t => t.val ∈ new) (fun p inside => mine.mpr ⟨p, inside, rfl⟩)
    fun t own inside => by
      obtain ⟨p, isNew, eq⟩ := mine.mp inside
      exact not_deferred (bare t own) (eq ▸ timed p isNew)
  have shape' : ∀ row ∈ rows', row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .PacingTimer ∧
      (row.event.payload.val ∈ new ∨ (image.packetIdentity row.event.payload.val).kind = .rocePacingTimer) := by
    intro row inside
    have there' : proposed row ∈ (ms.filterMap Begun.op).map fun o => (o.target, o.kind, o.payload, o.time_ns, false) :=
      parts ▸ List.mem_map_of_mem inside
    obtain ⟨o, isOp, eq⟩ := List.mem_map.mp there'
    simp only [proposed, Prod.mk.injEq] at eq
    obtain ⟨target, kind', payload, _, unmarked⟩ := eq
    obtain ⟨one, two, three⟩ := each o isOp
    refine ⟨by rw [← target, one, own], unmarked.symm, by rw [← kind', two], ?_⟩
    rcases three with ⟨p, isNew, eq⟩ | token
    · exact .inl (mine.mpr ⟨p, isNew, by rw [eq, payload]⟩)
    · exact .inr (payload ▸ bare _ token)
  have count : last.val = s1.next_origin_seq.val + (ms.filterMap Begun.op).length := by
    have one := (EventProof.batch_result batch').2.1
    have two := congrArg List.length parts
    simp only [List.length_map] at two
    omega
  have start : s1.next_origin_seq.val = s.next_origin_seq.val + ops.length := F.cursor
  have slot' : (reindexed x.hosts n.state_slot.val mark)[n.state_slot.val]? = some i := by
    have eq : indices x1.hosts = reindexed x.hosts n.state_slot.val mark := congrArg Prod.fst F.slots
    rw [← eq]; exact slot
  have slot2 : (reindexed x.hosts n.state_slot.val (some { i with index := c.index }))[n.state_slot.val]? =
      some { i with index := c.index } := by
    have inside : n.state_slot.val < (indices x.hosts).length := by
      have := (List.getElem?_eq_some_iff.mp slot').1
      cases mark with
      | none => exact this
      | some _ => simpa [reindexed] using this
    exact List.getElem?_set_self inside
  obtain ⟨_, _, _, _, others⟩ := T.row.others
  have timers : shown.superseded_timers = x1.superseded_timers ∧ shown.switch_states = x1.switch_states := by
    rw [others]; exact ⟨rfl, rfl⟩
  have host1 : (states x1.hosts)[n.state_slot.val]? = some s1 := by
    rw [F.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.host).1]
  refine answering (SPRAY := SPRAY) (reply := reply) (echoes := echoes) (rows := rows ++ rows') (later := ps) (cursor := last)
    owned ids distinct run given buf held rest' sync wf live mem owner shape role ran
    (F.starts T issue.1 count fun p inside => ⟨older p inside, waits p inside⟩) empty (batch_append batch batch')
    (by rw [List.map_append, wires, wires', start, emits_append]) ?rings (renewed.starts T.keeps slot' slot2) request
    (by rw [timers.1]; exact released) releases (fun r is => ⟨(minted r is).1, (minted r is).2.1, (minted r is).2.2.trans_le issue.1⟩)
    sound echo ?records ?does ?starts ⟨T.stored.distinct, ?once⟩ ?brings
  case rings =>
    intro row inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨target, plain, which⟩ := rings row inside
      exact ⟨target, plain, which.imp_right (·.imp_left fun ⟨timer, token⟩ => ⟨timer, .inl token⟩)⟩
    · obtain ⟨target, plain, timer, isNew | free⟩ := shape' row inside
      · obtain ⟨q, is, eq⟩ := mine.mp isNew
        exact ⟨target, plain, .inr (.inl ⟨timer, .inr ⟨eq ▸ timed q is, isNew⟩⟩)⟩
      · exact ⟨target, plain, .inr (.inl ⟨timer, .inl free⟩)⟩
  case does =>
    intro R N l isNew
    rw [show N.rest = _ from row_starts (is := reindexed x.hosts n.state_slot.val mark) T.keeps slot2]
    exact does
  case records =>
    intro m declared p
    rw [held_host host1 T.row.hosts timers.2 fun _ _ => rfl]
    exact records m declared p
  case starts =>
    intro p inside
    obtain ⟨_, _, _, _, _, _, which, unmarked, sends⟩ := issue.2 p inside
    obtain ⟨g, mem', flow⟩ := sends_fixed senders sends
    refine ⟨(numbered p inside).1, F.grows.trans (numbered p inside).2.1, (numbered p inside).2.2, unmarked,
      fit p inside, which, owner ▸ ?_⟩
    exact begin'.starts there mem kindN F.host (identity p inside) (deferred p inside)
      (List.any_eq_true.mpr ⟨g, mem', by simp [factsOf, flow]⟩)
  case once =>
    intro r is inside
    obtain ⟨q, isNew, eq⟩ := mine.mp inside
    have above := (numbered q isNew).2.1
    rw [eq] at above
    exact absurd (minted r is).2.2 (Nat.not_lt.mpr above)
  case brings =>
    have first : rows.filterMap (bringsOf new) = [] := by
      refine List.filterMap_eq_nil_iff.mpr fun row inside => ?_
      obtain ⟨_, _, wake | ⟨timer, token⟩ | timer⟩ := rings row inside
      · simp [bringsOf, wake]
      · unfold bringsOf
        rw [timer]
        refine if_neg fun isNew => not_deferred token ?_
        obtain ⟨q, is, eq⟩ := mine.mp isNew
        change Deferred (image.packetIdentity row.event.payload.val).kind
        rw [← eq]; exact timed q is
      · simp [bringsOf, timer]
    have one : ∀ l : List Recorded, l.filterMap (bringsOf new) = (l.map proposed).filterMap (bringsNamed new) := by
      intro l; rw [List.filterMap_map]
      refine List.filterMap_congr fun r _ => ?_
      simp only [bringsOf, Function.comp, bringsNamed, proposed]
      cases r.event.kind <;> rfl
    rw [List.filterMap_append, first, List.nil_append, one, parts, List.filterMap_map]
    refine (List.filterMap_congr fun o inside => ?_).trans brings
    simp only [Function.comp, bringsNamed, (each o inside).2.1, bringsOp]

/-- The starts send only pacing timers. -/
theorem AllBegin.paced {net : image.SimulationImage} {node : event.NodeId} {l : List image.FlowGeneratorState} {seq last : U64}
    {ms : List Begun} (begins : AllBegin net node l seq ms last) : ∀ o ∈ ms.filterMap Begun.op, o.kind = .PacingTimer := by
  induction begins with
  | nil => simp
  | @cons g seq m ms last flow own one rest ih =>
    intro o inside
    obtain ⟨m', member, is⟩ := List.mem_filterMap.mp inside
    rcases List.mem_cons.mp member with rfl | member
    · cases one with
      | nothing child _ => simp [Begun.op, child] at is
      | packet child _ _ _ _ _ _ => simp only [Begun.op, child, Option.map_some, Option.some.injEq] at is; rw [← is]
      | pace child _ _ => simp only [Begun.op, child, Option.map_some, Option.some.injEq] at is; rw [← is]
    · exact ih o (List.mem_filterMap.mpr ⟨m', member, is⟩)

/-- **The effect of feedback on the timers of its host, with the starts.** A start arms no
    retransmission timer, so only the reaction counts. -/
theorem feedback_starts {image : SimulationImage (family (Role Kept))} {replies : Replies (Role Kept)}
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (armed : image.armedTimers = armedTimers) {m : NodeDescriptor} {h : model.TransitionHandler} {a : Raw} {mark : Bool}
    {input : RoleState (family (Role Kept)) m.kind} (host : m.kind = .host) (owner : m.id = a.target.val)
    (came : a.kind = .RemoteArrival) {flow : Nat}
    (feedback : (image.packetIdentity a.payload.val).kind = .feedback)
    (named : (image.packetIdentity a.payload.val).flow = flow)
    {R : RoleState (family (Role Kept)) .host} (here : HEq input R) {plan : Plan Kept} {timer : Option ArmedTimer}
    {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} (does : replies .host R a (withStarts plan i c ms) timer)
    (keeps : armedIn plan.rest.state.roce_selective c.senders.val =
      armedIn plan.rest.state.roce_selective plan.rest.state.generators.val)
    {net : RustTime.image.SimulationImage} {node : event.NodeId} {l : List RustTime.image.FlowGeneratorState} {seq0 last : U64}
    (begins : AllBegin net node l seq0 ms last)
    (others : besides flow (armedIn plan.rest.state.roce_selective plan.rest.state.generators.val) = besides flow (armedAt R))
    (own : ∀ seq, Swap a.target.val a.key.time_ns.val ((armedAt R).lookup flow)
      ((armedIn plan.rest.state.roce_selective plan.rest.state.generators.val).lookup flow) timer
      ((emits a seq plan.ops).filter fun child => child.kind == .retransmissionTimeout))
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {r : TransitionResult (family (Role Kept)) m.kind}
    (called : DispatchProof.Model.Replied image replies h m a mark input seq rows req r) : FeedbackTimerEffect image m (wire a mark) input r := by
  have quiet : ∀ seq, (emits a seq (ms.filterMap Begun.op)).filter (fun child => child.kind == .retransmissionTimeout) = [] := by
    intro seq
    refine List.filter_eq_nil_iff.mpr fun child inside => ?_
    obtain ⟨j, small, rfl⟩ := List.mem_mapIdx.mp inside
    simp [kind, begins.paced _ (List.getElem_mem small)]
  refine feedback_effect once armed host owner came feedback named here does (Eq.trans (congrArg _ keeps) others) (fun seq => ?_) called
  change Swap _ _ _ ((armedIn plan.rest.state.roce_selective c.senders.val).lookup flow) _
    ((emits a seq (plan.ops ++ ms.filterMap Begun.op)).filter _)
  rw [keeps, emits_append, List.filter_append, quiet, List.append_nil]
  exact own seq

end DispatchProof.HostArm
