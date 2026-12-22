import Proof.Dispatch.Releases
import Proof.Dispatch.StageFits
import Proof.Dispatch.HostAnswer
import Proof.Dispatch.TcpTimeoutArm
import Proof.Dispatch.SwitchPauseArm

/-! # The arrival of a stage message, as a case of `host_remote_arrival`

A stage message says that a stage of another host has finished. The stages of this host that
wait for its flow count the message, and those that now have all their inputs start
(`Openings`). `noticeReplies` is this step. `stage_notice` proves that the shipped handler
takes it, for a host whose stages have no TCP sender. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step of the protocol -/

/-- **The releases after the counters.** Without a cause no stage has moved, and none starts. -/
def Ensues (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (sel : Option roce_selective.HostSelectiveRoceState) (b : Board) (ms : List Begun) (c : Board) : Prop :=
  b.causes.causes.val = [] ∧ ms = [] ∧ c = b ∨ b.causes.causes.val ≠ [] ∧ Openings net node now sel b ms c

theorem Ensues.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c c' : Board}
    {ms ms' : List Begun} (one : Ensues net node now sel b ms c) (two : Ensues net node now sel b ms' c') :
    c' = c ∧ ms' = ms := by
  rcases one with ⟨_, rfl, rfl⟩ | ⟨some', one⟩ <;> rcases two with ⟨none', rfl, rfl⟩ | ⟨some2, two⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd ‹_› some2
  · exact absurd none' some'
  · exact one.once two

/-- **The stages that start in one event**, for the packets that they make. -/
theorem Ensues.begets {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Ensues net node now sel b ms c) (sound : Sound b) :
    ∀ p ∈ ms.filterMap Begun.packet, Begets b.senders.val b.stages.val p.kind p.flow := by
  rcases all with ⟨_, rfl, _⟩ | ⟨_, all⟩
  · simp
  · exact all.begets sound

/-- What a stage message of `size` bytes does to the counters of its host. -/
abbrev counted (rest : Kept) (slot : stage_index.HostStageSlot) (flow : event.FlowId) (size : U64) (node : event.NodeId) :=
  scalar.record_inbound_progress (lentSenders rest.state.generators) (lentStages rest.state.stages) slot.index flow
    (.Segment 0#u64 size size) node noCauses

/-- The private state of a host after the releases. -/
def Kept.after (rest : Kept) (slot : stage_index.HostStageSlot) (c : Board) : Kept :=
  { rest with
    state := { rest.state with generators := c.senders, stages := c.stages, next_payload_seq := c.next }
    index := some { slot with index := c.index } }

/-- **No TCP sender of the host belongs to a stage.** `Openings` has no start of a TCP sender. -/
def NoTcpStage (s : image.HostState) : Prop :=
  ∀ {p : Nat} {g : image.FlowGeneratorState} {r t}, s.generators.val[p]? = some g → s.stages.val[p]? = some (some r) → g.kind ≠ .Tcp t

/-- **What a stage message does to its host.** The stages that wait for its flow count it, and the
    stages that are ready start. Their new packets come later, with their timers. Nothing joins
    the queue. -/
def noticeReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet slot stages index causes c ms,
      Brings sent a packet ∧ packet.kind = .StageNotify ∧ NoTcpStage input.privateState.rest.state ∧ input.privateState.rest.index = some slot ∧
      counted input.privateState.rest slot packet.flow packet.size_bytes a.target =
        ok (.Ok (), lentSenders input.privateState.rest.state.generators, stages, index, causes) ∧
      Ensues input.privateState.rest.net a.target a.key.time_ns input.privateState.rest.state.roce_selective
        ⟨input.privateState.rest.state.generators, keptStages stages, input.privateState.rest.state.next_payload_seq, index, causes⟩
        ms c ∧
      plan = { rest := input.privateState.rest.after slot c
               wake := input.privateState.wake, waiting := input.privateState.waiting
               join := ⟨false, [], (ms.filterMap Begun.packet).map (·.id.val), [], input.serviceQueue⟩
               ops := ms.filterMap Begun.op } ∧
      timer = none

/-- **State and event fix the step.** -/
theorem notice_once {sent : Sent} {k input a plan plan' timer timer'} (one : noticeReplies sent k input a plan timer)
    (two : noticeReplies sent k input a plan' timer') : plan' = plan ∧ timer' = timer := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, i, stages, index, causes, c, ms, brings, _, _, slot, counts, follows, rfl, rfl⟩ := one
  obtain ⟨p', i', stages', index', causes', c', ms', brings', _, _, slot', counts', follows', rfl, rfl⟩ := two
  obtain rfl : p' = p := brings'.once brings
  obtain rfl : i' = i := Option.some.inj (slot'.symm.trans slot)
  have eq := same (counts.symm.trans counts')
  cases eq
  obtain ⟨rfl, rfl⟩ := follows.once follows'
  exact ⟨rfl, rfl⟩

/-! ## The shipped code -/

/-- The work of a stage message after its counters: the stages that it may start. -/
abbrev workOf (node : image.NodeDescriptor) (a : Raw) (causes : scalar.PendingCauses) (blank : Children) :
    scalar.stage.Work := { node := node, parent := a, causes := causes, children := blank }

/-- **What a successful `host_notify_arrival` did.** `c` is the host after the releases, `ms` are the
    starts, and `z` is the store after the end of the message. -/
structure Told (x y z : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (s : image.HostState) (i : stage_index.HostStageSlot) (stages : stage_index.ProbedTable (Option image.CollectiveStage))
    (index : stage_index.HostStageIndex) (causes : scalar.PendingCauses) (c : Board) (ms : List Begun) (last : U64)
    (blank out : Children) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  counts : scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
    (.Segment 0#u64 packet.size_bytes packet.size_bytes) node.id noCauses =
      ok (.Ok (), lentSenders s.generators, stages, index, causes)
  follows : Ensues x.image node.id a.key.time_ns s.roce_selective
    ⟨s.generators, keptStages stages, s.next_payload_seq, index, causes⟩ ms c
  keeps : Keeps' s.roce_selective (boardOf s i noCauses) c
  begins : AllBegin x.image node.id s.generators.val s.next_payload_seq ms c.next
  begets : ∀ p ∈ ms.filterMap Begun.packet, Begets s.generators.val s.stages.val p.kind p.flow
  row : Rewritten x y node.state_slot.val (c.host s last) { i with index := c.index }
  ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets z)
  stored : Holds' z y a (ms.filterMap Begun.packet)
  writes : Writes a s.next_origin_seq last blank out (ms.filterMap Begun.op)

/-- **`host_notify_arrival`, from its success**: the counters, the end of the message and the releases. -/
theorem told {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {blank out : Children} (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (owner : node.id = a.target)
    (sound : ∀ {s i}, (states x.hosts)[node.state_slot.val]? = some s → (indices x.hosts)[node.state_slot.val]? = some i →
      Sound (boardOf s i noCauses))
    (run : scalar.host.TransitionState.host_notify_arrival SPRAY x node a packet blank = ok (.Ok (), y, out)) :
    ∃ z s i stages index causes c ms last, Told x y z node a packet s i stages index causes c ms last blank out := by
  unfold scalar.host.TransitionState.host_notify_arrival at run
  obtain ⟨causes0, first, run1⟩ := bound run
  clear run
  obtain ⟨⟨r, back⟩, lend, run2⟩ := bound run1
  clear run1
  cases r with
  | Err e => cases same run2
  | Ok p =>
  obtain ⟨v, index0⟩ := p
  obtain ⟨s, i, host, slot, rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  try simp only [uncurry] at run2
  obtain ⟨ip, segment, run3⟩ := bound run2
  clear run2
  cases same segment
  obtain ⟨⟨r1, gens1, stages, index, causes⟩, counts, run4⟩ := bound run3
  clear run3
  cases r1 with
  | Err e => simp at run4
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run4
  obtain ⟨rfl, moved, table, keys⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) counts
  obtain ⟨hs, eq, own, slots, form⟩ := put v.generators stages v.next_payload_seq v.next_origin_seq index
  have eq' : back (.Ok ({ v with generators := v.generators, stages := stages }, index)) = { x with hosts := hs } := eq
  rw [eq'] at run4
  obtain ⟨⟨r2, x1⟩, mark, run5⟩ := bound run4
  clear run4
  cases r2 with
  | Err e => simp at run5
  | Ok _ =>
  have mark' : scalar.TransitionState.mark_terminal_mode false { x with hosts := hs } a.payload = ok (.Ok (), x1) := by
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  obtain ⟨⟨ps, rfl⟩, store1, ends⟩ := SourceTick.retired (x := { x with hosts := hs }) store mark'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run5
  have begun : causes0 = noCauses := by
    have made : scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok noCauses := by
      simp [scalar.PendingCauses.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
        core.default.DefaultBool.default, noCauses]
    exact (same (made.symm.trans first)).symm
  subst begun
  let s1 : image.HostState := { s with stages := keptStages stages }
  let i1 : stage_index.HostStageSlot := { i with index := index }
  have counts' : scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
      (.Segment 0#u64 packet.size_bytes packet.size_bytes) node.id noCauses =
        ok (.Ok (), lentSenders s.generators, stages, index, causes) := by rw [← gens, ← vstages]; exact counts
  -- The counters keep what the run says of the host.
  have K : Keeps' s.roce_selective (boardOf s i noCauses) (boardOf s1 i1 causes) :=
    { rests := fun _ g at' idle => ⟨g, at', rfl, idle⟩
      counted := id
      fixed := rfl
      planned := by have := moved.same; rw [vstages] at this; exact this
      unreleased := fun old j g t k at' stage off is => by
        obtain ⟨t0, was, eq⟩ := moved.live j t stage
        rw [vstages] at was
        exact old j g t0 k at' was (eq.trans off) is
      table := table
      indexed := fun _ => counted_indexed counts'
      timers := rfl
      heard := counted_heard counts' }
  have sound1 : Sound (boardOf s1 i1 causes) := (sound host slot).kept K (keys keyed_none)
  let z : Rust := { x with hosts := hs, packets := ps }
  have R1 : Rewritten x z node.state_slot.val s1 i1 :=
    ⟨by rw [gens, payload, seq] at own; exact own, slots, form, hs, ps, _, _, rfl⟩
  obtain ⟨host1, slot1⟩ := R1.here host slot
  unfold scalar.host.TransitionState.activate_causes at run5
  obtain ⟨b, empty, run6⟩ := bound run5
  clear run5
  split at run6
  · rename_i yes
    cases same run6
    have none' : causes.causes.val = [] := by
      unfold scalar.PendingCauses.is_empty alloc.vec.Vec.is_empty at empty
      have := same empty
      simp_all
    exact ⟨z, s, i, stages, index, causes, boardOf s1 i1 causes, [], s.next_origin_seq,
      ⟨host, slot, counts', .inl ⟨none', rfl, rfl⟩, K, .nil, by simp, R1, ends,
        ⟨store1, by simp, fun _ _ => rfl, by simp⟩, [], .nil _ _, by simp [emits], rfl⟩⟩
  · rename_i no
    have some' : causes.causes.val ≠ [] := by
      unfold scalar.PendingCauses.is_empty alloc.vec.Vec.is_empty at empty
      have := same empty
      intro nil
      simp_all
    unfold scalar.host.TransitionState.activate_ready_collectives at run6
    simp only [core.mem.replace, uncurry] at run6
    obtain ⟨⟨r3, y1, work1⟩, publish, run7⟩ := bound run6
    clear run6
    cases same run7
    unfold scalar.host.TransitionState.publish_progress at publish
    obtain ⟨⟨r4, x2, work2⟩, act, publish1⟩ := bound publish
    clear publish
    cases r4 with
    | Err e => simp at publish1
    | Ok ordinal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, core.mem.replace] at publish1
    obtain ⟨pc, _, publish2⟩ := bound publish1
    obtain ⟨probe, note, publish3⟩ := bound publish2
    clear publish1 publish2
    obtain ⟨traced, rfl⟩ := finish_traced (x := { x2 with stage_probe := probe }) publish3
    obtain ⟨c, ms, last, opens, _, R2, H, W⟩ := launched (work := workOf node a causes blank) (R1.whole whole) store1 owner host1 slot1 sound1 act
    obtain ⟨K2, _, begins⟩ := opens.kept sound1
    obtain ⟨host2, slot2⟩ := R2.here host1 slot1
    obtain ⟨R3, same3⟩ := (traced (R2.whole (R1.whole whole))).rewritten host2 slot2
    have R := (R1.trans R2).trans R3
    refine ⟨z, s, i, stages, index, causes, c, ms, last,
      ⟨host, slot, counts', .inr ⟨some', opens⟩, K.trans K2, begins, fun p inside =>
        (opens.begets sound1 p inside).earlier K.rests K.fixed K.planned, R, ends, ?_, W⟩⟩
    have eq : packets y = packets x2 := by rw [packets, packets, same3]
    exact ⟨by rw [same3]; exact H.store, fun p mem => by rw [eq]; exact H.fresh p mem,
      fun id other => by rw [eq]; exact H.kept id other, H.distinct⟩

/-- **`host_remote_arrival` sends a stage message to its handler.** -/
theorem notify_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (notice : e.descriptor.kind = .StageNotify)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_notify_arrival SPRAY x node a e.descriptor blank = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [notice] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, notice] at run
    exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, notice] at run
    exact run

/-! ## The case -/

/-- The packet of the event is a stage message, and no TCP sender of the host has a stage. -/
def Notifies (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ (states x.hosts)[n.state_slot.val]? = some s ∧
    e.descriptor.kind = .StageNotify ∧ NoTcpStage s

/-- What the model reads of an event is in its proposal. -/
private def bringsProposed (later : List Nat) (q : event.NodeId × event.EventKind × event.PayloadId × U64 × Bool) : Option Nat :=
  match q.2.1 with
  | .PacketArrival => some q.2.2.1.val
  | .PacingTimer => if q.2.2.1.val ∈ later then some q.2.2.1.val else none
  | _ => none

/-- **The run-level half of a call that takes a packet, keeps the queue and starts stages.**
    `T` is what the shipped code did, and `does` is the step of the protocol. `starts` says that the
    data and the messages of a flow start at the host with its sender. -/
theorem launching {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (listed : Listed image fix.identity) (tokens : Tokens image net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x y z : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {packet : RustTime.image.PacketDescriptor} {s : RustTime.image.HostState}
    {i : stage_index.HostStageSlot} {stages index causes} {c : Board} {ms : List Begun} {last : U64}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (role : handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, children))
    (T : Told x y z n a packet s i stages index causes c ms last blank children) (empty : blank.val = [])
    (silent : (image.packetIdentity a.payload.val).kind ≠ .feedback)
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        { rest := R.rest.after i c, wake := R.wake
          waiting := R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen
          join := ⟨false, [], (ms.filterMap Begun.packet).map (·.id.val), [], R.queue⟩, ops := ms.filterMap Begun.op } none) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x y (descriptor n) .HostRemoteArrival a
      children seq rows req r := by
  obtain ⟨_, range, real, fine, sound', on, ticking, issued, lining, there⟩ := sync.valid
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y before n
      .HostRemoteArrival a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have still := run.still there
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have timers : y.superseded_timers.val = x.superseded_timers.val ∧ y.tcp_sent_segments = x.tcp_sent_segments ∧
      y.image = x.image ∧ y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
      y.switch_pfc_orders = x.switch_pfc_orders ∧ y.local_node = x.local_node ∧ y.spray = x.spray ∧
      y.has_selective_roce = x.has_selective_roce := by
    obtain ⟨_, _, _, _, rfl⟩ := T.row.others; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨noTimer, ledger, sameNet, sw1, sw2, sw3, sameNode, spray, flag⟩ := timers
  have pending := fun {r : TransitionResult (family (Role Kept)) (descriptor n).kind}
      (same : r.supersededTimer = none) => run.released (r := r) there called
    (req := none) (by change y.superseded_timers.val = _; rw [noTimer]; exact sync.valid.1) (same ▸ trivial)
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RemoteArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have low : n.id.val < image.nodes.length := small _ mem
  -- What the starts made.
  let ps := ms.filterMap Begun.packet
  have issue := T.begins.minted
  have numbered : ∀ p ∈ ps, p.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧ p.id.val / image.nodes.length < c.next.val := by
    intro p inside
    obtain ⟨count, number, counts, id, above, below, _⟩ := issue.2 p inside
    have size : count.val = image.nodes.length := by
      rw [SwitchReady.nodes_val counts]
      exact (congrArg (fun m : RustTime.image.SimulationImage => m.nodes.val.length) still.image).trans nodes
    rw [made id, size, idOf_mod low, idOf_div low]
    exact ⟨congrArg _ own, above, below⟩
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  have senders : ∀ {f}, SendsIn s.generators.val f → TcpTimeout.sends s f = true := by
    rintro f ⟨g, inside, eq⟩
    exact List.any_eq_true.mpr ⟨g, inside, by simp [eq]⟩
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  let mark := some { i with index := c.index }
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
  let N := row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val (c.host s last)
  have old' : (hosts sentBits x)[n.state_slot.val]? = some R := by
    rw [hosts, List.getElem?_mapIdx, T.host]; rfl
  have state : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := state mid mem
    change (hosts sentBits x)[n.state_slot.val]?.map _ = _ at this
    rw [old'] at this
    exact (Option.some.inj this).symm
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [kindA]; rfl)
  have gone := PacketEnd.ended (e := project fix.marks a) real state on live.1 came T.ends
  let new := ps.map (·.id.val)
  have mine : ∀ {p}, p ∈ new ↔ ∃ q ∈ ps, q.id.val = p := List.mem_map
  -- A new packet has a new id. So it was not stored, and it is not the packet that ends.
  have unissued : ∀ p ∈ ps, ¬Below image (counters payloads) before p.id.val := by
    intro p inside below
    obtain ⟨home, above, _⟩ := numbered p inside
    have := below mid mem (show mid.id = _ from owner.trans home.symm)
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr above)
  have foreign : ∀ p ∈ ps, p.id.val ≠ a.payload.val := fun p inside eq =>
    unissued p inside (eq ▸ issued.flying _ live.1 came)
  have fresh : ∀ p ∈ ps, packets x p.id.val = none := fun p inside =>
    (drop_other T.ends (foreign p inside)).symm.trans (T.stored.fresh p inside).1
  have entry : ∀ p ∈ ps, packets y p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩ :=
    fun p inside => (T.stored.fresh p inside).2
  -- An older packet has the entry that the end of the message left.
  have stay : ∀ p, p ∉ new → packets y p = packets z p := fun p other =>
    T.stored.kept p fun q inside eq => other (mine.mpr ⟨q, inside, eq⟩)
  have waits : ∀ p ∈ R.queue, p ∉ new ∧ (packets y p).map resident = (packets x p).map resident := by
    intro p inside
    have wired : p ∈ (before.localState mid).wireCopies := by rw [here]; exact List.mem_append_left _ inside
    have older : p ∉ new := fun isNew => by
      obtain ⟨q, is, rfl⟩ := mine.mp isNew
      exact unissued q is (issued.held mid mem _ wired)
    refine ⟨older, ?_⟩
    rw [stay p older]
    exact (gone.moved p).resolve_right fun away => away mid mem wired
  -- The identity that the run fixed for a new packet.
  have identity : ∀ p ∈ ps, fix.identity p.id.val = some (factsOf p) := fun p inside =>
    have now : (reads (H := Kept) SPRAY net fits payloads).identity y p.id.val = some (factsOf p) := by
      change (packets y p.id.val).map _ = _; rw [entry p inside]; rfl
    run.made there called _ _ now (unissued p inside) (sized _ (start_fits timers still T.host (T.begets p inside)))
  have deferred : ∀ p ∈ ps, Deferred (kindOf p.kind) := by
    intro p inside
    obtain ⟨_, _, _, _, _, _, which, _⟩ := issue.2 p inside
    rcases which with k | k <;> rw [k]
    · exact .inl rfl
    · exact .inr rfl
  have timed : ∀ p ∈ ps, Deferred (image.packetIdentity p.id.val).kind := fun p inside => by
    rw [listed.packet (identity p inside)]; exact deferred p inside
  have bare : ∀ t, TokenIn s.generators.val t → (image.packetIdentity t.val).kind = .rocePacingTimer := by
    rintro t ⟨g, inside, is⟩
    exact tokens.here still (List.mem_of_getElem? T.host) inside is
  -- The rows.
  obtain ⟨rows, batch, wires, parts⟩ := T.writes
  obtain ⟨brings, each⟩ := T.begins.events (fun t => t.val ∈ new) (fun p inside => mine.mpr ⟨p, inside, rfl⟩)
    fun t own inside => by
      obtain ⟨p, isNew, eq⟩ := mine.mp inside
      exact not_deferred (bare t own) (eq ▸ timed p isNew)
  have shape : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .PacingTimer ∧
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
  have count : last.val = s.next_origin_seq.val + (ms.filterMap Begun.op).length := by
    have one := (EventProof.batch_result batch).2.1
    have two := congrArg List.length parts
    simp only [List.length_map] at two
    omega
  have queue : N.queue = R.queue := rfl
  let plan : Plan Kept :=
    { rest := N.rest, wake := R.wake, waiting := R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen
      join := ⟨false, [], new, [], R.queue⟩, ops := ms.filterMap Begun.op }
  have onlyLater : ∀ p, p ∈ plan.join.fresh ++ plan.join.later ↔ p ∈ new := by simp [plan]
  have E : Seats sentBits x y n.state_slot.val R N plan.join (fix.marks a) s.next_origin_seq plan.ops.length :=
    { old := old'
      own := hosts_put T.row.hosts (Prod.ext T.row.slots T.row.form) ledger sameNet
      switches := by
        change y.switch_states.val.mapIdx (SwitchArm.row sentBits y.switch_queue_bytes y.switch_pfc_orders
          y.image) = x.switch_states.val.mapIdx (SwitchArm.row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)
        rw [sw1, sw2, sw3, sameNet]
      same := by
        change N = { R with queue := R.queue, wake := R.wake, cursor := s.next_origin_seq.val + (ms.filterMap Begun.op).length, rest := N.rest }
        rw [← count]; rfl
      start := rfl
      whole := sameNode
      single := sw1 ▸ real.single
      store := T.stored.store
      net := sameNet
      absent := fun p inside => by
        obtain ⟨q, is, rfl⟩ := mine.mp ((onlyLater p).mp inside)
        exact fresh q is
      enter := fun p inside => by
        obtain ⟨q, is, rfl⟩ := mine.mp ((onlyLater p).mp inside)
        obtain ⟨_, _, _, _, _, _, _, unmarked, _⟩ := issue.2 q is
        exact ⟨_, entry q is, unmarked.trans (by simp [plan]), rfl⟩
      kept := fun p other e' now => by
        rw [stay p fun inside => other ((onlyLater p).mpr inside)] at now
        obtain ⟨e, was, same', _, transmitters, _⟩ := gone.kept p e' now
        exact ⟨e, was, same' ▸ .refl _, by rw [same'], transmitters⟩ }
  have apart : Apart sentBits image x y before plan.join :=
    { moved := fun p other => by
        change (packets y p).map resident = _ ∨ _
        rw [stay p fun inside => other ((onlyLater p).mpr inside)]
        exact gone.moved p
      ended := fun p e' other now done => by
        rw [stay p fun inside => other ((onlyLater p).mpr inside)] at now
        obtain ⟨e, was, _, _, _, final⟩ := gone.kept p e' now
        rcases final done with before' | rfl
        · exact .inl ⟨e, was, before'⟩
        · exact .inr ⟨fun waits => gone.away mid mem (by rw [here]; exact waits), gone.away⟩ }
  -- What the run says of the host.
  have slot' : (reindexed x.hosts n.state_slot.val mark)[n.state_slot.val]? = some { i with index := c.index } := by
    rw [reindexed_at, T.slot]; rfl
  have rest : N.rest = R.rest.after i c := by
    have flows : ∀ f, (c.senders.val.any fun g => decide (g.flow = f)) = s.generators.val.any fun g => decide (g.flow = f) := by
      have reads : ∀ (l : List RustTime.image.FlowGeneratorState) f, (l.any fun g => decide (g.flow = f)) =
          (l.map fixedOf).any fun q => decide (q.1 = f) := fun l f => by rw [List.any_map]; rfl
      intro f
      rw [reads, reads, show c.senders.val.map fixedOf = s.generators.val.map fixedOf from T.keeps.fixed]
    simp only [N, R, row, Board.host, flows, Kept.after, slot']
    rfl
  have renewed : Renewed R.rest N.rest :=
    { rests := T.keeps.rests
      counted := T.keeps.counted
      fixed := T.keeps.fixed
      records := rfl
      planned := T.keeps.planned
      unreleased := T.keeps.unreleased
      table := by
        simp only [othersOf, N, R, row, slot', T.slot, Option.map_some]
        exact congrArg some T.keeps.table
      indexed :=
        ⟨fun _ joins old v is => by
            have now : (othersOf N.rest).views = some c.index.stage_views := by
              simp only [othersOf, N, row, slot', Option.map_some]
            obtain rfl := Option.some.inj (now.symm.trans is)
            exact T.keeps.indexed joins (old _ (by simp only [othersOf, R, row, T.slot, Option.map_some]; rfl)),
          by
            simp only [othersOf, N, R, row, slot', T.slot, Option.map_some]
            exact congrArg some T.keeps.heard⟩
      received := fun all => all
      replies := rfl }
  refine E.answers (SPRAY := SPRAY) (net := net) (fits := fits) (rows := rows) (blank := blank) (req := none) (timer := none)
    (plan := plan) (last := last)
    apart (filled there) owned ids distinct run.quiet buf held rest' sync wf live mem owner
    (by rw [kindA]; rfl) (run.valid there _ live.1) kindA rfl ?soon (by simp [plan, Join.own]) ?grows
    (by simpa [plan] using T.stored.distinct) ?counted (by simp [plan]) ?brought ?own ?again ?starts (run.booked there)
    (run.carried there) empty batch wires ?does trivial
    (fun same' call => pending same' (data_effect silent same')) rfl rfl ?waiting (by simp [noTimer]) still (.of sameNet spray)
    (fun _ now => .inl (noted_same (.of sameNet spray) still.choosing now)) renewed flag T.row.form (ledger ▸ still.sent) ?shows ?fit ?laters (by simp [plan, Join.own])
    (fun m _ p => .inl (held_host T.host T.row.hosts sw1 fun _ _ => rfl)) next
  case soon => intro row inside is; rw [(shape row inside).2.2.1] at is; cases is
  case grows => exact issue.1
  case counted =>
    intro p inside
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyLater p).mp inside)
    exact ⟨(numbered q is).1.trans owner.symm, (numbered q is).2⟩
  case brought =>
    have one : ∀ l : List Recorded, l.filterMap plan.join.brings = (l.map proposed).filterMap (bringsProposed new) := by
      intro l; rw [List.filterMap_map]
      refine List.filterMap_congr fun r _ => ?_
      simp only [Join.brings, Function.comp, bringsProposed, proposed, plan]
      generalize r.event.kind = k
      cases k <;> rfl
    rw [one, parts, List.filterMap_map]
    refine (List.filterMap_congr fun o inside => ?_).trans brings
    simp only [Function.comp, bringsProposed, (each o inside).2.1, bringsOp]
  case own =>
    intro row inside
    obtain ⟨target, plain, timer, which⟩ := shape row inside
    refine ⟨target, plain, .inr (.inl ⟨timer, which.symm.imp_right fun isNew => ⟨?_, .inl isNew⟩⟩)⟩
    obtain ⟨q, is, eq⟩ := mine.mp isNew
    exact eq ▸ timed q is
  case again =>
    intro row inside _ _ booked _ same' _
    rcases (shape row inside).2.2.2 with isNew | free
    · obtain ⟨q, is, eq⟩ := mine.mp isNew
      exact absurd (eq.trans same') (foreign q is)
    · exact absurd booked.2 (not_deferred free)
  case starts =>
    intro p inside
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyLater p).mp inside)
    obtain ⟨_, _, _, _, _, _, _, _, sends⟩ := issue.2 q is
    exact starts there mem rfl T.host (identity q is) (deferred q is) (senders sends)
  case does =>
    rw [here]
    have : plan = { rest := R.rest.after i c, wake := R.wake
                    waiting := R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen
                    join := ⟨false, [], new, [], R.queue⟩, ops := ms.filterMap Begun.op } := by simp only [plan, rest]
    rw [this]; exact does
  case waiting => exact List.map_congr_left fun p inside => congrArg (Option.map Resident.seen) (waits p inside).2.symm
  case shows =>
    intro p other
    by_cases eq : p = a.payload.val
    · exact .inr (.inr (.inl ⟨came, eq.symm⟩))
    · refine .inl ?_
      unfold content
      rw [stay p fun inside => other ((onlyLater p).mpr inside), drop_other T.ends eq]
  case laters =>
    intro r _ _ inside e' stored'
    obtain ⟨q, is, eq⟩ := mine.mp (show r.event.payload.val ∈ new from inside)
    obtain ⟨_, _, _, _, _, _, which, _⟩ := issue.2 q is
    rw [← eq] at stored'
    obtain rfl := Option.some.inj ((T.stored.fresh q is).2.symm.trans stored')
    exact which
  case fit =>
    intro p inside e at'
    obtain ⟨q, is, rfl⟩ := mine.mp ((onlyLater p).mp inside)
    obtain rfl := Option.some.inj ((entry q is).symm.trans at')
    exact sized _ (start_fits timers still T.host (T.begets q is))

/-- **A stage message** is the step `noticeReplies`, on the shipped `host_remote_arrival`, in every
    run, at a host whose stages have no TCP sender. `replies` is the step of the whole arm. -/
theorem stage_notice {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (listed : Listed image fix.identity) (tokens : Tokens image net) (lone : OneSender net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (includes : ∀ {input a plan timer}, noticeReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Notifies := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have still := run.still there
  obtain ⟨blank, empty, ran'⟩ := routes ran
  obtain ⟨e, s0, stored, here, notice, plain⟩ := case
  have kindA := arrives role
  obtain ⟨z, s, i, stages, index, causes, c, ms, last, T⟩ := told real.whole real.store own (fun {s i} host index =>
    { keyed := keyed_none
      finds := fun is => at_host still.finds host (by rw [index]; exact is)
      sole := fun one two flow => (lone.still still host host one two flow).2
      plain := by obtain rfl := Option.some.inj (here.symm.trans host); exact plain }) (notify_routed real.store stored notice ran')
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  refine launching owned ids distinct nodes small listed tokens starts timers sized run filled buf held rest' sync wf live mem owner
    role ran T empty (by rw [listed.packet identity]; simp [factsOf, notice, kindOf]) (includes ?_)
  exact ⟨e.descriptor, i, stages, index, causes, c, ms, (brought run there live.1 kindA stored).1, notice,
    by obtain rfl := Option.some.inj (here.symm.trans T.host); exact plain, T.slot,
    own ▸ T.counts, by have := T.follows; rw [own] at this; exact this, rfl, rfl⟩

end DispatchProof.HostArm
