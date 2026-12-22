import Proof.Dispatch.StageLanding
import Proof.Dispatch.HostAnswer
import Proof.Dispatch.TcpTimeoutArm
import Proof.Dispatch.SwitchPauseArm

/-! # The arrival of a stage message, as a case of `host_remote_arrival`

A stage message says that a stage of another host has finished. The stages of this host that
wait for its flow count the message, and those that now have all their inputs start
(`Openings`). `noticeReplies` is this step. `stage_notice` proves that the shipped handler
takes it. With per-packet spraying the host has no TCP sender with a stage. -/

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

/-- What a stage message of `size` bytes does to the counters of its host. -/
abbrev counted (rest : Kept) (slot : stage_index.HostStageSlot) (flow : event.FlowId) (size : U64) (node : event.NodeId) :=
  scalar.record_inbound_progress (lentSenders rest.state.generators) (lentStages rest.state.stages) slot.index flow
    (.Segment 0#u64 size size) node noCauses

/-- **No TCP sender of the host belongs to a stage.** -/
def NoTcpStage (s : image.HostState) : Prop :=
  ∀ {p : Nat} {g : image.FlowGeneratorState} {r t}, s.generators.val[p]? = some g → s.stages.val[p]? = some (some r) → g.kind ≠ .Tcp t

/-- **What a stage message does to its host.** The stages that wait for its flow count it, and the
    stages that are ready start. The first packets of a stage come later, with their timers. The first
    window of a TCP sender joins the queue at once. -/
def noticeReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet slot stages index causes c ms,
      Brings sent a packet ∧ packet.kind = .StageNotify ∧ input.privateState.rest.index = some slot ∧
      counted input.privateState.rest slot packet.flow packet.size_bytes a.target =
        ok (.Ok (), lentSenders input.privateState.rest.state.generators, stages, index, causes) ∧
      Ensues input.privateState.rest.net a.target a.key.time_ns input.privateState.rest.state.roce_selective
        ⟨input.privateState.rest.state.generators, keptStages stages, input.privateState.rest.state.next_payload_seq, index, causes,
          portIn input⟩ ms c ∧
      plan = startsPlan input.privateState.rest slot [] [] ms c ∧
      timer = none

/-- **State and event fix the step.** -/
theorem notice_once {sent : Sent} {k input a plan plan' timer timer'} (one : noticeReplies sent k input a plan timer)
    (two : noticeReplies sent k input a plan' timer') : plan' = plan ∧ timer' = timer := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, i, stages, index, causes, c, ms, brings, _, slot, counts, follows, rfl, rfl⟩ := one
  obtain ⟨p', i', stages', index', causes', c', ms', brings', _, slot', counts', follows', rfl, rfl⟩ := two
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
    starts, and `q` is the new queue. -/
structure Told (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (s : image.HostState) (i : stage_index.HostStageSlot) (stages : stage_index.ProbedTable (Option image.CollectiveStage))
    (index : stage_index.HostStageIndex) (causes : scalar.PendingCauses) (c : Board) (ms : List Begun)
    (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) (last : U64) (blank out : Children) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  counts : scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
    (.Segment 0#u64 packet.size_bytes packet.size_bytes) node.id noCauses =
      ok (.Ok (), lentSenders s.generators, stages, index, causes)
  follows : Ensues x.image node.id a.key.time_ns s.roce_selective
    ⟨s.generators, keptStages stages, s.next_payload_seq, index, causes, TcpBurst.portOf (TcpTimeout.sends s) x s⟩ ms c
  keeps : Keeps' s.roce_selective (boardOf x s i noCauses) c
  begins : AllBegin x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next
  landed : Landed x y node.state_slot.val a s (c.host s q last) (ms.flatMap Begun.burst) (ms.filterMap Begun.packet)
    (some { i with index := c.index })
  port : c.port = TcpBurst.portOf (TcpTimeout.sends s) y (c.host s q last)
  notes : TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments
  quiet : NoTcpStage s → ms.flatMap Begun.burst = []
  writes : Writes a s.next_origin_seq last blank out (ms.flatMap Begun.ops)
  timers : y.superseded_timers = x.superseded_timers

/-- **`host_notify_arrival`, from its success**: the counters, the end of the message and the releases. -/
theorem told {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {blank out : Children} (owner : node.id = a.target)
    (supplied : ∀ {s i}, (states x.hosts)[node.state_slot.val]? = some s → (indices x.hosts)[node.state_slot.val]? = some i →
      Supplied x node.id s i noCauses ∧ (SPRAY = false ∨ NoTcpStage s))
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (seen : ∀ {s left}, (states x.hosts)[node.state_slot.val]? = some s → StoreSpec.drop (packets x) a.payload.val false = .ok left →
      ∀ o ∈ s.queue.contents, seesIn left o.val = seesIn (packets x) o.val)
    (run : scalar.host.TransitionState.host_notify_arrival SPRAY x node a packet blank = ok (.Ok (), y, out)) :
    ∃ s i stages index causes c ms q last, Told x y node a packet s i stages index causes c ms q last blank out := by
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
  let z : Rust := { x with hosts := hs, packets := ps }
  obtain ⟨start, lane⟩ := supplied host slot
  -- The packets that wait look the same without the message.
  have port1 : TcpBurst.portOf (TcpTimeout.sends s) z s1 = TcpBurst.portOf (TcpTimeout.sends s) x s := by
    have look : (s.queue.contents.map (·.val)).map (seesIn (packets z)) = (s.queue.contents.map (·.val)).map (seesIn (packets x)) := by
      refine List.map_congr_left fun o mem => ?_
      obtain ⟨o, waits, rfl⟩ := List.mem_map.mp mem
      exact seen host ends o waits
    unfold TcpBurst.portOf
    change (⟨(_, (s.queue.contents.map (·.val)).map (seesIn (packets z))), _, _, _, _⟩ : TcpBurst.Port) = _
    rw [look]
  -- The counters keep what the run says of the host.
  have K : Keeps' s.roce_selective (boardOf x s i noCauses) (boardOf z s1 i1 causes) :=
    { rests := fun _ g at' idle => ⟨g, at', rfl, idle⟩
      counted := id
      fixed := rfl
      planned := by have := moved.same; rw [vstages] at this; exact this
      unreleased := fun old j g t k at' stage off is => by
        obtain ⟨t0, was, eq⟩ := moved.live j t stage
        rw [vstages] at was
        exact old j g t0 k at' was (eq.trans off) is
      table := table
      indexed := fun _ => counted_indexed counts' }
  have R1 : Rewritten x z node.state_slot.val s1 i1 :=
    ⟨by rw [gens, payload, seq] at own; exact own, slots, form, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have supplied1 : Supplied z node.id s1 i1 causes := start.moved R1.moved store1 rfl K (keys keyed_none) start.sorted start.older
  -- What the message and the starts did together.
  have together : ∀ {y c ms q last}, Openings x.image node.id a.key.time_ns s.roce_selective (boardOf z s1 i1 causes) ms c →
      Rewritten z y node.state_slot.val (c.host s1 q last) { i1 with index := c.index } →
      c.port = TcpBurst.portOf (TcpTimeout.sends s1) y (c.host s1 q last) → Holds' z y a (ms.flatMap Begun.made) →
      TcpBurst.Notes s1.generators.val z.tcp_sent_segments y.tcp_sent_segments →
      Keeps' s.roce_selective (boardOf x s i noCauses) c ∧
        AllBegin x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next ∧
        Landed x y node.state_slot.val a s (c.host s q last) (ms.flatMap Begun.burst) (ms.filterMap Begun.packet)
          (some { i with index := c.index }) ∧ (NoTcpStage s → ms.flatMap Begun.burst = []) := by
    intro y c ms q last opens R2 port2 H N
    obtain ⟨K2, _, begins, _⟩ := opens.kept supplied1.sound start.low supplied1.counted supplied1.unreleased
    refine ⟨K.trans K2, begins, ?_, fun plain => (opens.bare (Board.Plain.kept (b := boardOf x s i noCauses)
      (fun _ _ _ _ one two => plain one two) K) supplied1.sound start.low supplied1.counted supplied1.unreleased).2.1⟩
    have := landed (z := z) (ps := []) host whole R1.moved ⟨rfl, rfl, rfl⟩ (Nat.le_refl _) rfl ends ⟨store1, by simp, fun _ _ => rfl, by simp⟩
      (fun _ => rfl) (by simp) (fun _ _ => rfl) rfl rfl opens begins R2 port2 H N
    simp only [List.nil_append] at this
    exact this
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
    -- Without a cause nothing starts.
    have whole1 := R1.whole whole
    obtain ⟨host1, slot1⟩ := R1.here host slot
    have L : Landed x z node.state_slot.val a s s1 [] [] (some i1) :=
      { host := host, hosts := R1.hosts, slots := Prod.ext R1.slots R1.form, switches := ⟨rfl, rfl, rfl⟩, whole := whole1, net := rfl
        aside := fun _ _ => rfl, flag := rfl, store := store1
        stock := ⟨_, ends, by simp, fun _ _ => rfl, fun _ => rfl⟩
        distinct := by simp, own := by simp, data := by simp, paths := .of rfl rfl, grows := Nat.le_refl _
        busy := rfl, departed := rfl, records := rfl }
    exact ⟨s, i, stages, index, causes, boardOf z s1 i1 causes, [], s.queue, s.next_origin_seq,
      { host, slot, counts := counts', follows := .inl ⟨none', rfl, by unfold boardOf; rw [show TcpTimeout.sends s1 = TcpTimeout.sends s from rfl, port1]⟩
        keeps := K, begins := .nil, landed := L, port := rfl, notes := .refl _ _, quiet := fun _ => rfl
        writes := ⟨[], .nil _ _, by simp [emits], rfl⟩, timers := rfl }⟩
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
    have lane1 : SPRAY = false ∨ (boardOf z s1 i1 causes).Plain := lane.imp id fun plain =>
      Board.Plain.kept (b := boardOf x s i noCauses) (fun _ _ _ _ one two => plain one two) K
    obtain ⟨c, ms, q, last, opens, _, R2, port2, H, W, N, _⟩ :=
      launched (work := workOf node a causes blank) supplied1 owner host1 slot1 lane1 act
    obtain ⟨host2, slot2⟩ := R2.here host1 slot1
    obtain ⟨R3, same3⟩ := (traced (R2.whole (R1.whole whole))).rewritten host2 slot2
    have R := R2.trans R3
    have port3 : c.port = TcpBurst.portOf (TcpTimeout.sends s1) y (c.host s1 q last) := port2.trans (same3.port rfl rfl rfl rfl).symm
    have eq : packets y = packets x2 := by rw [packets, packets, same3.1]
    have H3 : Holds' z y a (ms.flatMap Begun.made) :=
      ⟨by rw [same3.1]; exact H.store, fun p mem => by rw [eq]; exact H.fresh p mem,
        fun id other => by rw [eq]; exact H.kept id other, H.distinct⟩
    have N3 : TcpBurst.Notes s1.generators.val z.tcp_sent_segments y.tcp_sent_segments := by rw [same3.2]; exact N
    obtain ⟨keeps, begins, L, quiet⟩ := together opens R port3 H3 N3
    refine ⟨s, i, stages, index, causes, c, ms, q, last,
      { host, slot, counts := counts', follows := .inr ⟨some', ?_⟩, keeps, begins, landed := L, port := port3, notes := N3, quiet
        writes := W, timers := (R1.trans R).others.2.2.2.2.2.1 }⟩
    have := opens
    unfold boardOf at this
    rwa [show TcpTimeout.sends s1 = TcpTimeout.sends s from rfl, port1] at this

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

/-- The packet of the event is a stage message. With spraying, no TCP sender of the host has a stage. -/
def Notifies (SPRAY : Bool) (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ (states x.hosts)[n.state_slot.val]? = some s ∧
    e.descriptor.kind = .StageNotify ∧ (SPRAY = false ∨ NoTcpStage s)

/-- **The run-level half of a stage message.** `T` is what the shipped code did, and `does` is the step of the
    protocol. `starts` says that the packets of a flow start at the host with its sender. -/
theorem launching {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (listed : Listed image fix.identity) (tokens : Tokens image net) (lone : OneSender net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y s n .HostRemoteArrival a old out →
      ∀ p t, (reads (H := Kept) SPRAY net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter s p → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x y : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {packet : RustTime.image.PacketDescriptor} {s : RustTime.image.HostState}
    {i : stage_index.HostStageSlot} {stages index causes} {c : Board} {ms : List Begun}
    {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (role : handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, children))
    (T : Told x y n a packet s i stages index causes c ms q last blank children) (empty : blank.val = [])
    (lane : SPRAY = false ∨ ms.flatMap Begun.burst = [])
    (silent : (image.packetIdentity a.payload.val).kind ≠ .feedback)
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a (startsPlan R.rest i [] [] ms c) none) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x y (descriptor n) .HostRemoteArrival a
      children seq rows req r := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y before n
      .HostRemoteArrival a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have still := run.still there
  have hostKind : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have low : n.id.val < image.nodes.length := small _ mem
  have size : x.image.nodes.val.length = image.nodes.length :=
    (congrArg (fun m : RustTime.image.SimulationImage => m.nodes.val.length) still.image).trans nodes
  -- The numbers of the new packets.
  have issue := T.begins.minted
  have windows := T.begins.windows
  have minted : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet, p.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧ p.id.val / image.nodes.length < c.next.val := by
    intro p mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨numbered, _⟩ := windows p mem
      rw [size] at numbered
      exact ⟨numbered.1.trans owner, numbered.2⟩
    · obtain ⟨count, number, counts, id, above, below, _⟩ := issue.2 p mem
      rw [made id, nodes_total counts, size, idOf_mod low, idOf_div low]
      exact ⟨owner, above, below⟩
  have unissued : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet, ¬Below image (counters payloads) before p.id.val :=
    fun p inside => new_id mem hostKind sync T.host ((minted p inside).1.trans owner.symm) (minted p inside).2.1
  obtain ⟨_, _, enters, _⟩ := T.landed.stock
  have stored : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet,
      (reads (H := Kept) SPRAY net fits payloads).identity y p.id.val = some (factsOf p) := fun p inside => by
    change (packets y p.id.val).map _ = _; rw [(enters p inside).2]; rfl
  have timed : ∀ p ∈ ms.filterMap Begun.packet, Deferred (image.packetIdentity p.id.val).kind := fun p inside => by
    have inside := List.mem_append_right (ms.flatMap Begun.burst) inside
    rw [listed.packet (run.made there called _ _ (stored p inside) (unissued p inside))]
    exact (T.landed.own p inside).2.2
  obtain ⟨rings, brought⟩ := starts_ring (image := image) T.begins
    (fun t ⟨g, inside, is⟩ => tokens.here still (List.mem_of_getElem? T.host) inside is) timed
  have mark : (reindexed x.hosts n.state_slot.val (some { i with index := c.index }))[n.state_slot.val]? = some { i with index := c.index } := by
    rw [reindexed_at, T.slot]; rfl
  refine landing (SPRAY := SPRAY) (sentBits := sentBits) owned ids distinct starts
    (fun p inside => sized there called _ _ (stored p inside) (unissued p inside)) lane run filled buf held rest' sync wf live mem owner rfl role ran
    (req := none) (timer := none) T.landed empty T.writes rfl rings brought ?_ ?_ ?_ trivial (by simp [T.timers]) (fun same' _ => data_effect silent same')
    minted ?_
  · intro j h other host g inside g' inside' flow
    obtain ⟨p, atP⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨q, atQ⟩ := List.mem_iff_getElem?.mp inside'
    exact other (lone.still still host T.host atP atQ flow).1
  · exact
      { rests := T.keeps.rests
        counted := T.keeps.counted
        fixed := T.keeps.fixed
        records := rfl
        planned := T.keeps.planned
        unreleased := T.keeps.unreleased
        table := by
          simp only [othersOf, row, mark, T.slot, Option.map_some]
          exact congrArg some T.keeps.table
        indexed := fun v joins old v' is => by
          have now : some c.index.stage_views = some v' := by rw [← is]; simp only [othersOf, row, mark, Option.map_some]
          obtain rfl := Option.some.inj now
          exact T.keeps.indexed joins (old i.index.stage_views (by simp only [othersOf, row, T.slot, Option.map_some]))
        received := fun all => all
        replies := rfl }
  · exact T.notes.segments still lone.single T.host
  · intro R N l records
    have rests : N.rest = R.rest.after i c := after_starts mark T.keeps.fixed T.port records
    have line : l = c.port.queue := by
      have start : l = HostArm.line a.key.time_ns (portIn (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R)).queue
          (ms.flatMap Begun.burst) := rfl
      rw [start, show portIn _ = _ from port_in]
      rcases T.follows with ⟨_, rfl, rfl⟩ | ⟨_, opens⟩
      · rfl
      · exact opens.queued.1.symm
    have wake : N.wake = c.port.wake := by rw [T.port]; rfl
    have plan : ({ rest := N.rest, wake := N.wake, waiting := l.2
                   join := ⟨false, (ms.flatMap Begun.burst).map (·.id.val), (ms.filterMap Begun.packet).map (·.id.val), [], l.1⟩
                   ops := ms.flatMap Begun.ops } : Plan Kept) = startsPlan R.rest i [] [] ms c := by
      rw [rests, wake, line]; rfl
    exact Eq.mpr (congrArg (fun plan => replies .host _ a plan _) plan) does

/-- **A stage message** is the step `noticeReplies`, on the shipped `host_remote_arrival`, in every
    run. `replies` is the step of the whole arm. -/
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
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y s n .HostRemoteArrival a old out →
      ∀ p t, (reads (H := Kept) SPRAY net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter s p → fits t)
    (includes : ∀ {input a plan timer}, noticeReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival (Notifies SPRAY) := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have still := run.still there
  obtain ⟨blank, empty, ran'⟩ := routes ran
  obtain ⟨e, s0, stored, here, notice, plain⟩ := case
  have kindA := arrives role
  have hostKind : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  obtain ⟨s, i, stages, index, causes, c, ms, q, last, T⟩ := told own (fun {s i} host index =>
    ⟨supplied_start mem hostKind nodes small lone sync still host index,
      by obtain rfl := Option.some.inj (here.symm.trans host); exact plain⟩) real.whole real.store
    (fun host ends => waits_seen mem hostKind sync host live.1 kindA ends) (notify_routed real.store stored notice ran')
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have quiet : SPRAY = false ∨ ms.flatMap Begun.burst = [] := plain.imp id fun plain => T.quiet (by
    obtain rfl := Option.some.inj (here.symm.trans T.host); exact plain)
  refine launching owned ids distinct nodes small listed tokens lone starts sized run filled buf held rest' sync wf live mem owner
    role ran T empty quiet (by rw [listed.packet identity]; simp [factsOf, notice, kindOf]) (includes ?_)
  exact ⟨e.descriptor, i, stages, index, causes, c, ms, (brought run there live.1 kindA stored).1, notice, T.slot,
    own ▸ T.counts, by rw [port_in]; have := T.follows; rw [own] at this; exact this, rfl, rfl⟩

end DispatchProof.HostArm
