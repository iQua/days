import Proof.Dispatch.OnSpec.StageHost
import Proof.Dispatch.OnSpec.TcpReceiver
import Proof.Dispatch.OnSpec.RoceReceiver
import Proof.Dispatch.OnSpec.TcpAck
import Proof.Dispatch.Paces
import Proof.Stage.Expiry

/-! # The rows of a run with stages that count or start a stage

Five kinds of step change the stages of a host: a message of another stage arrives (`StageNotice`), a timer of a stage is due
(`StageTimer`), TCP or RoCE data arrives (`StagedSegment`, `StagedRoce`), and the last byte of a TCP stage is acknowledged
(`StagedAck`). Each row has the step of the protocol, which is the same as without stages, and then `Feeds`: the stages that list the
flow count, and all that are ready start. `Feeds` fixes the senders, the stages, the packet counter, the queue, the waiting packets, the wake-up, the
count of sent packets and the ledger of TCP segments after the starts (`Tables`), up to a ready stage that did not start before (see `Feeds`). Only `c.index` is free in these rows. It is the look-up table of the stages, which is not a part of the protocol: in
each state of a run it agrees with the stages of the host (`Still.indexed`). The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}

/-- The sending side of the host and its tables, as an event finds them. -/
def tables (input : RoleState Rows .host) : Tables :=
  let k := input.privateState.rest
  ⟨k.state.generators.val, k.state.stages.val, k.state.next_payload_seq, portIn input⟩

/-- **A message of a stage arrives.** Its bytes count at each stage of the host that lists its flow (`StageSpec.arrival`). -/
def StageNotice (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (packet : image.PacketDescriptor) (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun),
    Brings content a packet ∧ packet.kind = .StageNotify ∧ k.index = some i ∧
    Feeds net a.target a.key.time_ns k.state.roce_selective (·.inbound) packet.flow (StageSpec.arrival packet.size_bytes.val) (tables input) ms (tablesOf c) ∧
    Follows input a mark seq (startsPlan k i [] [] ms c) res

/-- **Each message of a stage is a step of the specification.** -/
theorem stage_notice (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (old : HostStands net input.privateState.rest)
    (does : noticeReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) : StageNotice net content a mark seq input res := by
  obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, rfl⟩ := does
  have H := now.hosted one joined has (portIn input)
  rw [now.occurs.image] at starts
  exact ⟨packet, i, c, ms, brings, kind, has, Arrived.feeds H old.senders rfl ⟨stages, index, causes, counts, starts⟩, follows⟩

/-! ## The timer of a stage -/

/-- **The timer of a stage is due** (`StageSpec.expire`). `s` is the stage of the sender `g`, `origin` the time at which the timer
    started, `g'` the sender afterwards, and `op` the event that takes a message to its target. -/
inductive Expires (net : image.SimulationImage) (a : Raw) (g : image.FlowGeneratorState) (s : Option image.CollectiveStage) :
    image.FlowGeneratorState → Option scalar.ChildEmission → Prop
  /-- A compute interval ends. It sends nothing. -/
  | compute {r : image.CollectiveStage} {t : image.ComputeStage} {origin : Nat} (own : s = some r) (role : r.role = .Compute t)
      (fires : StageProof.Fires g.next_emission a) (due : a.key.time_ns.val = origin + t.duration_ns.val)
      (sends : (StageSpec.expire (.compute t.duration_ns.val) origin 0 a.payload.val).requests = []) :
      Expires net a g s { g with next_emission := StageProof.finished g.next_emission } none
  /-- The lead of a message ends. The message arrives at the target of its flow after its way. -/
  | message {t : image.ConstantGenerator} {f : image.FlowDescriptor} {origin : Nat} {way : U64} (kind : g.kind = .Constant t)
      (fires : StageProof.Fires g.next_emission a) (due : a.key.time_ns.val = origin + t.interval_ns.val) (flow : flowOf net g.flow = some f)
      (sends : (StageSpec.expire (StageProof.timer (.Notify t)) origin f.target.val a.payload.val).requests =
        [.delivery f.target.val a.payload.val way.val]) :
      Expires net a g s (StageProof.sent g t) (some ⟨f.target, .RemoteArrival, a.payload, way⟩)

/-- **The step of the timer of a stage.** Its own flow ends, which counts at each stage of the host that lists it. -/
def StageTimer (net : image.SimulationImage) (timed : Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (u : Content) (i : stage_index.HostStageSlot) (position : Usize) (g g' : image.FlowGeneratorState) (op : Option scalar.ChildEmission)
    (c : Board) (ms : List Begun),
    timed a.payload.val = some u ∧ k.index = some i ∧ k.state.generators.val[position.val]? = some g ∧ g.flow = u.2.flow ∧
    Expires net a g (k.state.stages.val[position.val]?.join) g' op ∧
    Feeds net a.target a.key.time_ns k.state.roce_selective (·.local) g.flow .completed
      { tables input with senders := k.state.generators.val.set position.val g' } ms (tablesOf c) ∧
    Follows input a mark seq (tickPlan input a none ⟨(k.after i c).state, c.port.sent.entries, ms.flatMap Begun.burst,
      (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.flatMap Begun.ops⟩ (some { i with index := c.index })) res

private theorem fired {e e' : image.ScheduledEmission} {host : event.NodeId} {flow : event.FlowId} {o}
    (run : scalar.stage.finish e host flow a = ok (.Ok o, e')) : StageProof.Fires e a ∧ e' = StageProof.finished e := by
  have F := StageProof.finish_refines e host flow a
  by_cases due : StageProof.Fires e a
  · have := same (run.symm.trans (F.1 due)); simp only [Prod.mk.injEq] at this; exact ⟨due, this.2⟩
  · have := same (run.symm.trans (F.2 due)); simp at this

/-- **The two shipped ends of a timer** are the ones of the specification. -/
theorem expires {message : Bool} {g g' : image.FlowGeneratorState} {s : Option image.CollectiveStage} {signal : scalar.CompletionSignal}
    {way : U64} {op : Option scalar.ChildEmission} (ends : StageEnds message a.target a g.flow s g g' signal way)
    (leaves : MessageLeaves message net a g.flow way op) : Expires net a g s g' op := by
  cases message with
  | false =>
    obtain ⟨e, run, rfl, rfl⟩ := ends
    obtain rfl : op = none := leaves
    unfold scalar.stage.compute at run
    obtain ⟨⟨o, e1⟩, finish, run⟩ := bound run
    cases o with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, uncurry] at run
    | Ok o =>
    obtain ⟨due, rfl⟩ := fired finish
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    cases s with
    | none => simp at run
    | some r =>
    cases role : r.role with
    | Collective _ => simp [role] at run
    | Compute t =>
    have sub := U64.checked_sub_bv_spec a.key.time_ns t.duration_ns
    simp only [role, lift, bind_ok] at run
    cases early : U64.checked_sub a.key.time_ns t.duration_ns with
    | none => rw [early] at run; simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some origin =>
    rw [early] at run sub
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    have eq := same run
    simp only [Prod.mk.injEq] at eq
    rw [← eq.2]
    exact .compute (origin := origin.val) rfl role due (by omega) rfl
  | true =>
    have run : scalar.stage.notify a.target g.flow a g = ok (.Ok (signal, way), g') := ends
    obtain ⟨f, child, look, deliver, rfl⟩ := leaves
    unfold scalar.stage.notify at run
    cases kind : g.kind with
    | Constant t =>
      rw [kind] at run
      obtain ⟨⟨o, e1⟩, finish, run⟩ := bound run
      cases o with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, uncurry] at run
      | Ok o =>
      obtain ⟨due, rfl⟩ := fired finish
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      obtain ⟨origin, sub, run⟩ := bound run
      have sub : a.key.time_ns.val = origin.val + t.interval_ns.val := by
        have := UScalar.sub_equiv a.key.time_ns t.interval_ns
        rw [sub] at this
        exact this.2.1
      have eq := same run
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨⟨_, rfl⟩, rfl⟩ := eq
      obtain ⟨target, remote, payload, time⟩ := message_leaves deliver
      obtain ⟨_, _, _, at'⟩ := child
      simp only at target remote payload time
      subst target remote payload
      have E : Expires net a g s (StageProof.sent g t) (some ⟨f.target, .RemoteArrival, a.payload, at'⟩) := .message kind due sub look ?_
      · simpa only [StageProof.sent, kind] using E
      simp only [StageSpec.expire, StageProof.timer, StageSpec.Timer.isNotify, StageSpec.Timer.duration, ite_true, time, sub, Nat.add_assoc]
    | _ => rw [kind] at run; simp at run

/-- A sender with a constant rate has no counters, and the end of its timer keeps its flow. -/
theorem Expires.kept {g g' : image.FlowGeneratorState} {s : Option image.CollectiveStage} {op : Option scalar.ChildEmission}
    (E : Expires net a g s g' op) (constant : ∃ c, g.kind = .Constant c) (sel) : fixedOf g' = fixedOf g ∧ Counted sel g' := by
  obtain ⟨c, kind⟩ := constant
  cases E with
  | compute => exact ⟨rfl, by simp [Counted, kind]⟩
  | message kind' => exact ⟨by simp [StageProof.sent, fixedOf, kind], by simp [StageProof.sent, Counted, kind]⟩

/-- The fixed part of a sender has its transport. -/
theorem QueuePair.fixed {g g' : image.FlowGeneratorState} (same : fixedOf g' = fixedOf g) : QueuePair g' ↔ QueuePair g := by
  unfold fixedOf at same
  cases new : g'.kind <;> cases old : g.kind <;> simp_all [QueuePair]

theorem OccursAt.before {k : HostArm.Kept} {s₀ : image.HostState} {i : Nat} (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) {g : image.FlowGeneratorState}
    (at' : k.state.generators.val[i]? = some g) : ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ g₀.flow = g.flow ∧ (QueuePair g₀ ↔ QueuePair g) := by
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at same
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨g₀, at₀, congrArg Prod.fst eq, QueuePair.fixed eq⟩

theorem OccursAt.after {k : HostArm.Kept} {s₀ : image.HostState} {i : Nat} (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) {g₀ : image.FlowGeneratorState}
    (at₀ : s₀.generators.val[i]? = some g₀) : ∃ g, k.state.generators.val[i]? = some g ∧ g.flow = g₀.flow ∧ (QueuePair g ↔ QueuePair g₀) := by
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at₀, Option.map_some] at same
  obtain ⟨g, at', eq⟩ := Option.map_eq_some_iff.mp same
  exact ⟨g, at', congrArg Prod.fst eq, QueuePair.fixed eq⟩

/-- Each sender of the flow at the host belongs to a stage. -/
def Gated (k : HostArm.Kept) (flow : event.FlowId) : Prop := ∀ {i : Nat} {g}, k.state.generators.val[i]? = some g → g.flow = flow →
  ¬Ungated k.state.stages.val i

/-- A place has a stage now if it has one in the image. -/
theorem planned_gate {l l' : Records} (same' : HostArm.planned l' = HostArm.planned l) {i : Nat} (free : Ungated l i) : Ungated l' i := by
  intro w is
  obtain ⟨w₀, was, _⟩ := planned_back same' is
  exact free w₀ was

theorem OccursAt.planned {k : HostArm.Kept} {s₀ : image.HostState} (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) :
    HostArm.planned k.state.stages.val = HostArm.planned s₀.stages.val := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  obtain ⟨h0, first', _, plan⟩ := still.host_at host
  cases first.symm.trans first'
  rw [state]; exact plan.symm

/-- The image names a stage for the flow (`Edges.Noticed`), so the sender of the flow belongs to one. -/
theorem OccursAt.gated {k : HostArm.Kept} (now : OccursAt net slot k) (one : OneSender net) {flow : event.FlowId} (known : Edges.Noticed net flow) :
    Gated k flow := by
  intro i g at' own free
  obtain ⟨h, inS, j, g₁, w, _, there, stage, _, flow'⟩ := known
  obtain ⟨slot', host⟩ := List.mem_iff_getElem?.mp inS
  obtain ⟨s₀, first⟩ := now.host
  obtain ⟨g₀, at₀, same', _⟩ := now.before first at'
  obtain ⟨rfl, rfl⟩ := one first host at₀ there (same'.trans (own.trans flow'.symm))
  cases first.symm.trans host
  exact planned_gate (now.planned first).symm free w stage

/-- **What the run says of the packet of a pacing timer**: a message inside a server is for a flow of a stage. -/
def Announced (net : image.SimulationImage) (image : SimulationImage Rows) (timed : Nat → Option Content) (a : Raw) : Prop :=
  Deferred (image.packetIdentity a.payload.val).kind → ∀ u, timed a.payload.val = some u → u.2.kind = .StageNotify → Edges.Noticed net u.2.flow

/-- What a tick of a stage does: the timer ends, its flow counts, and the ready stages start. `constant` says that a compute stage has
    a sender with a constant rate. -/
theorem timer_feeds {message : Bool} {flow : event.FlowId} {b : Born} {mark : Option stage_index.HostStageSlot}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (staffed : Staffed net)
    (old : HostStands net input.privateState.rest) (gate : message = true → Gated input.privateState.rest flow)
    (does : StageTicks message flow input.privateState.rest (portIn input) a b mark) :
    let k := input.privateState.rest
    ∃ (i : stage_index.HostStageSlot) (position : Usize) (g g' : image.FlowGeneratorState) (op : Option scalar.ChildEmission)
      (c : Board) (ms : List Begun), k.index = some i ∧ k.state.generators.val[position.val]? = some g ∧ g.flow = flow ∧
      (∃ c, g.kind = .Constant c) ∧ ¬Ungated k.state.stages.val position.val ∧ Expires net a g (k.state.stages.val[position.val]?.join) g' op ∧
      Feeds net a.target a.key.time_ns k.state.roce_selective (·.local) g.flow .completed
        { tables input with senders := k.state.generators.val.set position.val g' } ms (tablesOf c) ∧
      b = ⟨(k.after i c).state, c.port.sent.entries, ms.flatMap Begun.burst,
        (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.flatMap Begun.ops⟩ ∧ mark = some { i with index := c.index } := by
  obtain ⟨i, position, g, g', signal, way, stages, index, causes, op, c, ms, has, first, at', ends, run, leaves, starts, rfl, rfl⟩ := does
  have own := now.occurs.named has first at'
  rw [now.occurs.image] at starts leaves
  rw [← own] at ends leaves run
  have E := expires ends leaves
  have constant : (∃ c, g.kind = .Constant c) ∧ ¬Ungated input.privateState.rest.state.stages.val position.val := by
    cases message with
    | true =>
      refine ⟨?_, gate rfl at' own⟩
      unfold StageEnds scalar.stage.notify at ends
      cases is : g.kind <;> first | exact ⟨_, rfl⟩ | simp [is] at ends
    | false =>
      obtain ⟨r, d, is, role⟩ := ends.computes
      refine ⟨?_, fun free => free _ (Option.join_eq_some_iff.mp is)⟩
      obtain ⟨x, s, still, host, state, _⟩ := now
      rw [state] at at' is
      exact staffed.constant_here still (List.mem_of_getElem? host) at' (Option.join_eq_some_iff.mp is) role
  obtain ⟨constant, gated⟩ := constant
  obtain ⟨fixed, counted⟩ := E.kept constant input.privateState.rest.state.roce_selective
  have H := now.hosted one joined has (portIn input)
  have H1 : Hosted net
      { boardOn input.privateState.rest i (portIn input) with senders := input.privateState.rest.state.generators.set position g' } := by
    refine H.moved rfl rfl rfl ?_ fun h mem => ?_
    · change (input.privateState.rest.state.generators.set position g').val.map fixedOf = input.privateState.rest.state.generators.val.map fixedOf
      rw [alloc.vec.Vec.set_val_eq, List.map_set, fixed]
      refine List.ext_getElem? fun j => ?_
      by_cases eq : position.val = j
      · subst eq; obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'; simp [inside, value]
      · rw [List.getElem?_set_ne eq]
    · change h ∈ (input.privateState.rest.state.generators.set position g').val at mem
      rw [alloc.vec.Vec.set_val_eq] at mem
      rcases List.mem_or_eq_of_mem_set mem with was | rfl
      · exact (now.occurs.counted h was).windowed
      · exact counted.windowed
  obtain ⟨counts, H2, quiet⟩ := H1.completes rfl old.within run
  have ⟨c', kind'⟩ : ∃ c, g'.kind = .Constant c := by
    obtain ⟨c, kind⟩ := constant
    cases E with
    | compute => exact ⟨c, kind⟩
    | message kind' => exact ⟨_, by simp only [StageProof.sent]; exact kind⟩
  have stands := ((old.senders.constant at' kind' fun free => absurd free gated).counted counts).1
  rw [← alloc.vec.Vec.set_val_eq] at stands
  refine ⟨i, position, g, g', op, c, ms, has, at', own, constant, gated, E, ⟨stages.items.val, ?_, ?_⟩, rfl, rfl⟩
  · have := counts
    simpa [tables, boardOn] using this
  · have := starts.launching H2.sound H2.counted stands H2.indexed (moved := stages.items.val ≠ input.privateState.rest.state.stages.val) fun empty moved => moved (quiet empty)
    rw [show tablesOf _ = _ from rfl] at this
    exact alloc.vec.Vec.set_val_eq .. ▸ this

/-- **Each tick of a stage is a step of the specification.** -/
theorem stage_timer {message : Bool} {timed : Nat → Option Content} {u : Content} {b : Born} {index : Option stage_index.HostStageSlot}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (staffed : Staffed net)
    (old : HostStands net input.privateState.rest) (known : timed a.payload.val = some u)
    (gate : message = true → Gated input.privateState.rest u.2.flow)
    (does : StageTicks message u.2.flow input.privateState.rest (portIn input) a b index)
    (follows : Follows input a mark seq (tickPlan input a none b index) res) : StageTimer net timed a mark seq input res := by
  obtain ⟨i, position, g, g', op, c, ms, has, at', own, _, _, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old gate does
  exact ⟨u, i, position, g, g', op, c, ms, known, has, at', own, E, feeds, follows⟩

/-! ## Data for a stage -/

/-- A step that changes no sender and no stage leaves the tables sound. -/
theorem hosted_after {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (index : input.privateState.rest.index = some i)
    (senders : first.rest.state.generators = input.privateState.rest.state.generators)
    (stages : first.rest.state.stages = input.privateState.rest.state.stages) :
    Hosted net (boardAfter input first i) :=
  (now.hosted one joined index (portAfter input first)).moved stages rfl rfl (by unfold boardAfter boardOn; rw [senders])
    (by unfold boardAfter; rw [senders]; exact fun g mem => (now.occurs.counted g mem).windowed)

/-- **A segment at a TCP receiver, whose bytes may count for a stage.** The step of the receiver is the one of `TcpSegment`. The bytes
    that extend its prefix count at each stage of the host that lists the flow. -/
def StagedSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (flow : image.FlowDescriptor) (position : Usize)
    (r r' : image.TcpReceiverState) (id : event.PayloadId) (n advance : Nat) (total next sourced : U64) (i : stage_index.HostStageSlot)
    (c : Board) (ms : List Begun),
    let answer := acknowledgment flow.dctcp packet header.sent_time_ns r' id
    let first := answers input a position r' answer flow.dctcp total next sourced
    Brings content a packet ∧ packet.kind = .TcpData header ∧ scalar.image_flow net packet.flow = ok (.Ok flow) ∧
    st.tcp_receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ Transfer net packet.flow n ∧
    TcpProof.Host.Reception r r' header.sequence.val packet.size_bytes.val n advance ∧
    id.val = a.target.val + net.nodes.val.length * st.next_payload_seq.val ∧
    total.val = st.received_packets.val + 1 ∧ next.val = st.next_payload_seq.val + 1 ∧ sourced.val = st.sourced_packets.val + 1 ∧
    (let spec := TcpSpec.Dctcp.reply id.val r.ack_size_bytes.val r'.next_expected_sequence.val (TcpProof.Host.data packet header) packet.ecn_marked
     TcpProof.Host.replyOf answer = some spec.1 ∧ answer.ecn_marked = (flow.dctcp && spec.2)) ∧
    input.privateState.rest.index = some i ∧
    Feeds net a.target a.key.time_ns st.roce_selective (·.inbound) packet.flow (.delivered advance) (tablesOf (boardAfter input first i)) ms (tablesOf c) ∧
    Follows input a mark seq (withStarts first i c ms) res

/-- **Each TCP segment of a run with stages is a step of the specification.** -/
theorem staged_segment (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (told : Told net content a)
    (old : HostStands net input.privateState.rest)
    (all : Listens net input.privateState.rest.state.tcp_receivers)
    (does : tcpDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) : StagedSegment net content a mark seq input res := by
  obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
  obtain rfl : timer = none := by cases takes; rfl
  have index : input.privateState.rest.index = some i := by cases takes with | takes _ _ _ index => exact index
  obtain ⟨flow, brought, kind, route, position, r, r', id, n, ⟨named, transfer⟩, at', _, reception, label, _, reply, marked, _, _, total, next, sourced,
    counts, news, sources, rfl⟩ := takes.refines (Listens.ready now told all)
  rw [now.occurs.image] at route label arrived
  exact ⟨packet, header, flow, position, r, r', id, n, _, total, next, sourced, i, c, ms, brought, kind, route, at', named, transfer, reception, label,
    counts, news, sources, ⟨reply, marked⟩, index, arrived.feeds (hosted_after now one joined index rfl rfl) old.senders rfl, follows⟩

/-- **RoCE data at a Go-back-N receiver, whose bytes may count for a stage.** The step of the receiver is the one of `RoceData`. -/
def StagedRoce (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.RoceDataHeader) (rs : Slice image.RoceReceiverState) (position : Usize)
    (r r' : image.RoceReceiverState) (count total next sourced : U64) (idle : Bool) (arrival : scalar.qp.Arrival)
    (id : Option event.PayloadId) (out : Option (image.PacketDescriptor × Bool)) (ready wake : Bool) (first : Plan HostArm.Kept)
    (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun),
    ready = RoceProof.ready (RoceProof.action arrival.action).sendsFeedback idle input.privateState.wake ∧
    wake = (input.privateState.wake || ready) ∧
    Brings content a packet ∧ packet.kind = .RoceData header ∧ Unselective st.roce_selective packet.flow ∧ st.roce_receivers = some rs ∧
    rs.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (idle = true ↔ input.committedService = []) ∧
    RoceProof.Accepted r packet header a.key.time_ns arrival r' ∧
    RoceProof.answered a.target count a.key packet header r' arrival st.received_packets st.next_payload_seq st.sourced_packets
      idle input.privateState.wake id total next sourced ∧
    (∀ p, id = some p → ∃ reply, out = some (reply, ready) ∧
      RoceProof.Returned packet header (RoceProof.answerTo r' arrival packet.ecn_marked p) reply) ∧ (id = none → out = none) ∧
    first = settles input a { st with
      roce_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next, sourced_packets := sourced }
      wake out (ends := some .Delivered) ∧ input.privateState.rest.index = some i ∧
    Feeds net a.target a.key.time_ns st.roce_selective (·.inbound) packet.flow (.delivered arrival.advance.val) (tablesOf (boardAfter input first i)) ms
      (tablesOf c) ∧
    Follows input a mark seq (withStarts first i c ms) res

/-- **Each RoCE data packet at a Go-back-N receiver is a step of the specification**, with or without stages. -/
theorem staged_roce (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (old : HostStands net input.privateState.rest)
    (does : roceDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) : StagedRoce net content a mark seq input res := by
  obtain ⟨packet, header, rs, position, r, r', count, busy, arrival, answer, ready, record, total, next, sourced, wake, out, i, ms, c,
    first, brought, kind, unselective, table, finds, at', size, serves, arrive, respond, carries, index, rfl, arrived, rfl, rfl⟩ := does
  obtain ⟨spec, id, answered, rfl, rfl, rfl, reply⟩ := roce_data_spec kind arrive respond carries
  rw [now.occurs.image] at size arrived
  refine ⟨packet, header, rs, position, r, r', count, total, next, sourced, busy.isNone, arrival, id, out, _, _, _, i, c, ms, rfl, rfl, brought, kind, unselective, table,
    at', ?_, size, ?_, spec, answered, fun p is => reply _ (by rw [is]; rfl), ?_, rfl, index,
    arrived.feeds (hosted_after now one joined index rfl rfl) old.senders rfl, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow finds
    cases Option.some.inj (at'.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp
  · rintro rfl
    simpa [Carries] using carries

/-! ## The last acknowledgment of a TCP stage -/

/-- **An acknowledgment that ends a TCP flow, at a host with stages.** The step of the sender is the one of `TcpAck`. The end of the flow
    counts at each stage of the host that lists it, and the stages that are ready start after the segments of the sender. -/
def StagedAck (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ (packet : image.PacketDescriptor) (header : image.TcpAckHeader) (note : scalar.tcp.Feedback) (first : Plan HostArm.Kept) (timer : Option ArmedTimer)
    (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun), lastAck note header ≠ none ∧
    AckSpec (Brings content) input a packet header note first timer ∧ input.privateState.rest.index = some i ∧
    Feeds net a.target a.key.time_ns input.privateState.rest.state.roce_selective (·.local) packet.flow .completed (tablesOf (boardAfter input first i)) ms
      (tablesOf c) ∧
    Follows input a mark seq (withStarts first i c ms) res timer

theorem set_fixed {l : List image.FlowGeneratorState} {i : Nat} {g g' : image.FlowGeneratorState} (at' : l[i]? = some g) (eq : fixedOf g' = fixedOf g) :
    (l.set i g').map fixedOf = l.map fixedOf := by
  rw [List.map_set, eq]
  refine List.ext_getElem? fun j => ?_
  by_cases here : i = j
  · subst here; obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'; simp [inside, value]
  · rw [List.getElem?_set_ne here]

/-- **The end of a TCP flow counts at the stages that list it, and the ready ones start**, after the sender has taken its last
    acknowledgment. -/
theorem ack_feeds {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {i : stage_index.HostStageSlot} {gs} {note : scalar.tcp.Feedback}
    {first : Plan HostArm.Kept} {b c : Board} {ms : List Begun} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (all : Controlled net) (old : HostStands net input.privateState.rest)
    (credits : Credits (Brings content) input a packet header i gs note first timer)
    (counts : PairStep input.privateState.rest.net packet (lastAck note header)
      ⟨gs, input.privateState.rest.state.stages, input.privateState.rest.state.next_payload_seq, i.index, noCauses, portIn input⟩ b)
    (starts : Ensues input.privateState.rest.net a.target a.key.time_ns
      { boardAfter input first i b.causes with stages := b.stages, index := b.index } ms c) (last : lastAck note header ≠ none) :
    Feeds net a.target a.key.time_ns input.privateState.rest.state.roce_selective (·.local) packet.flow .completed (tablesOf (boardAfter input first i)) ms
      (tablesOf c) := by
  have valid : ∀ g ∈ input.privateState.rest.state.generators.val, ∀ s, g.kind = .Tcp s → TcpProof.Host.Valid s ∧
      g.bytes_emitted = s.next_sequence ∧ ∀ flow, scalar.image_flow input.privateState.rest.net g.flow = ok (.Ok flow) →
        TcpProof.mode s.control = flow.dctcp := fun g mem s kind => by
    have T := ((TcpCounts.counted_tcp kind).mp (now.occurs.counted g mem)).1
    exact ⟨T.valid, T.sent, fun flow route => now.occurs.controlled all mem kind (now.occurs.image ▸ route)⟩
  have stages : first.rest.state.stages = input.privateState.rest.state.stages := by cases credits <;> rfl
  -- The sender of the flow, after the acknowledgment and after its segments.
  have sender : ∃ (position : Usize) (g g' : image.FlowGeneratorState), input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧ (∃ t, g.kind = .Tcp t) ∧ gs = input.privateState.rest.state.generators.set position g' ∧
      fixedOf g' = fixedOf g ∧ Counted input.privateState.rest.state.roce_selective g' ∧
      ∃ g2, first.rest.state.generators.val = input.privateState.rest.state.generators.val.set position.val g2 ∧ fixedOf g2 = fixedOf g ∧
        Counted input.privateState.rest.state.roce_selective g2 := by
    have reads : ∀ {packet header flow i position g g' note l},
        TcpHears (Brings content) input.privateState.rest a packet header flow i position g g' note l →
        (∃ t, g.kind = .Tcp t) ∧ Counted input.privateState.rest.state.roce_selective g' ∧ fixedOf g' = fixedOf g := by
      intro packet header flow i position g g' note l H
      have ⟨s, kind⟩ : ∃ s, g.kind = .Tcp s := by
        have here := H.step
        unfold scalar.tcp.feedback at here
        cases kind : g.kind with
        | Tcp t => exact ⟨t, rfl⟩
        | _ => simp [kind] at here
      have mem := List.mem_of_getElem? H.sender
      obtain ⟨can, _, mode⟩ := valid g mem s kind
      obtain ⟨_, _, _, heeded⟩ := TcpCounts.heeded kind can (mode flow (now.occurs.named H.index H.first H.sender ▸ H.route)) H.step
      exact ⟨⟨s, kind⟩, heeded.counted (now.occurs.counted g mem)⟩
    cases credits with
    | rests hears _ =>
      obtain ⟨tcp, counted, fixed⟩ := reads hears
      exact ⟨_, _, _, hears.index, hears.first, hears.sender, tcp, rfl, fixed, counted, _, by simp [advances], fixed, counted⟩
    | sends hears _ _ _ prepares =>
      obtain ⟨tcp, counted, fixed⟩ := reads hears
      obtain ⟨counted2, fixed2, _⟩ := TcpCounts.prepared_acked counted prepares
      exact ⟨_, _, _, hears.index, hears.first, hears.sender, tcp, rfl, fixed, counted, _, by simp [advances], fixed2.trans fixed, counted2⟩
  obtain ⟨position, g, g1, has, found, at', ⟨t, kind⟩, rfl, fixed, counted, g2, gens, fixed2, counted2⟩ := sender
  have each : ∀ {h}, Counted input.privateState.rest.state.roce_selective h →
      ∀ k ∈ input.privateState.rest.state.generators.val.set position.val h, Windowed k := by
    intro h own k mem
    rcases List.mem_or_eq_of_mem_set mem with was | rfl
    · exact (now.occurs.counted k was).windowed
    · exact own.windowed
  rw [now.occurs.image] at starts counts
  have H1 : Hosted net
      { boardOn input.privateState.rest i (portIn input) with senders := input.privateState.rest.state.generators.set position g1 } :=
    (now.hosted one joined has (portIn input)).moved rfl rfl rfl
      (by change (input.privateState.rest.state.generators.set position g1).val.map fixedOf = _
          rw [alloc.vec.Vec.set_val_eq]; exact set_fixed at' fixed)
      (by change ∀ k ∈ (input.privateState.rest.state.generators.set position g1).val, _
          rw [alloc.vec.Vec.set_val_eq]; exact each counted)
  obtain ⟨⟨number, origin, bytes⟩, last'⟩ := Option.ne_none_iff_exists'.mp last
  rw [last'] at counts
  have here1 : (input.privateState.rest.state.generators.set position g1).val[position.val]? = some g1 := by
    rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
  obtain ⟨moved, H2, quiet, same', _, _⟩ := PairEnds.completes H1 rfl old.within found here1
    ((congrArg Prod.fst fixed).trans (now.occurs.named has found at')) counts
  have H3 : Hosted net
      { boardAfter input first i b.causes with stages := b.stages, index := b.index } :=
    H2.moved rfl rfl rfl
      (by change first.rest.state.generators.val.map fixedOf = b.senders.val.map fixedOf
          rw [gens, same', set_fixed at' fixed2]
          change _ = (input.privateState.rest.state.generators.set position g1).val.map fixedOf
          rw [alloc.vec.Vec.set_val_eq, set_fixed at' fixed])
      (by change ∀ k ∈ first.rest.state.generators.val, _
          rw [gens]; exact each counted2)
  have moved : CountedAt net.stage_joins.deref (·.local) first.rest.state.generators.val.length packet.flow .completed
      input.privateState.rest.state.stages.val b.stages.val := by
    have count : first.rest.state.generators.val.length = (input.privateState.rest.state.generators.set position g1).val.length := by
      rw [gens, alloc.vec.Vec.set_val_eq, List.length_set, List.length_set]
    rw [count]; exact moved
  have stands : SendersStand net.stop_time_ns input.privateState.rest.state.roce_selective first.rest.state.generators.val b.stages.val := by
    refine (SendersStand.counted ?_ moved).1
    rw [gens]
    obtain ⟨_, kind2⟩ := tcp_fixed fixed2 kind
    exact old.senders.others (Path.set at' (.tcp kind2))
  refine ⟨b.stages.val, ?_, ?_⟩
  · change CountedAt _ _ first.rest.state.generators.val.length _ _ first.rest.state.stages.val _
    rw [stages]
    exact moved
  · refine starts.launching H3.sound H3.counted stands H3.indexed fun empty moved => moved ?_
    change b.stages.val = first.rest.state.stages.val
    rw [stages]
    exact quiet empty

/-- **Each acknowledgment of a run with stages is a step of the specification**: of `TcpAck` if it ends no flow, and otherwise of
    `StagedAck`. -/
theorem staged_ack (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (old : HostStands net input.privateState.rest)
    (does : tcpAckReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    TcpAck content a mark seq input res ∨ StagedAck net content a mark seq input res := by
  obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
  have valid : ∀ g ∈ input.privateState.rest.state.generators.val, ∀ s, g.kind = .Tcp s → TcpProof.Host.Valid s ∧
      g.bytes_emitted = s.next_sequence ∧ ∀ flow, scalar.image_flow input.privateState.rest.net g.flow = ok (.Ok flow) →
        TcpProof.mode s.control = flow.dctcp := fun g mem s kind => by
    have T := ((TcpCounts.counted_tcp kind).mp (now.occurs.counted g mem)).1
    exact ⟨T.valid, T.sent, fun flow route => now.occurs.controlled all mem kind (now.occurs.image ▸ route)⟩
  have spec := credits.refines valid (fun i position flow g index found sender => now.occurs.named index found sender)
  obtain ⟨index, later, stages⟩ : first.rest.index = some i ∧ first.join.later = [] ∧
      first.rest.state.stages = input.privateState.rest.state.stages := by
    cases credits with
    | rests hears _ => exact ⟨hears.index, rfl, rfl⟩
    | sends hears _ _ _ _ => exact ⟨hears.index, rfl, rfl⟩
  by_cases last : lastAck note header = none
  · refine .inl ?_
    obtain rfl := unstaged_step (.inl last) counts
    have quiet : withStarts first i c ms = first := by
      obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
      refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
      simp only [boardAfter, stages]
    rw [quiet] at follows
    exact ⟨packet, header, note, first, timer, .inl last, spec, follows⟩
  refine .inr ?_
  have has : input.privateState.rest.index = some i := by
    cases credits with
    | rests hears _ => exact hears.index
    | sends hears _ _ _ _ => exact hears.index
  exact ⟨packet, header, note, first, timer, i, c, ms, last, spec, has, ack_feeds now one joined all old credits counts starts last, follows⟩

end DispatchProof.OnSpec
