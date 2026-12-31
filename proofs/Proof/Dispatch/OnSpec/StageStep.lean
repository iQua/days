import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.StageIndexed
import Proof.Dispatch.StageStarts
import Proof.Dispatch.BbrFirst
import Proof.Dispatch.SackBoards
import Proof.Dispatch.TcpPrepared
import Proof.Dispatch.TcpAckSpec
import Proof.Dispatch.Occurs
import Proof.Stage.Pacing

/-! # The starts of stages, against the specification

After the counters of an event have moved, the stages that have all their inputs start. `Launched` is this step in the terms
of the specification, without the index of the host, its causes or any shipped function of the stages: each time the first
eligible stage of the table becomes active and its own sender starts (`Launches`), until no stage is eligible.
`Openings.launched` proves that the shipped loop takes exactly this step. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- **The tables of a host that a start reads and writes.** -/
structure Tables where
  senders : List image.FlowGeneratorState
  stages : Records
  next : U64
  port : TcpBurst.Port
  pairs : Option roce_selective.HostSelectiveRoceState

def tablesOf (b : Board) : Tables := ⟨b.senders.val, b.stages.val, b.next, b.port, b.pairs⟩

/-- **A stage that must start**: its sender is blocked, it has not started, and all its inputs are there. -/
def Eligible (t : Tables) (p : Nat) : Prop :=
  ∃ g s, t.senders[p]? = some g ∧ t.stages[p]? = some (some s) ∧ g.next_emission.status = .Blocked ∧ s.activated = false ∧
    StageSpec.ready (StageProof.required s.dependencies) (StageProof.current s.dependencies) = true

def startingFalcon (g : image.FlowGeneratorState) (h : image.FalconHandle) (now : U64) : image.FlowGeneratorState :=
  { g with next_emission := ⟨.Scheduled, now, h.pacing_timer_payload⟩, kind := .Falcon { h with pacer_armed := true } }

/-- **The start of one sender `g`**, whose stage is `s`, at time `now`. `next` and `port` are the counter of the host for
    packets and its sending side, before the start. -/
inductive Launches (net : image.SimulationImage) (node : event.NodeId) (now : U64) (sel : Option roce_selective.HostSelectiveRoceState)
    (g : image.FlowGeneratorState) (s : image.CollectiveStage) (next : U64) (port : TcpBurst.Port) : Begun → TcpBurst.Port → Prop
  /-- A compute interval or the lead of a message sets its timer (`StageSpec.start`). -/
  | timer {t : scalar.stage.Timer} {r : StageSpec.Start} {start : scalar.stage.Start} {next' : U64}
      (is : StageProof.classify g.kind (some s) = some (.timer (StageProof.timer t)))
      (spec : StageSpec.start (StageProof.timer t) now.val net.stop_time_ns.val node.val net.nodes.val.length next.val = .ok r)
      (does : StageProof.StartRel t node g.flow next (.ok r) (.Ok start, next')) :
      Launches net node now sel g s next port
        { sender := { g with next_emission := start.next }, next := next', child := start.request.map fun r => (some r.1, r.2) } port
  /-- A queue pair of RoCE or HPCC becomes the sender of its specification that starts at `now` (`PairStarts`). It gets its first tick at
      once, and the tick puts it at the card of the host. No stage starts a Swift pair. -/
  | pair {g' : image.FlowGeneratorState} {token : event.PayloadId} (starts : PairStarts sel now g g') (stands : PairStands sel g')
      (flow : g'.flow = g.flow) (owned : scalar.card.token g = ok (some token))
      (tick : startTick g node now = ok (some ⟨node, .PacingTimer, token, now⟩, g')) :
      Launches net node now sel g s next port
        { sender := g', next := next, child := some (none, ⟨node, .PacingTimer, token, now⟩) } port
  /-- Falcon arms its own pacing token immediately. The endpoint is unchanged. -/
  | falcon {h} (kind : g.kind = .Falcon h) :
      Launches net node now sel g s next port
        { sender := startingFalcon g h now, next := next, child := some (none, ⟨node, .PacingTimer, h.pacing_timer_payload, now⟩) } port
  /-- A TCP sender sends its first window and arms its timer (`BatchResult`, `install`). The segments join the queue, and an
      idle transmitter wakes. The host counts the segments (`sourced`), and its ledger of sent segments has them too (`record_attempts`). -/
  | window {q u : TcpProof.Host.Sender} {nodes next' emitted : U64} {timer : Option image.TcpTimerState} {ps : TcpProof.Host.Packets}
      {ready : Option event.PayloadId} {port' : TcpBurst.Port} (kind : g.kind = .Tcp q)
      (count : nodes.val = net.nodes.val.length)
      (batch : TcpProof.Host.BatchResult { node := node, nodes := nodes, flow := g.flow, now := now } q next g.packets_emitted none true u
        next' emitted ps)
      (clocks : timer.map TcpProof.Host.clock = TcpProof.Host.install { node := node, nodes := nodes, flow := g.flow, now := now } u false)
      (queue : port'.queue = line now port.queue ps.val) (busy : port'.busy = port.busy)
      (wakes : ready.map (·.val) = TcpTimeout.wakes port.busy port.wake port'.queue.1) (wake : port'.wake = (port.wake || ready.isSome))
      (sourced : port'.sourced.val = port.sourced.val + TcpProof.Host.attempts q none true)
      (records : scalar.tcp.record_attempts TcpSend.ledger port.sent ps.deref = ok (.Ok (), port'.sent)) (free : ¬WithBbr port.boards g.flow)
      (off : sacked (scored port.boards) g.flow true = false) (keeps : port'.boards = port.boards) :
      Launches net node now sel g s next port
        (windowOf node g.flow now (TcpProof.Host.planned g (TcpProof.Host.armed u timer) emitted false) next' ps.val timer ready none) port'
  /-- A sender with a scoreboard fills its first window without writing the plain ledger. The step gives
      every segment and the clock. Agreement and the idle clock at an unreleased stage give the full SACK rule. -/
  | sack {nodes next' : U64} {g' : image.FlowGeneratorState} {q mid u : image.TcpGenerator} {zs : List RustTime.sack.Segment}
      {step : scalar.sack.Step} {ready : Option event.PayloadId} {port' : TcpBurst.Port}
      (on : sacked (scored port.boards) g.flow true = true) (free : ¬WithBbr port.boards g.flow) (count : nodes.val = net.nodes.val.length)
      (began : TcpTimeout.Begun ⟨node, nodes, g.flow, now⟩ (TcpTimeout.lone g next port.sourced port.boards)
        (TcpTimeout.lone g' next' port'.sourced port'.boards) 0#usize step g g' q mid u zs)
      (queue : port'.queue = line now port.queue step.plan.packets.val) (busy : port'.busy = port.busy)
      (wakes : ready.map (·.val) = TcpTimeout.wakes port.busy port.wake port'.queue.1) (wake : port'.wake = (port.wake || ready.isSome))
      (keeps : port'.sent = port.sent)
      (flight : q.highest_ack.val + q.bytes_in_flight.val = q.next_sequence.val)
      (spec : Boarded [g] port.boards → q.active_timer = none →
        ∃ rows o kept, rows.gen = g ∧ rows.tcp = q ∧
          Sack.StepInputs ⟨node, nodes, g.flow, now⟩ (TcpTimeout.lone g next port.sourced port.boards) 0#usize .Start rows none ∧
          Sack.Written ⟨node, nodes, g.flow, now⟩ (TcpTimeout.lone g next port.sourced port.boards) 0#usize .Start rows none step
            (TcpTimeout.lone g' next' port'.sourced port'.boards) o kept) :
      Launches net node now sel g s next port (windowOf node g.flow now g' next' step.plan.packets.val step.plan.timer ready none) port'
  /-- A sender with BBR makes its first step, which `BbrProof.Host.start_spec` relates to its specification. It hands over at most one packet,
      its timer and the event of its next departure. -/
  | paced {q u : TcpProof.Host.Sender} {nodes next' : U64} {g' : image.FlowGeneratorState} {step : scalar.host.bbr.Step}
      {ready : Option event.PayloadId} {tick : Option (event.PayloadId × U64)} {port' : TcpBurst.Port} (kind : g.kind = .Tcp q)
      (kind' : g'.kind = .Tcp u) (flow : g'.flow = g.flow) (on : WithBbr port.boards g.flow) (count : nodes.val = net.nodes.val.length)
      (steps : scalar.host.bbr.step { node := node, nodes := nodes, flow := g.flow, now := now }
        (TcpTimeout.lone g next port.sourced port.boards) 0#usize .Start =
          ok (.Ok step, TcpTimeout.lone g' next' port'.sourced port'.boards))
      (departs : step.departure = tick.map (TcpBurst.ticking node))
      (queue : port'.queue = line now port.queue step.plan.packets.val) (busy : port'.busy = port.busy)
      (wakes : ready.map (·.val) = TcpTimeout.wakes port.busy port.wake port'.queue.1) (wake : port'.wake = (port.wake || ready.isSome))
      (keeps : port'.sent = port.sent) (flight : q.highest_ack.val + q.bytes_in_flight.val = q.next_sequence.val) :
      Launches net node now sel g s next port (windowOf node g.flow now g' next' step.plan.packets.val step.plan.timer ready tick) port'

/-- A start leaves the senders of the host in order. -/
theorem Launches.stands {net : image.SimulationImage} {node : event.NodeId} {now next : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {g : image.FlowGeneratorState} {s : image.CollectiveStage} {port port' : TcpBurst.Port} {m : Begun} (launch : Launches net node now sel g s next port m port')
    {stop : U64} {gens : List image.FlowGeneratorState} {stages : Records} (old : SendersStand stop sel gens stages) {p : Nat} (at' : gens[p]? = some g)
    (stage : stages[p]? = some (some s)) :
    SendersStand stop sel (gens.set p m.sender) (stages.set p (some (started s))) := by
  have inside := (List.getElem?_eq_some_iff.mp stage).1
  have dormant : ∀ {i : Nat}, Dormant (stages.set p (some (started s))) i ↔ i ≠ p ∧ Dormant stages i := fun {i} => by
    by_cases eq : p = i
    · subst eq
      refine ⟨fun ⟨t, is, off⟩ => ?_, fun h => absurd rfl h.1⟩
      rw [List.getElem?_set_self inside] at is
      cases is; cases off
    · unfold Dormant
      rw [List.getElem?_set_ne eq]
      exact ⟨fun h => ⟨Ne.symm eq, h⟩, fun h => h.2⟩
  have new : QueuePair m.sender → PairStands sel m.sender := by
    cases launch with
    | timer is =>
      cases kind : g.kind with
      | Constant c => exact fun pair => by rcases pair with ⟨_, is'⟩ | ⟨_, is'⟩ | ⟨_, is'⟩ <;> cases is'
      | _ => rw [kind] at is; simp [StageProof.classify] at is
    | pair _ stands => exact fun _ => stands
    | falcon => exact fun pair => by rcases pair with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> cases k
    | window => exact fun pair => absurd pair (Sourced.tcp (g := g) rfl).other
    | sack _ _ _ began => exact fun pair => absurd pair (Sourced.tcp (g := g) began.kind').other
    | paced _ kind' => exact fun pair => absurd pair (Sourced.tcp (g := g) kind').other
  refine ⟨fun there pair d => ?_, fun there pair d => ?_, fun there kind free => ?_⟩
  · rcases at_place at' there with ⟨rfl, _⟩ | ⟨_, there⟩
    · exact absurd rfl (dormant.mp d).1
    · exact old.fresh there pair (dormant.mp d).2
  · rcases at_place at' there with ⟨_, rfl⟩ | ⟨other, there⟩
    · exact new pair
    · exact old.stands there pair fun h => d (dormant.mpr ⟨other, h⟩)
  · rcases at_place at' there with ⟨rfl, _⟩ | ⟨other, there⟩
    · exact absurd (List.getElem?_set_self inside) (free _)
    · exact old.constants there kind fun w => List.getElem?_set_ne (Ne.symm other) ▸ free w

/-- **All starts of one event**, in order. -/
inductive Launched (net : image.SimulationImage) (node : event.NodeId) (now : U64) (sel : Option roce_selective.HostSelectiveRoceState) :
    Tables → List Begun → Tables → Prop
  | done {t} (none' : ∀ p, ¬Eligible t p) : Launched net node now sel t [] t
  | more {t t' m ms p g s port pairs} (first : StageSpec.First (Eligible t) (some p)) (sender : t.senders[p]? = some g)
      (stage : t.stages[p]? = some (some s)) (launch : Launches net node now sel g s t.next t.port m port)
      (update : StartsTable g node now t.pairs pairs)
      (rest : Launched net node now sel ⟨t.senders.set p m.sender, t.stages.set p (some (started s)), m.next, port, pairs⟩ ms t') :
      Launched net node now sel t (m :: ms) t'

theorem Launched.stands {net : image.SimulationImage} {node : event.NodeId} {now stop : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {t t' : Tables} {ms : List Begun} (all : Launched net node now sel t ms t') (old : SendersStand stop sel t.senders t.stages) :
    SendersStand stop sel t'.senders t'.stages := by
  induction all with
  | done => exact old
  | more _ sender stage launch _ _ ih => exact ih (launch.stands old sender stage)

/-- A stage can reset the controller of its own flow, preserving all recovery rows
    and which flows have controllers. -/
theorem Launched.recovery {net node now sel t t' ms} (all : Launched net node now sel t ms t') :
    SameRecovery t.pairs t'.pairs ∧ ∀ f, (controlFor t'.pairs f).isSome = (controlFor t.pairs f).isSome := by
  induction all with
  | done => exact ⟨.refl _, fun _ => rfl⟩
  | @more t t' m ms p g s port pairs _ _ _ _ update _ ih =>
    obtain ⟨kept, others, mine⟩ := update.keeps
    refine ⟨kept.trans ih.1, fun f => (ih.2 f).trans ?_⟩
    by_cases own : f = g.flow
    · subst f; exact mine
    · exact congrArg Option.isSome (others f own)

/-- A start leaves a stage started, and changes no counter. -/
theorem Launched.fewer {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {t t' : Tables} {ms : List Begun} (all : Launched net node now sel t ms t') (within : Within t.stages) :
    Within t'.stages ∧ ∀ i, Dormant t'.stages i → Dormant t.stages i := by
  induction all with
  | done => exact ⟨within, fun _ => id⟩
  | @more t _ _ _ p _ s _ _ _ _ stage _ _ _ ih =>
    have back : ∀ {q r}, (t.stages.set p (some (started s)))[q]? = some (some r) → q = p ∧ r = started s ∨ t.stages[q]? = some (some r) := by
      intro q r at'
      by_cases eq : p = q
      · subst eq
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp stage).1] at at'
        exact .inl ⟨rfl, by cases at'; rfl⟩
      · rw [List.getElem?_set_ne eq] at at'; exact .inr at'
    obtain ⟨within', less⟩ := ih fun q r at' => by
      rcases back at' with ⟨_, rfl⟩ | was
      · exact within p s stage
      · exact within q r was
    refine ⟨within', fun i d => ?_⟩
    obtain ⟨r, at', off⟩ := less i d
    rcases back at' with ⟨_, rfl⟩ | was
    · cases off
    · exact ⟨r, was, off⟩

/-- **The starts after the counters of an event**: if no counter has moved, nothing starts. -/
def Launching (net : image.SimulationImage) (node : event.NodeId) (now : U64) (sel : Option roce_selective.HostSelectiveRoceState)
    (moved : Prop) (t : Tables) (ms : List Begun) (t' : Tables) : Prop :=
  ¬moved ∧ ms = [] ∧ t' = t ∨ Launched net node now sel t ms t'

/-! ## The shipped code -/

private theorem result_some {α : Type} {m : Result α} {a : α} (h : ControlFrame.result m = some a) : m = ok a := by
  cases m <;> simp_all [ControlFrame.result]

theorem nodes_count {net : image.SimulationImage} {count : U64} (run : ControlFrame.nodes net = some count) : count.val = net.nodes.val.length := by
  obtain ⟨r, read, run⟩ := bound (result_some run)
  exact TcpTimeout.nodes_counted read run

/-- **The counters of a TCP sender are in order** (`Counted`). For the other senders this says nothing, because their starts read no
    counter. -/
def Windowed (g : image.FlowGeneratorState) : Prop := ∀ t, g.kind = .Tcp t → Counted none g

theorem _root_.DispatchProof.HostArm.Counted.windowed {sel} {g : image.FlowGeneratorState} (counted : Counted sel g) : Windowed g := by
  intro t kind
  unfold Counted at counted ⊢
  rw [kind] at counted ⊢
  exact counted

/-- The bytes in flight are those between SND.UNA and SND.NXT. All counters are in order if the sender has no BBR. A start of a sender with BBR
    reads its own row instead. -/
def Readied (o : Scores) (g : image.FlowGeneratorState) : Prop := ∀ t, g.kind = .Tcp t →
  t.highest_ack.val + t.bytes_in_flight.val = t.next_sequence.val ∧ (¬WithBbr o g.flow → Counted none g)

theorem Windowed.readied {o : Scores} {g : image.FlowGeneratorState} (known : Windowed g) : Readied o g := fun t kind =>
  ⟨((TcpCounts.counted_tcp kind).mp (known t kind)).1.flight, fun _ => known t kind⟩

/-- Two tables with the same flows have the same senders with BBR. -/
theorem withBbr_iff {o o' : Scores} (same' : (tickersOf o').map (·.1) = (tickersOf o).map (·.1)) (f : event.FlowId) : WithBbr o' f ↔ WithBbr o f := by
  have way (o : Scores) : WithBbr o f ↔ f ∈ (tickersOf o).map (·.1) := by simp [WithBbr]
  rw [way, way, same']

/-- **A first window keeps** the flow of its sender and the senders with BBR, and counters that are in order stay so. -/
theorem _root_.DispatchProof.TcpBurst.Bursts.opens {node : event.NodeId} {count : Nat} {flow : event.FlowId} {now : U64} {g g' : image.FlowGeneratorState}
    {next next' : U64} {p p' : TcpBurst.Port} {ps timer ready tick} (B : TcpBurst.Bursts node count flow now g g' next next' p p' ps timer ready tick)
    (own : g.flow = flow) (known : Readied p.boards g) {t : image.TcpGenerator} (kind : g.kind = .Tcp t) :
    g'.flow = g.flow ∧ (∃ u, g'.kind = .Tcp u) ∧ (tickersOf p'.boards).map (·.1) = (tickersOf p.boards).map (·.1) ∧ Readied p'.boards g' := by
  subst own
  cases B.plans with
  | plain _ free _ _ prepares _ _ _ keeps =>
    obtain ⟨counted, fixed⟩ := TcpCounts.prepared ((known t kind).2 free) prepares
    exact ⟨congrArg Prod.fst fixed, tcp_fixed fixed kind, by rw [keeps], counted.windowed.readied⟩
  | sack _ free _ _ steps =>
    have counted := (known t kind).2 free
    obtain ⟨_, _, _, _, S⟩ := TcpBurst.first_begun counted steps
    obtain ⟨counted', fixed⟩ := S.counted counted
    obtain ⟨table, senders, _, _, _, mode, _, frame⟩ := S.frame
    have before : scores (TcpTimeout.lone g next p.sourced p.boards).tcp_receivers = some ⟨table.senders, table.bbr⟩ := by rw [mode]; rfl
    have after : scores (TcpTimeout.lone g' next' p'.sourced p'.boards).tcp_receivers = some ⟨senders, table.bbr⟩ := by rw [frame]; rfl
    simp only [TcpTimeout.lone, scores_scored] at before after
    exact ⟨congrArg Prod.fst fixed, tcp_fixed fixed kind, by rw [before, after]; rfl, counted'.windowed.readied⟩
  | paced on _ steps =>
    obtain ⟨flow, kind', same', _⟩ := BbrCall.start_tables rfl steps
    obtain ⟨_, is, flight, _⟩ := BbrCall.start_claims rfl kind (known t kind).1 steps
    exact ⟨flow, kind', same', fun _ is' => ⟨by cases is.symm.trans is'; exact flight, fun free => absurd ((withBbr_iff same' _).mpr (flow ▸ on)) free⟩⟩

/-- **One start of the shipped code.** -/
theorem _root_.DispatchProof.HostArm.Starts.launches {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {s : image.CollectiveStage} {b : Board} {m : Begun} {port : TcpBurst.Port}
    (S : HostArm.Starts net node flow now g (some (started s)) b m port) (own : g.flow = flow) (counted : Readied b.port.boards g)
    (fresh : QueuePair g → PairFresh sel g) : Launches net node now sel g s b.next b.port m port := by
  subst own
  cases S with
  | plain run stays =>
    subst stays
    obtain ⟨o, opens, same'⟩ := StageProof.opening_refines g.kind (some (started s))
    replace same' : o.map StageProof.opening = StageProof.classify g.kind (some s) := by rw [same']; cases g.kind <;> rfl
    have ⟨burst, rings, armed⟩ := opened_bare run
    cases o with
    | none => unfold opened at run; rw [opens] at run; cases run
    | some o =>
    cases o with
    | Tcp => unfold opened at run; rw [opens] at run; cases run
    | Timer t =>
      obtain ⟨count, start, nodes, sender, child, spec⟩ := opened_spec run opens
      rw [nodes_count nodes] at spec
      have shape : m = { sender := { g with next_emission := start.next }, next := m.next, child := start.request.map fun r => (some r.1, r.2) } := by
        cases m; simp only at sender child burst rings armed; subst sender child burst rings armed; rfl
      cases is : StageSpec.start (StageProof.timer t) now.val net.stop_time_ns.val node.val net.nodes.val.length b.next.val with
      | error e => rw [is] at spec; cases e <;> cases spec
      | ok r => rw [is] at spec; rw [shape]; exact .timer same'.symm is spec
    | Roce =>
      unfold opened at run
      rw [opens] at run
      simp only [ControlFrame.result_ok, Option.bind_eq_bind, Option.bind_some] at run
      obtain ⟨⟨o, g1⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
      have start := result_some start
      cases o with
      | none => cases run
      | some child =>
        cases Option.some.inj run
        by_cases has : ∃ h, g.kind = .Falcon h
        · obtain ⟨h, kind⟩ := has
          simp [startTick, scalar.stage.start_roce, kind] at start
          obtain ⟨rfl, rfl⟩ := start
          exact .falcon kind
        have pair : QueuePair g := by
          unfold startTick scalar.stage.start_roce at start
          unfold QueuePair
          cases kind : g.kind <;> simp [kind] at start ⊢
          exact (has ⟨_, kind⟩).elim
        obtain ⟨starts, stands, flow, _, owned, is⟩ := (fresh pair).starts start (by simp)
        cases Option.some.inj is
        exact .pair starts stands flow owned start
  | @window q timer ready tick kind B made =>
    have opened := TcpBurst.Bursts.opens B rfl counted kind
    cases B.plans with
    | plain off free still count prepares packets armed records keeps =>
      subst still
      have T := ((TcpCounts.counted_tcp kind).mp ((counted _ kind).2 free)).1
      obtain ⟨u, emitted, batch, clocks, sender, _, sourced⟩ := TcpPrepared.planned_spec kind T.sent T.valid (by simp) prepares
      rw [made, sender, ← packets, ← armed]
      exact .window kind count batch clocks (by rw [packets]; exact B.queue) B.busy B.wakes B.wake sourced records free off keeps
    | @sack nodes step on free still count steps packets armed keeps =>
      subst still
      have T := ((TcpCounts.counted_tcp kind).mp ((counted _ kind).2 free)).1
      obtain ⟨t, mid, u, zs, began⟩ := TcpBurst.first_begun ((counted _ kind).2 free) steps
      obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind.symm.trans began.kind)
      rw [made, ← packets, ← armed]
      refine .sack on free count began (by rw [packets]; exact B.queue) B.busy B.wakes B.wake keeps T.flight fun boards quiet => ?_
      have alone : TcpTimeout.Boards (TcpTimeout.lone g b.next b.port.sourced b.port.boards) :=
        TcpTimeout.Boards.boarded (by simpa [TcpTimeout.lone] using boards)
      have idle : Sack.deadline q = none := by rw [Sack.deadline, quiet]; rfl
      obtain ⟨rows, gen, tcp, pre⟩ := alone.takes (input := .Start) (position := 0#usize)
        (src := ⟨node, nodes, g.flow, now⟩) on rfl rfl kind T.valid idle
      rw [idle] at pre
      obtain ⟨o, kept, spec⟩ := Sack.start_spec pre steps
      exact ⟨rows, o, kept, gen, tcp, pre, spec⟩
    | @paced nodes step on count steps packets armed departs keeps =>
      obtain ⟨flow, ⟨u, kind'⟩, -, -⟩ := opened
      rw [made, ← packets, ← armed]
      exact .paced kind kind' flow on count steps departs (by rw [packets]; exact B.queue) B.busy B.wakes B.wake keeps (counted _ kind).1

/-- A sender of the table that is blocked, as the search reads it. -/
theorem blocked_iff {b : Board} {p : Nat} : StageProof.blocked b.senders.slice p = true ↔
    ∃ g, b.senders.val[p]? = some g ∧ g.next_emission.status = .Blocked := by
  unfold StageProof.blocked
  rw [Option.any_eq_true]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  cases g.next_emission.status <;> simp [StageProof.status]

/-- What the search calls a stage that can start is a stage that must start. -/
theorem eligible_iff (b : Board) (p : Nat) :
    (StageProof.blocked b.senders.slice p = true ∧ ∃ s, b.stages.val[p]? = some (some s) ∧
      s.activated = false ∧ StageProof.required s.dependencies = StageProof.current s.dependencies) ↔ Eligible (tablesOf b) p := by
  rw [blocked_iff]
  constructor
  · rintro ⟨⟨g, at', blocked⟩, s, there, off, full⟩
    exact ⟨g, s, at', there, blocked, off, by simp [StageSpec.ready, full]⟩
  · rintro ⟨g, s, at', there, blocked, off, full⟩
    exact ⟨⟨g, at', blocked⟩, s, there, off, by simpa [StageSpec.ready, eq_comm] using full⟩

/-- The first eligible stage has not started. -/
theorem first_off {t : Tables} {p : Nat} {s : image.CollectiveStage} (first : StageSpec.First (Eligible t) (some p)) (stage : t.stages[p]? = some (some s)) :
    s.activated = false := by
  obtain ⟨_, _, _, there, _, off, _⟩ := first.1
  cases stage.symm.trans there; exact off

/-- **One release of the shipped code** is one start of the specification: the first eligible stage of the table, and its own
    sender. -/
theorem _root_.DispatchProof.HostArm.Opens.launches {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64}
    {sel} {b c : Board} {m : Begun} (one : Opens net node now b c m) (sound : HostArm.Sound b) (counted : ∀ g ∈ b.senders.val, Readied b.port.boards g)
    {stop : U64} (stands : SendersStand stop sel b.senders.val b.stages.val) (old : StageIndexed joins b.senders.val.length b.stages.val b.index) :
    ∃ (p : Nat) (g : image.FlowGeneratorState) (s : image.CollectiveStage), StageSpec.First (Eligible (tablesOf b)) (some p) ∧
      b.senders.val[p]? = some g ∧ b.stages.val[p]? = some (some s) ∧ Launches net node now sel g s b.next b.port m c.port ∧
      StartsTable g node now b.pairs c.pairs ∧
      tablesOf c = ⟨b.senders.val.set p m.sender, b.stages.val.set p (some (started s)), m.next, c.port, c.pairs⟩ := by
  obtain ⟨position, place, stage, waiting, g, cause, ready, at', wait, refresh, take, first, at2, stages, start, senders, next, update⟩ := one
  have flow : g.flow = cause.flow := by
    have := first_position_of first
    rw [refresh_table refresh] at this
    exact sound.finds rfl this at2
  have here : place.val = position.val := sound.sole at2 wait (flow.trans ((cause_taken sound.keyed take).1 _ rfl))
  have inside' := (List.getElem?_eq_some_iff.mp at').1
  have found := ready_first old ready
  simp only [eligible_iff] at found
  have record : c.stages.val[place.val]?.join = some (started stage) := by
    rw [stages, here, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside']; rfl
  rw [record] at start
  refine ⟨position.val, g, stage, found, here ▸ at2, at', start.launches flow (counted g (List.mem_of_getElem? at2))
    fun pair => stands.fresh at2 pair (here ▸ ⟨stage, at', first_off found at'⟩), update, ?_⟩
  unfold tablesOf
  rw [senders, stages, next, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, here]

/-- What the search and the starts need of the tables stays after one start. -/
theorem _root_.DispatchProof.HostArm.Opens.tabled {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {m : Begun}
    (one : Opens net node now b c m) (sound : HostArm.Sound b) (counted : ∀ g ∈ b.senders.val, Readied b.port.boards g) :
    HostArm.Sound c ∧ ∀ g ∈ c.senders.val, Readied c.port.boards g := by
  obtain ⟨position, place, stage, waiting, g, cause, _, _, _, refresh, take, found, at2, _, start, senders, _⟩ := one
  have known := counted g (List.mem_of_getElem? at2)
  have kept : m.sender.flow = g.flow ∧ (tickersOf c.port.boards).map (·.1) = (tickersOf b.port.boards).map (·.1) ∧ Readied c.port.boards m.sender := by
    cases start with
    | plain run stays =>
      have K := opened_kept (T := []) (sel := none) run
      refine ⟨congrArg Prod.fst K.1, by rw [stays], fun t kind => ?_⟩
      have same' := congrArg Prod.snd K.1
      simp only [fixedOf, kind] at same'
      cases is : g.kind <;> rw [is] at same' <;> try cases same'
      rw [opened_tcp is] at run; cases run
    | window kind sends _ =>
      have := first_position_of found
      rw [refresh_table refresh] at this
      have K := TcpBurst.Bursts.opens sends (sound.finds rfl this at2) known kind
      exact ⟨K.1, K.2.2⟩
  have flows' : c.senders.val.map (·.flow) = b.senders.val.map (·.flow) := by
    rw [senders, alloc.vec.Vec.set_val_eq, List.map_set, kept.1]
    refine List.ext_getElem? fun i => ?_
    by_cases eq : place.val = i
    · subst eq; obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at2; simp [inside, value]
    · rw [List.getElem?_set_ne eq]
  have flows : ∀ {i : Nat} {h : image.FlowGeneratorState}, c.senders.val[i]? = some h → ∃ h0, b.senders.val[i]? = some h0 ∧ h0.flow = h.flow := by
    intro i h at'
    have here := congrArg (·[i]?) flows'
    simp only [List.getElem?_map, at', Option.map_some] at here
    exact Option.map_eq_some_iff.mp here.symm
  refine ⟨⟨(cause_taken sound.keyed take).2, fun is first at' => ?_, fun one two eq => ?_⟩, fun h mem => ?_⟩
  · obtain ⟨h0, there, flow⟩ := flows at'
    rw [← flow]
    exact sound.finds (by rw [← is, refresh_table refresh]) first there
  · obtain ⟨h0, there, flow⟩ := flows one
    obtain ⟨h1, there', flow'⟩ := flows two
    exact sound.sole there there' (flow.trans (eq.trans flow'.symm))
  · rw [senders, alloc.vec.Vec.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact fun t kind => ⟨(counted h old t kind).1, fun free => (counted h old t kind).2 fun has => free ((withBbr_iff kept.2.1 _).mpr has)⟩
    · exact kept.2.2

/-- **The shipped loop starts exactly the stages of the specification**, in its order, until no stage is eligible. -/
theorem _root_.DispatchProof.HostArm.Openings.launched {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64}
    {sel} {b c : Board} {ms : List Begun} (all : Openings net node now b ms c) (sound : HostArm.Sound b)
    (counted : ∀ g ∈ b.senders.val, Readied b.port.boards g) {stop : U64} (stands : SendersStand stop sel b.senders.val b.stages.val)
    (old : StageIndexed joins b.senders.val.length b.stages.val b.index) : Launched net node now sel (tablesOf b) ms (tablesOf c) := by
  induction all with
  | done none' =>
    have found := ready_first old none'
    simp only [eligible_iff] at found
    exact .done found
  | more one _ ih =>
    obtain ⟨sound1, counted1⟩ := one.tabled sound counted
    obtain ⟨p, g, s, first, sender, stage, launch, update, tables⟩ := one.launches sound counted stands old
    have rest := ih sound1 counted1 (by
      have := launch.stands stands sender stage
      have eq := congrArg Tables.senders tables
      have eq' := congrArg Tables.stages tables
      simp only [tablesOf] at eq eq'
      rw [eq, eq']; exact this) (one.indexed old)
    rw [tables] at rest
    exact .more first sender stage launch update rest

/-- **The shipped end of an event** starts what the specification starts. -/
theorem _root_.DispatchProof.HostArm.Ensues.launching {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64}
    {sel} {b c : Board} {ms : List Begun} (all : Ensues net node now b ms c) (sound : HostArm.Sound b)
    (counted : ∀ g ∈ b.senders.val, Windowed g) {stop : U64} (stands : SendersStand stop sel b.senders.val b.stages.val)
    (old : StageIndexed joins b.senders.val.length b.stages.val b.index) {moved : Prop}
    (quiet : b.causes.causes.val = [] → ¬moved) : Launching net node now sel moved (tablesOf b) ms (tablesOf c) := by
  rcases all with ⟨none', rfl, rfl⟩ | ⟨_, all⟩
  · exact .inl ⟨quiet none', rfl, rfl⟩
  · exact .inr (all.launched sound (fun g mem => (counted g mem).readied) stands old)

end DispatchProof.OnSpec
