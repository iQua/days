import Proof.Dispatch.OnSpec.StageCounts
import Proof.Dispatch.StageIndexed
import Proof.Dispatch.StageStarts
import Proof.Dispatch.TcpPrepared
import Proof.Dispatch.TcpAckSpec
import Proof.Dispatch.Occurs
import Proof.Hpcc.Host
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

def tablesOf (b : Board) : Tables := ⟨b.senders.val, b.stages.val, b.next, b.port⟩

/-- **A stage that must start**: its sender is blocked, it has not started, and all its inputs are there. -/
def Eligible (t : Tables) (p : Nat) : Prop :=
  ∃ g s, t.senders[p]? = some g ∧ t.stages[p]? = some (some s) ∧ g.next_emission.status = .Blocked ∧ s.activated = false ∧
    StageSpec.ready (StageProof.required s.dependencies) (StageProof.current s.dependencies) = true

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
  /-- A queue pair that goes back sends its first pacing tick at once (`StageSpec.Paced`). -/
  | pair {q : image.RoceGenerator} (kind : g.kind = .Roce q) (plain : scalar.selective.find_sender sel g.flow = ok none)
      (paced : let g' := StageProof.anchored g q now; let o := StageProof.tick node now q
        StageSpec.Paced now.val node.val q.pacing_timer_payload.val (StageProof.armed q now).pacer.first_pacing_time_ns.val
          (StageProof.armed q now).pacer_armed g'.next_emission.departure_time_ns.val g'.next_emission.payload.val o.target.val
          o.time_ns.val o.payload.val) :
      Launches net node now sel g s next port
        { sender := StageProof.anchored g q now, next := next, child := some (none, StageProof.tick node now q) } port
  /-- A selective queue pair does the same. Its status is the one of its selective record. -/
  | selective {q : image.RoceGenerator} {record : roce_selective.RoceSelectiveSenderState} {status : image.GeneratorStatus}
      (kind : g.kind = .Roce q) (own : scalar.selective.find_sender sel g.flow = ok (some record))
      (reads : roce_selective.selective_armed_status (StageProof.armed q now) record = ok status) :
      Launches net node now sel g s next port
        { sender := { StageProof.anchored g q now with next_emission := ⟨status, now, q.pacing_timer_payload⟩ }, next := next,
          child := some (none, StageProof.tick node now q) } port
  /-- An HPCC pair does the same. It is scheduled if its window and its credit allow a packet. -/
  | hpcc {q q' : hpcc.HpccGenerator} {status : image.GeneratorStatus} (kind : g.kind = .Hpcc q)
      (arms : q' = { q with pacer := { q.pacer with first_pacing_time_ns := now }, pacer_armed := true })
      (ready : status = .Scheduled ↔ HpccProof.armedReadySpec q') (waits : status = .Scheduled ∨ status = .Blocked) :
      Launches net node now sel g s next port
        { sender := { g with kind := .Hpcc q', next_emission := ⟨status, now, q.pacing_timer_payload⟩ }, next := next,
          child := some (none, ⟨node, .PacingTimer, q.pacing_timer_payload, now⟩) } port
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
      (records : scalar.tcp.record_attempts TcpSend.ledger port.sent ps.deref = ok (.Ok (), port'.sent)) :
      Launches net node now sel g s next port
        (windowOf node g.flow now (TcpProof.Host.planned g (TcpProof.Host.armed u timer) emitted false) next' ps.val timer ready) port'

/-- **All starts of one event**, in order. -/
inductive Launched (net : image.SimulationImage) (node : event.NodeId) (now : U64) (sel : Option roce_selective.HostSelectiveRoceState) :
    Tables → List Begun → Tables → Prop
  | done {t} (none' : ∀ p, ¬Eligible t p) : Launched net node now sel t [] t
  | more {t t' m ms p g s port} (first : StageSpec.First (Eligible t) (some p)) (sender : t.senders[p]? = some g)
      (stage : t.stages[p]? = some (some s)) (launch : Launches net node now sel g s t.next t.port m port)
      (rest : Launched net node now sel ⟨t.senders.set p m.sender, t.stages.set p (some (started s)), m.next, port⟩ ms t') :
      Launched net node now sel t (m :: ms) t'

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

/-- **One start of the shipped code.** -/
theorem _root_.DispatchProof.HostArm.Starts.launches {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {s : image.CollectiveStage} {b : Board} {m : Begun} {port : TcpBurst.Port}
    (S : HostArm.Starts net node flow now sel g (some (started s)) b m port) (own : g.flow = flow) (counted : Windowed g) :
    Launches net node now sel g s b.next b.port m port := by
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
      cases kind : g.kind with
      | Roce q =>
        obtain ⟨eq, paced⟩ := StageProof.start_roce g q node now kind
        cases same (start.symm.trans eq)
        obtain ⟨g3, arm, rfl⟩ := Option.map_eq_some_iff.mp run
        unfold reopened at arm
        simp only [Option.bind_eq_bind] at arm
        obtain ⟨record, look, arm⟩ := Option.bind_eq_some_iff.mp arm
        have look := result_some look
        cases record with
        | none => cases arm; exact .pair kind look paced
        | some record =>
          obtain ⟨status, read, arm⟩ := Option.bind_eq_some_iff.mp arm
          cases arm
          exact .selective kind look (result_some read)
      | Hpcc q =>
        unfold scalar.stage.start_roce at start
        rw [kind] at start
        obtain ⟨status, reads, start⟩ := bound start
        cases same start
        obtain ⟨status', reads', ready, waits⟩ := HpccProof.armed_status_refines
          { q with pacer := { q.pacer with first_pacing_time_ns := now }, pacer_armed := true }
        obtain rfl := same (reads.symm.trans reads')
        obtain ⟨g3, arm, rfl⟩ := Option.map_eq_some_iff.mp run
        unfold reopened at arm
        simp only [Option.bind_eq_bind] at arm
        obtain ⟨record, look, arm⟩ := Option.bind_eq_some_iff.mp arm
        have : g3 = { g with kind := .Hpcc { q with pacer := { q.pacer with first_pacing_time_ns := now }, pacer_armed := true }
                             next_emission := ⟨status, now, q.pacing_timer_payload⟩ } := by
          cases record <;> cases arm <;> rfl
        subst this
        exact .hpcc kind rfl ready waits
      | _ =>
        unfold scalar.stage.start_roce at start
        rw [kind] at start
        cases same start
        cases run
  | @window q timer ready kind B made =>
    obtain ⟨nodes, plan, count, prepares, packets, rfl, records⟩ := B.plans
    have T := ((TcpCounts.counted_tcp kind).mp (counted _ kind)).1
    obtain ⟨u, emitted, batch, clocks, sender, _, sourced⟩ := TcpPrepared.planned_spec kind T.sent T.valid (by simp) prepares
    rw [made, sender, ← packets]
    exact .window kind count batch clocks (by rw [packets]; exact B.queue) B.busy B.wakes B.wake sourced records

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

/-- **One release of the shipped code** is one start of the specification: the first eligible stage of the table, and its own
    sender. -/
theorem _root_.DispatchProof.HostArm.Opens.launches {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64}
    {sel} {b c : Board} {m : Begun} (one : Opens net node now sel b c m) (sound : HostArm.Sound b) (counted : ∀ g ∈ b.senders.val, Windowed g)
    (old : StageIndexed joins b.senders.val.length b.stages.val b.index) :
    ∃ (p : Nat) (g : image.FlowGeneratorState) (s : image.CollectiveStage), StageSpec.First (Eligible (tablesOf b)) (some p) ∧
      b.senders.val[p]? = some g ∧ b.stages.val[p]? = some (some s) ∧ Launches net node now sel g s b.next b.port m c.port ∧
      tablesOf c = ⟨b.senders.val.set p m.sender, b.stages.val.set p (some (started s)), m.next, c.port⟩ := by
  obtain ⟨position, place, stage, waiting, g, cause, ready, at', wait, refresh, take, first, at2, stages, start, senders, next⟩ := one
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
  refine ⟨position.val, g, stage, found, here ▸ at2, at', start.launches flow (counted g (List.mem_of_getElem? at2)), ?_⟩
  unfold tablesOf
  rw [senders, stages, next, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, here]

/-- What the search and the starts need of the tables stays after one start. -/
theorem _root_.DispatchProof.HostArm.Opens.tabled {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {m : Begun}
    (one : Opens net node now sel b c m) (sound : HostArm.Sound b) (counted : ∀ g ∈ b.senders.val, Windowed g) :
    HostArm.Sound c ∧ (∀ g ∈ c.senders.val, Windowed g) ∧ c.senders.val.map fixedOf = b.senders.val.map fixedOf := by
  obtain ⟨position, place, stage, waiting, g, cause, _, _, _, refresh, take, _, at2, _, start, senders, _⟩ := one
  have known := counted g (List.mem_of_getElem? at2)
  have kept : fixedOf m.sender = fixedOf g ∧ Windowed m.sender := by
    cases start with
    | plain run _ =>
      have K := opened_kept run
      refine ⟨K.1, fun t kind => ?_⟩
      have same' := congrArg Prod.snd K.1
      simp only [fixedOf, kind] at same'
      cases is : g.kind <;> rw [is] at same' <;> try cases same'
      rw [opened_tcp is] at run; cases run
    | window kind sends _ => have K := sends.kept (known _ kind); exact ⟨K.2, K.1.windowed⟩
  have fixed : c.senders.val.map fixedOf = b.senders.val.map fixedOf := by
    rw [senders, alloc.vec.Vec.set_val_eq, List.map_set, kept.1]
    refine List.ext_getElem? fun i => ?_
    by_cases eq : place.val = i
    · subst eq; obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at2; simp [inside, value]
    · rw [List.getElem?_set_ne eq]
  have flows : ∀ {i : Nat} {h : image.FlowGeneratorState}, c.senders.val[i]? = some h → ∃ h0, b.senders.val[i]? = some h0 ∧ h0.flow = h.flow := by
    intro i h at'
    have here := congrArg (·[i]?) fixed
    simp only [List.getElem?_map, at', Option.map_some] at here
    obtain ⟨h0, there, eq⟩ := Option.map_eq_some_iff.mp here.symm
    exact ⟨h0, there, congrArg Prod.fst eq⟩
  refine ⟨⟨(cause_taken sound.keyed take).2, fun is first at' => ?_, fun one two eq => ?_⟩, fun h mem => ?_, fixed⟩
  · obtain ⟨h0, there, flow⟩ := flows at'
    rw [← flow]
    exact sound.finds (by rw [← is, refresh_table refresh]) first there
  · obtain ⟨h0, there, flow⟩ := flows one
    obtain ⟨h1, there', flow'⟩ := flows two
    exact sound.sole there there' (flow.trans (eq.trans flow'.symm))
  · rw [senders, alloc.vec.Vec.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact counted h old
    · exact kept.2

/-- **The shipped loop starts exactly the stages of the specification**, in its order, until no stage is eligible. -/
theorem _root_.DispatchProof.HostArm.Openings.launched {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64}
    {sel} {b c : Board} {ms : List Begun} (all : Openings net node now sel b ms c) (sound : HostArm.Sound b)
    (counted : ∀ g ∈ b.senders.val, Windowed g) (old : StageIndexed joins b.senders.val.length b.stages.val b.index) :
    Launched net node now sel (tablesOf b) ms (tablesOf c) := by
  induction all with
  | done none' =>
    have found := ready_first old none'
    simp only [eligible_iff] at found
    exact .done found
  | more one _ ih =>
    obtain ⟨sound1, counted1, _⟩ := one.tabled sound counted
    obtain ⟨p, g, s, first, sender, stage, launch, tables⟩ := one.launches sound counted old
    have rest := ih sound1 counted1 (one.indexed old)
    rw [tables] at rest
    exact .more first sender stage launch rest

/-- **The shipped end of an event** starts what the specification starts. -/
theorem _root_.DispatchProof.HostArm.Ensues.launching {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64}
    {sel} {b c : Board} {ms : List Begun} (all : Ensues net node now sel b ms c) (sound : HostArm.Sound b)
    (counted : ∀ g ∈ b.senders.val, Windowed g) (old : StageIndexed joins b.senders.val.length b.stages.val b.index) {moved : Prop}
    (quiet : b.causes.causes.val = [] → ¬moved) : Launching net node now sel moved (tablesOf b) ms (tablesOf c) := by
  rcases all with ⟨none', rfl, rfl⟩ | ⟨_, all⟩
  · exact .inl ⟨quiet none', rfl, rfl⟩
  · exact .inr (all.launched sound counted old)

end DispatchProof.OnSpec
