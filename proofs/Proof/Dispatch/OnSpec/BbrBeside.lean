import Proof.Dispatch.OnSpec.BbrLaunch
import Proof.Dispatch.OnSpec.NsccPlace
import Proof.Dispatch.OnSpec.FalconQueued

/-! # The parts of an event that are no step of the flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Nscc (hostFrame)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {f : Frame Rows} {b b' : Book}
  {node : NodeDescriptor} {gens gens' : List image.FlowGeneratorState} {o o' : Scores} {stages stages' : Records}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g g' : image.FlowGeneratorState}

/-- A table with SACK keeps the senders that are written into it. -/
theorem scores_rescored {table : image.TcpReceivers} (mode : ∃ t, table = .WithSack t) (some' : o ≠ none) : scores (rescored o table) = o := by
  obtain ⟨t, rfl⟩ := mode
  cases o with
  | none => exact absurd rfl some'
  | some o => rfl

theorem Sends.tables (old : Sends p m b gens o stages) : o ≠ none := by
  obtain ⟨_, _, _, _, _, _, _, board, _⟩ := old
  rintro rfl
  cases board

theorem mode_same {t t' : image.TcpReceivers} (same : receiverSide t' = receiverSide t) (mode : ∃ table, t = .WithSack table) :
    ∃ table, t' = .WithSack table := by
  obtain ⟨table, rfl⟩ := mode
  cases t' with
  | Plain => cases same
  | WithSack table => exact ⟨table, rfl⟩

/-! ## The answers in the queue -/

/-- Only the options of queued packets count. -/
theorem Queued.congr {awake : Prop} {rows rows' : Nat → Option image.SackReply} {q : List Seen} (old : Queued p awake rows q)
    (same : ∀ time d, some (time, d) ∈ q → rows' d.id.val = rows d.id.val) : Queued p awake rows' q := by
  intro time d mem
  rw [same time d mem]
  exact old time d mem

/-- An answer is no data of the flow. -/
def Quiet (p : Flow) (awake : Prop) (d : image.PacketDescriptor) (row : Option image.SackReply) : Prop :=
  Travels p awake d row ∧ ¬mine p d = true

theorem Quiet.foreign {awake : Prop} {d : image.PacketDescriptor} {row : Option image.SackReply} (off : d.flow ≠ p.flow) : Quiet p awake d row :=
  ⟨.foreign off, fun is => off (mine_iff.mp is).1⟩

theorem Quiet.other {awake : Prop} {d : image.PacketDescriptor} {row : Option image.SackReply} (off : ¬Tells d.kind) : Quiet p awake d row :=
  ⟨.quiet off, fun is => off (by obtain ⟨_, _, kind⟩ := mine_iff.mp is; rw [kind]; trivial)⟩

theorem Quiet.unmarked {awake : Prop} {d : image.PacketDescriptor} {row : Option image.SackReply} (old : Quiet p awake d row) :
    Quiet p awake { d with ecn_marked := false } row := old

/-! ## The events of the other timers -/

theorem Calm.other {op : scalar.ChildEmission} (off : op.kind ≠ .PacingTimer) : Calm p op := fun is => absurd is off

theorem calm_wakes {out : Option (image.PacketDescriptor × Bool)} : ∀ op ∈ HostArm.wakes a out, Calm p op := by
  intro op mem
  unfold HostArm.wakes at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; exact .other nofun
  · cases mem

theorem calm_issues {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} : ∀ op ∈ TcpSend.issues a timer ready, Calm p op := by
  intro op mem
  cases timer <;> cases ready <;> simp [TcpSend.issues] at mem <;> (try rcases mem with rfl | rfl) <;> (try subst mem) <;> exact .other nofun

theorem calm_asks {node : event.NodeId} {token : event.PayloadId} {tick deadline : Option U64} (off : token ≠ p.token) :
    ∀ op ∈ HostArm.asks node token tick deadline, Calm p op := by
  intro op mem
  cases tick <;> cases deadline <;> simp [HostArm.asks] at mem <;> (try rcases mem with rfl | rfl) <;> (try subst mem) <;> exact fun _ => off

theorem calm_reaction {o : Reaction} {ready : Option event.PayloadId} (off : o.token ≠ p.token) : ∀ op ∈ reactionOps a o ready, Calm p op := by
  intro op mem
  refine (List.mem_append.mp mem).elim (calm_asks off op) fun mem => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  exact .other nofun

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

/-- The timers of a queue pair have another packet. -/
theorem pairToken {i : Nat} (at' : input.privateState.rest.state.generators.val[i]? = some g) {token : event.PayloadId}
    (is : tokenIn (fixedOf g) = some token) : token ≠ p.token := c.position.alone.pair c.now (List.mem_of_getElem? at') is

/-- A sender of another flow is at another position. -/
theorem elsewhere {i : Nat} (at' : input.privateState.rest.state.generators.val[i]? = some g) (off : g.flow ≠ p.flow)
    (home : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source) : i ≠ p.place := by
  rintro rfl
  obtain ⟨_, there, own⟩ := c.loc.has home
  cases at'.symm.trans there
  exact off own

/-- A sender of another transport has another flow. -/
theorem transport {i : Nat} (at' : input.privateState.rest.state.generators.val[i]? = some g) (off : ∀ t, g.kind ≠ .Tcp t) : g.flow ≠ p.flow := by
  intro own
  obtain ⟨_, _, t, kind⟩ := c.loc.unique at' own
  exact off t kind

/-- **A call that writes at most one sender, of another flow.** Packets of other flows, or answers, join the queue. The call may write a receiver. -/
theorem aside (other : Else run p id slot a input) {k : HostArm.Kept} {w : List Seen} {ids : List Nat} {ds : List image.PacketDescriptor} {asks : List scalar.ChildEmission}
    (sender : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source →
      Stays p input.privateState.rest.state.generators.val k.state.generators.val)
    (tables : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → Aside p.flow (scores input.privateState.rest.state.tcp_receivers) (scores k.state.tcp_receivers))
    (stages : k.state.stages = input.privateState.rest.state.stages)
    (receiver : Hearing p k.state.tcp_receivers) (mode : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → ∃ table, k.state.tcp_receivers = .WithSack table)
    (options : ∀ time d, some (time, d) ∈ input.privateState.waiting → k.options d.id.val = input.privateState.rest.options d.id.val)
    (waits : w = (HostArm.line a.key.time_ns (ids, input.privateState.waiting) ds).2)
    (answers : ∀ d ∈ ds, Quiet p b.awake d (k.options d.id.val)) (calm : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → ∀ op ∈ asks, Calm p op) :
    MovedTo run p u b id slot a input k w asks := by
  refine ⟨⟨_, other.means, _, _, .still, fun _ => rfl, fun home _ => calm home, fun _ => ⟨fun home => ?_, ?_, fun _ => ?_⟩⟩, receiver, mode⟩
  · refine ((c.old.sender home).retain (sender home) (tables home) ?_).moves c.step (other.departs mark)
    rw [stages]
  · rw [waits]
    have start : Queued p b.awake k.options input.privateState.waiting := c.old.queue.congr options
    clear waits
    generalize input.privateState.waiting = q at start
    induction ds generalizing ids q with
    | nil => exact start
    | cons d ds ih =>
      refine ih (fun d mem => answers d (List.mem_cons_of_mem _ mem)) (ids := (HostArm.enter a.key.time_ns (ids, q) d).1) _ fun time pkt mem => ?_
      rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
      · cases eq; exact (answers d List.mem_cons_self).1
      · exact start time pkt mem
  · rw [waits]
    exact Sent.line (l := (ids, input.privateState.waiting)) .rest fun d mem => (answers d mem).2

/-- The same, when the call writes no receiver. -/
theorem beside (other : Else run p id slot a input) {k : HostArm.Kept} {w : List Seen} {ids : List Nat} {ds : List image.PacketDescriptor} {asks : List scalar.ChildEmission}
    (sender : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source →
      Stays p input.privateState.rest.state.generators.val k.state.generators.val)
    (tables : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → Aside p.flow (scores input.privateState.rest.state.tcp_receivers) (scores k.state.tcp_receivers))
    (stages : k.state.stages = input.privateState.rest.state.stages)
    (receiver : receiverSide k.state.tcp_receivers = receiverSide input.privateState.rest.state.tcp_receivers)
    (options : ∀ time d, some (time, d) ∈ input.privateState.waiting → k.options d.id.val = input.privateState.rest.options d.id.val)
    (waits : w = (HostArm.line a.key.time_ns (ids, input.privateState.waiting) ds).2)
    (answers : ∀ d ∈ ds, Quiet p b.awake d (k.options d.id.val)) (calm : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → ∀ op ∈ asks, Calm p op) :
    MovedTo run p u b id slot a input k w asks :=
  c.aside other sender tables stages (c.old.receiver.congr receiver) (fun home => mode_same receiver (c.mode home)) options waits answers calm

omit c in
/-- The tables before the stages start, from those after the last start. -/
theorem _root_.DispatchProof.OnSpec.Feeds.tokens {net : image.SimulationImage} {host : event.NodeId} {now : U64} {sel side flow action} {t t' : Tables} {ms : List Begun}
    (all : Feeds net host now sel side flow action t ms t') :
    (∀ g ∈ t.senders, ∃ g' ∈ t'.senders, tokenIn (fixedOf g') = tokenIn (fixedOf g)) ∧ tickersOf t'.port.boards = tickersOf t.port.boards := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | starts⟩ := all
  · exact ⟨fun g mem => ⟨g, mem, rfl⟩, rfl⟩
  have loop : ∀ {t t' : Tables} {ms}, Launched net host now sel t ms t' →
      (∀ g ∈ t.senders, ∃ g' ∈ t'.senders, tokenIn (fixedOf g') = tokenIn (fixedOf g)) ∧ tickersOf t'.port.boards = tickersOf t.port.boards := by
    intro t t' ms all
    induction all with
    | done => exact ⟨fun g mem => ⟨g, mem, rfl⟩, rfl⟩
    | @more t t' m ms i g s port _ _ at' _ start _ _ ih =>
      refine ⟨fun g₀ mem => ?_, ih.2.trans (launch_tickers start)⟩
      obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp mem
      by_cases eq : i = j
      · subst j
        cases at'.symm.trans there
        obtain ⟨g', inside, same⟩ := ih.1 m.sender (List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1))
        exact ⟨g', inside, same.trans (launch_token start)⟩
      · exact ih.1 g₀ (List.mem_of_getElem? (by rw [List.getElem?_set_ne eq, there]))
  have := loop starts; exact this

/-- **The stages count and start** after the plan `first`. -/
theorem started {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {board : Board} {ms : List Begun} {sel side flow action}
    (loc : Rests p ⟨id, .host, slot⟩ (first.rest.after i board)) (ops : ∀ op ∈ ms.flatMap Begun.ops, Arises u op)
    (feeds : Feeds run.net a.target a.key.time_ns sel side flow action (tablesOf (boardAfter input first i)) ms (tablesOf board))
    (grows : input.privateState.rest.state.next_payload_seq.val ≤ first.rest.state.next_payload_seq.val)
    (mid : Located p ⟨id, .host, slot⟩ first.rest.state.generators.val → MovedTo run p u b id slot a input first.rest first.waiting first.ops) :
    MovedTo run p u b id slot a input (first.rest.after i board) board.port.queue.2 (first.ops ++ ms.flatMap Begun.ops) := by
  have prev := Located.fed (t' := tablesOf board) loc.toLocated feeds
  obtain ⟨⟨κ, means, progress⟩, receiver, mode⟩ := mid prev
  have safe : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → Safe p a.target.val run.net.nodes.val.length (tablesOf (boardAfter input first i)) := by
    intro home
    obtain ⟨kept, tickers⟩ := feeds.tokens
    refine ⟨fun g mem token is => ?_, fun k mem => ?_, fun q above => ?_⟩
    · obtain ⟨g', inside, same⟩ := kept g mem
      exact loc.pairs g' inside token (same.trans is)
    · refine loc.departs k ?_
      change k ∈ tickersOf (scores (rescored board.port.boards first.rest.state.tcp_receivers))
      rw [← tickers] at mem
      rw [scores_rescored (o := board.port.boards) (mode home) (by rintro none'; rw [show (tablesOf board).port.boards = none from none'] at mem; cases mem)]
      exact mem
    · rw [show a.target.val = id from c.step.owner, c.size]
      exact c.spent q (grows.trans above)
  obtain ⟨b', out, rule, away, calm, told⟩ := Progress.fed (t := tablesOf (boardAfter input first i)) (t' := tablesOf board) progress safe c.step rfl
    (fun home => c.step.owner.trans (congrArg NodeDescriptor.id home)) loc.toLocated feeds ops
  refine ⟨⟨κ, means, b', out, rule, away, calm, fun on => ?_⟩, receiver.congr (receiverSide_rescored ..), fun home => mode_same (receiverSide_rescored ..) (mode home)⟩
  obtain ⟨sends, queue, sent⟩ := told on
  refine ⟨fun home => ?_, queue, sent⟩
  have sends := sends home
  change Sends p u b' board.senders.val (scores (rescored board.port.boards first.rest.state.tcp_receivers)) board.stages.val
  rw [scores_rescored (o := board.port.boards) (mode home) sends.tables]
  exact sends

theorem fed {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {board : Board} {ms : List Begun} {sel side flow action}
    (loc : Rests p ⟨id, .host, slot⟩ (withStarts first i board ms).rest)
    (ops : ∀ op ∈ (withStarts first i board ms).ops, Arises u op)
    (feeds : Feeds run.net a.target a.key.time_ns sel side flow action (tablesOf (boardAfter input first i)) ms (tablesOf board))
    (grows : input.privateState.rest.state.next_payload_seq.val ≤ first.rest.state.next_payload_seq.val)
    (mid : Located p ⟨id, .host, slot⟩ first.rest.state.generators.val → (∀ op ∈ first.ops, Arises u op) →
      MovedTo run p u b id slot a input first.rest first.waiting first.ops) :
    MovedTo run p u b id slot a input (withStarts first i board ms).rest (withStarts first i board ms).waiting (withStarts first i board ms).ops :=
  c.started loc (fun op mem => ops op (List.mem_append_right _ mem)) feeds grows fun prev => mid prev fun op mem => ops op (List.mem_append_left _ mem)

/-- The options of the queue after an answer. -/
theorem options_answered {out : List image.PacketDescriptor} {blocks : Option image.SackReply}
    (label : ∀ d ∈ out, blocks ≠ none → d.id.val = idOf run.image.nodes.length a.target.val input.privateState.rest.state.next_payload_seq.val) :
    ∀ time d, some (time, d) ∈ input.privateState.waiting →
      moved input.privateState.rest.options (out.map (·.id.val)) blocks d.id.val = input.privateState.rest.options d.id.val := by
  intro time d mem
  cases blocks with
  | none => rfl
  | some v =>
    refine ite_eq_right fun inside => ?_
    obtain ⟨d', mem', same⟩ := List.mem_map.mp inside
    exact Falcon.queued_before c.step c.small mem (same.symm.trans (label d' mem' (by simp)))

end AtCall

end DispatchProof.OnSpec.Bbr
