import Proof.Dispatch.OnSpec.Stageless
import Proof.Dispatch.Open

/-! # Which shipped calls move the senders of a host

One event may move several senders: an acknowledgment moves its own sender, and the stages that
it completes start others. `Moved` lists the shipped calls that write a sender, each with the call
that ran. `Path` says that a list of senders went to another one by such calls only.
`host_moves` proves this for each call of the bodies of a run without Swift. So a fact that each of
these calls keeps holds for each sender in the whole run, and no other write is hidden. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Alarm (Alarms)

/-- The plan of the stages does not change, so a host never gets its first stage. -/
theorem Staged.planned {l l' : List (Option image.CollectiveStage)} (same : planned l' = planned l) (has : Staged l') : Staged l := by
  obtain ⟨s, mem⟩ := has
  have there : (some s).map plannedOf ∈ HostArm.planned l' := List.mem_map_of_mem mem
  rw [same] at there
  obtain ⟨o, mem, eq⟩ := List.mem_map.mp there
  cases o with
  | none => cases eq
  | some s => exact ⟨s, mem⟩

/-- **The senders `l` become `l'`**, each by a number of steps of `R`. -/
def Path (R : image.FlowGeneratorState → image.FlowGeneratorState → Prop) (l l' : List image.FlowGeneratorState) : Prop :=
  List.Forall₂ (Relation.ReflTransGen R) l l'

namespace Path

variable {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} {l m n : List image.FlowGeneratorState}

theorem refl (l : List image.FlowGeneratorState) : Path R l l := List.forall₂_same.mpr fun _ _ => .refl

theorem trans (one : Path R l m) (two : Path R m n) : Path R l n := by
  induction one generalizing n with
  | nil => cases two; exact .nil
  | cons h _ ih => cases two with | cons h' t => exact .cons (h.trans h') (ih t)

theorem set {i : Nat} {g g' : image.FlowGeneratorState} (at' : l[i]? = some g) (one : R g g') : Path R l (l.set i g') := by
  induction l generalizing i with
  | nil => simp at at'
  | cons h t ih =>
    cases i with
    | zero => obtain rfl : h = g := by simpa using at'
              exact .cons (.single one) (refl t)
    | succ i => exact .cons .refl (ih (by simpa using at'))

/-- What each step keeps holds for each sender after them. -/
theorem keeps (path : Path R l m) {P : image.FlowGeneratorState → Prop} (step : ∀ {g g'}, R g g' → P g → P g')
    (old : ∀ g ∈ l, P g) : ∀ g ∈ m, P g := by
  have one : ∀ {g g'}, Relation.ReflTransGen R g g' → P g → P g' := fun r h => by
    induction r with
    | refl => exact h
    | tail _ last ih => exact step last ih
  induction path with
  | nil => exact fun g mem => absurd mem List.not_mem_nil
  | cons h _ ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact one h (old _ List.mem_cons_self)
    · exact ih (fun g mem => old g (List.mem_cons_of_mem _ mem)) g mem

end Path

/-- The sender builds its packets when the card of its host takes it. -/
def QueuePair (g : image.FlowGeneratorState) : Prop :=
  (∃ r, g.kind = .Roce r) ∨ (∃ q, g.kind = .Hpcc q) ∨ ∃ q, g.kind = .Swift q

/-- Only a queue pair has a token for its place at the card. -/
theorem QueuePair.of_token {g : image.FlowGeneratorState} {token : event.PayloadId} (owned : scalar.card.token g = ok (some token)) :
    QueuePair g := by
  unfold scalar.card.token at owned
  unfold QueuePair
  cases kind : g.kind <;> simp [kind] at owned ⊢

/-- **The shipped calls that write a sender**, at the host with the state `k` and at the event `a`. -/
inductive Moved (k : HostArm.Kept) (a : Raw) : image.FlowGeneratorState → image.FlowGeneratorState → Prop
  /-- A TCP acknowledgment. -/
  | tcpAck {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {flow : image.FlowDescriptor} {g g' note}
      (route : scalar.image_flow k.net packet.flow = ok (.Ok flow))
      (step : scalar.tcp.feedback flow.dctcp a.target a.key packet.flow (heard flow.dctcp packet header) true g = ok (.Ok note, g')) :
      Moved k a g g'
  /-- New segments of a TCP sender, after an acknowledgment, a timeout or a start. -/
  | tcpSend {source g next sourced choice fill reserved plan g' next' sourced'}
      (step : scalar.tcp.prepare source g next sourced choice fill reserved = ok (.Ok plan, g', next', sourced')) : Moved k a g g'
  /-- The first segment of a TCP sender. -/
  | tcpFirst {d header g g' sourced sourced'}
      (step : scalar.tcp.initial a.target a.key.time_ns d header g sourced = ok (.Ok (), g', sourced')) : Moved k a g g'
  /-- A due TCP timer. -/
  | tcpExpire {hit g g'} (step : scalar.tcp.timeout g a.target a = ok (some hit, g')) : Moved k a g g'
  /-- The next packet of a constant source, when a packet of the source arrives. -/
  | constant {nodes d g next r g' next'} {arrives : a.kind = .PacketArrival} (count : nodes.val = k.net.nodes.val.length)
      (step : scalar.source.constant a.target nodes k.net.stop_time_ns a d g next = ok (.Ok r, g', next')) : Moved k a g g'
  /-- The tick of a rate source or of a DCQCN sender. -/
  | source {d g next sourced o g' next' total source} (step : SourceSteps k.net a d g next sourced o g' next' total source) :
      Moved k a g g'
  | cnp {flow g trace g'} (step : scalar.dcqcn.feedback a a.target flow g = ok (.Ok trace, g')) : Moved k a g g'
  /-- A feedback packet that the sender's transport does not use. -/
  | tallied {g : image.FlowGeneratorState} {count : U64} (one : count.val = g.feedback.arrivals.val + 1) :
      Moved k a g { g with feedback := { g.feedback with arrivals := count } }
  /-- A step of a queue pair: its frame, its tick, its timeout, or a reply. [PairSteps.lean](OnSpec/PairSteps.lean) says what it is. -/
  | pair {g g'} (was : QueuePair g) : Moved k a g g'
  /-- The end of a stage, at a pacing timer. -/
  | ends {message flow stage g g' signal way} (staged : ∀ s, stage = some s → Staged k.state.stages.val) (step : StageEnds message a.target a flow stage g g' signal way)
      {timer : a.kind = .PacingTimer} : Moved k a g g'
  /-- The start of a sender of a stage. -/
  | start {flow stage b m port g} (staged : Staged k.state.stages.val) (step : HostArm.Starts k.net a.target flow a.key.time_ns g stage b m port) :
      Moved k a g m.sender

variable {k : HostArm.Kept} {a : Raw}

theorem Moved.openings {b c : Board} {ms : List Begun}
    (has : Staged b.stages.val → Staged k.state.stages.val)
    (all : Openings k.net a.target a.key.time_ns b ms c) : Path (Moved k a) b.senders.val c.senders.val := by
  induction all with
  | done => exact .refl _
  | more one _ ih =>
    obtain ⟨_, place, _, _, g, _, _, stage, _, _, _, _, at', _, starts, set, _⟩ := one
    have staged := has ⟨_, List.mem_of_getElem? stage⟩
    refine Path.trans ?_ (ih fun _ => staged)
    rw [set]
    have := Path.set at' (Moved.start (k := k) staged starts)
    simpa using this

theorem Moved.ensues {b c : Board} {ms : List Begun}
    (has : Staged b.stages.val → Staged k.state.stages.val)
    (all : Ensues k.net a.target a.key.time_ns b ms c) : Path (Moved k a) b.senders.val c.senders.val := by
  rcases all with ⟨_, _, rfl⟩ | ⟨_, all⟩
  · exact .refl _
  · exact Moved.openings has all

theorem Moved.arrived {flow progress} {b c : Board} {ms : List Begun}
    (has : Staged b.stages.val → Staged k.state.stages.val)
    (all : Arrived k.net a.target a.key.time_ns flow progress b ms c) : Path (Moved k a) b.senders.val c.senders.val := by
  obtain ⟨_, _, _, counts, all⟩ := all
  obtain ⟨-, C, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) counts
  have := Moved.ensues (k := k) (fun is => has (Staged.planned (l := b.stages.val) C.same (by exact is))) all
  exact this

theorem Moved.pairEnds {net ack number origin bytes} {b c : Board} (ends : PairEnds net ack number origin bytes b c) :
    c.senders = b.senders ∧ planned c.stages.val = planned b.stages.val := by
  obtain ⟨_, _, ends⟩ := ends
  split at ends
  · rw [ends]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, run, rfl⟩ := ends
    obtain ⟨-, C, -, -⟩ := locally_completed (fixed := plannedOf) (fun _ _ => rfl) run
    exact ⟨rfl, C.same⟩

theorem Moved.pairStep {net packet last} {b c : Board} (step : PairStep net packet last b c) :
    planned c.stages.val = planned b.stages.val := by
  unfold PairStep at step
  split at step
  · rw [step]
  · exact (Moved.pairEnds step).2

theorem Moved.pairFollows {ended ack} {b c : Board} {ms : List Begun}
    (has : Staged b.stages.val → Staged k.state.stages.val)
    (all : PairFollows k.net a.target a.key.time_ns ended ack b ms c) : Path (Moved k a) b.senders.val c.senders.val := by
  unfold PairFollows at all
  split at all
  · obtain ⟨_, rfl⟩ := all; exact .refl _
  · obtain ⟨b1, ends, all⟩ := all
    rw [← (Moved.pairEnds ends).1]; exact Moved.ensues (fun is => has (is.planned (Moved.pairEnds ends).2)) all

set_option maxHeartbeats 1000000

/-- A TCP timer that is not due changes nothing. -/
theorem still_timer {g g' : image.FlowGeneratorState} {node : event.NodeId} {e : event.Event}
    (run : scalar.tcp.timeout g node e = ok (none, g')) : g' = g := by
  unfold scalar.tcp.timeout at run
  split at run
  all_goals try (cases same run; rfl)
  split at run
  · cases same run; rfl
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run; rfl
  split at run
  · cases same run; rfl
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run

/-- The scan for a due TCP timer changes at most the sender that has it. -/
theorem Path.expired_loop {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} {node : event.NodeId} {a : Raw}
    (one : ∀ {hit g g'}, scalar.tcp.timeout g node a = ok (some hit, g') → R g g') (gs : Slice image.FlowGeneratorState) (i : Usize)
    {found : Option (event.FlowId × U64 × scalar.TcpTransitionRecord)} {gs' : Slice image.FlowGeneratorState}
    (run : scalar.tcp.expire_loop gs node a i = ok (found, gs')) : Path R gs.val gs'.val := by
  rw [scalar.tcp.expire_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  · rename_i lt
    have slot : gs.val[i.val]? = some gs.val[i.val] := List.getElem?_eq_getElem lt
    have get : gs.index_mut_usize i = ok (gs.val[i.val], gs.set i) := by
      simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq, slot]
    simp only [get, bind_ok, uncurry] at run
    obtain ⟨⟨hit, g'⟩, due, run⟩ := bound run
    cases hit with
    | some hit =>
      simp only [core.option.Option.is_some, Option.isSome] at run
      cases same run
      rw [Slice.set_val_eq]
      exact Path.set slot (one due)
    | none =>
      have same' := still_timer due
      subst same'
      have : gs.set i gs.val[i.val] = gs := by rw [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]
      simp only [core.option.Option.is_some, Option.isSome] at run
      obtain ⟨j, add, run⟩ := bound run
      have next : j.val = i.val + 1 := by
        obtain ⟨j', add', step⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        cases same (add.symm.trans add'); exact step
      rw [this] at run
      exact Path.expired_loop one gs j run
  · cases same run; exact .refl _
termination_by gs.val.length - i.val
decreasing_by omega

theorem Moved.expired {found} {gs : Slice image.FlowGeneratorState}
    (run : scalar.tcp.expire k.state.generators.deref_mut.1 a.target a = ok (found, gs)) :
    Path (Moved k a) k.state.generators.val gs.val :=
  Path.expired_loop .tcpExpire _ _ run

variable {sent : Sent} {carried : Carried} {input : RoleState (family (Role HostArm.Kept)) .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}

/-- A sender table with one place written. -/
theorem Path.at {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} {l : alloc.vec.Vec image.FlowGeneratorState}
    {position : Usize} {g g' : image.FlowGeneratorState} (at' : l.val[position.val]? = some g) (one : R g g') :
    Path R l.val (l.set position g').val := by
  simpa using Path.set at' one

theorem Moved.follows {first : Plan HostArm.Kept} {slot : stage_index.HostStageSlot} {b c : Board} {ms : List Begun}
    (one : Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val b.senders.val)
    (two : Path (Moved input.privateState.rest a) b.senders.val c.senders.val) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      (withStarts first slot c ms).rest.state.generators.val := one.trans two

/-- Feedback moves its pair, and the stages that wait for the pair start others. -/
theorem Moved.pairs {hears : Hears}
    (one : ∀ {packet hops position g out},
      hears input.privateState.rest.net packet hops input.privateState.rest.state.roce_selective input.privateState.rest.state.pfc
        position g a out → QueuePair g)
    (does : pairReplies sent carried hears .host input a plan timer) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      plan.rest.state.generators.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, at', step, ⟨_, _, _, _, _, _, rfl⟩, _, rfl, starts, rfl, _⟩ := does
  exact Moved.follows (Path.at at' (.pair (one step))) (Moved.pairFollows id starts)

/-- **A packet from a link moves the senders of its host only by listed calls.** -/
theorem Moved.replies {HPCC : Bool} (does : hostReplies HPCC sent carried .host input a plan timer) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      plan.rest.state.generators.val := by
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact .refl _
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .refl _
  | tcpData =>
    obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
    cases takes
    exact Moved.follows (.refl _) (Moved.arrived id starts)
  | tcpAck =>
    obtain ⟨_, _, _, _, _, _, b', _, _, credits, ends, starts, rfl⟩ := does
    refine Moved.follows (b := { boardAfter input _ _ b'.causes with stages := b'.stages, index := b'.index }) ?_ (Moved.ensues (fun is => is.planned (Moved.pairStep ends)) starts)
    cases credits with
    | rests hears _ => exact Path.at hears.sender (.tcpAck hears.route hears.step)
    | sends hears _ _ _ prepares =>
      refine (Path.at hears.sender (.tcpAck hears.route hears.step)).trans (Path.at ?_ (.tcpSend prepares))
      simp [(List.getElem?_eq_some_iff.mp hears.sender).1]
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact Moved.follows (.refl _) (Moved.arrived id starts)
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
    rcases how with ⟨_, g, _, at', one, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact Path.at at' (.tallied one)
    · exact .refl _
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    exact Path.at at' (.cnp step)
  | roceFeedback => exact Moved.pairs (fun step => by obtain ⟨_, _, r, _, _, _, _, _, _, _, kind, _⟩ := step; exact .inl ⟨r, kind⟩) does
  | selectiveData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact Moved.follows (.refl _) (Moved.arrived id starts)
  | selectiveFeedback => exact Moved.pairs (fun step => by obtain ⟨_, _, r, _, _, _, _, _, _, _, _, kind, _⟩ := step; exact .inl ⟨r, kind⟩) does
  | hpccData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    exact Moved.follows (.refl _) (Moved.arrived id starts)
  | hpccFeedback => exact Moved.pairs (fun step => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kind, _⟩ := step; exact .inr (.inl ⟨_, kind⟩)) does.2
  | pause => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .refl _
  | credit => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .refl _
  | notice =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does
    obtain ⟨-, C, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) counts
    exact Moved.ensues (fun is => Staged.planned (l := input.privateState.rest.state.stages.val) C.same (by exact is)) starts

/-- **A pacing timer moves the senders only by listed calls.** -/
theorem Moved.paces {image : SimulationImage Rows} {timed : Nat → Option Content} 
    (timer : a.kind = .PacingTimer) (does : Paces image timed .host input a plan) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      plan.rest.state.generators.val := by
  obtain ⟨own, b, mark, does, rfl⟩ := does
  change Path _ _ b.state.generators.val
  cases does with
  | source _ _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
    exact Path.at at' (.source step)
  | compute _ _ _ _ does | message _ _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, at', ends, counts, _, starts, rfl, _⟩ := does
    obtain ⟨-, C, -, -⟩ := locally_completed (fixed := plannedOf) (fun _ _ => rfl) counts
    exact (Path.at at' (.ends (timer := timer) (fun s is => ⟨s, joined_mem is⟩) ends)).trans
      (Moved.ensues (fun is => Staged.planned (l := input.privateState.rest.state.stages.val) C.same (by exact is)) starts)

/-- **A packet at its source moves the senders only by listed calls.** -/
theorem Moved.injects {brings : Raw → Seen} {marks : Mark} (arrives : a.kind = .PacketArrival)
    (does : Injects brings marks carried .host input a plan) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      plan.rest.state.generators.val := by
  obtain ⟨_, _, b, _, does, rfl⟩ := does
  change Path _ _ b.state.generators.val
  cases does with
  | preloaded => exact .refl _
  | constant _ _ at' size step _ stored => simp only [stored]; exact .set at' (.constant (arrives := arrives) size step)
  | tcp _ _ at' first _ _ prepares _ stored =>
    simp only [stored]
    have one := Path.set (R := Moved input.privateState.rest a) at' (.tcpFirst first)
    have two := Path.set (R := Moved input.privateState.rest a)
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1) (.tcpSend prepares)
    rw [List.set_set] at two
    exact one.trans two

/-- **The timer of a pair moves no other sender.** -/
theorem Moved.alarms {image : SimulationImage Rows} {flowOf : Raw → Nat} {qp : Qp} {h : model.TransitionHandler} {id slot : Nat} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    {input : RoleState Rows .host}
    (one : ∀ {flow position g new},
      qp input.privateState.rest.net flow input.privateState.rest.state.roce_selective position g a (some new) → QueuePair g)
    (call : Alarms image (Renews flowOf qp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      res.nextState.privateState.rest.state.generators.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, _, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨_, _, _, _, out, _, _, _, at', step, how⟩ := renews
  cases out with
  | none => obtain ⟨rfl, _⟩ := how; exact .refl _
  | some new =>
    obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := how
    exact Path.at at' (.pair (one step))

/-- The two timers of a queue pair serve no other sender. -/
theorem QueuePair.of_timeout {net : image.SimulationImage} {flow sel position g a out} (step : anyQp net flow sel position g a out) :
    QueuePair g := by
  rcases step with ⟨_, r, kind, _⟩ | ⟨r, _, _, kind, _⟩ | ⟨q, kind, _⟩ | ⟨q, kind, _⟩
  exacts [.inl ⟨r, kind⟩, .inl ⟨r, kind⟩, .inr (.inl ⟨q, kind⟩), .inr (.inr ⟨q, kind⟩)]

theorem QueuePair.of_tick {net : image.SimulationImage} {flow sel position g a out} (step : tickQp net flow sel position g a out) :
    QueuePair g := by
  obtain ⟨_, _, _, _, _, run, _⟩ := step
  unfold scalar.host.pair.tick at run
  cases kind : g.kind <;> simp only [kind] at run
  case Roce r => exact .inl ⟨r, kind⟩
  case Hpcc q => exact .inr (.inl ⟨q, kind⟩)
  case Swift q => exact .inr (.inr ⟨q, kind⟩)
  all_goals obtain ⟨_, _, run⟩ := bound run; cases same run

/-- **A timeout moves the senders only by listed calls.** -/
theorem Moved.timeouts (does : TcpTimeout.Timeouts input a plan) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      plan.rest.state.generators.val := by
  cases does with
  | stale => exact .refl _
  | due R =>
    refine (Moved.expired R.expires).trans ?_
    have := Path.set (R := Moved input.privateState.rest a) R.sender (.tcpSend R.prepares)
    rw [← R.stores] at this
    exact this

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- The model has each kind of event of the engine. -/
private theorem raised {k k' : event.EventKind} (same : EventProof.kind k' = EventProof.kind k) : k = k' := by
  cases k <;> cases k' <;> simp_all [EventProof.kind]

/-- **Each step of a host moves its senders only by listed calls.** -/
theorem host_moves {input : RoleState Rows .host} {h : model.TransitionHandler} {id slot : Nat} {mark : Bool} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
      res.nextState.privateState.rest.state.generators.val := by
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; rfl
  have complete : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩; rfl
  have ready : Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Path (Moved input.privateState.rest a) input.privateState.rest.state.generators.val
        res.nextState.privateState.rest.state.generators.val := by
    rintro (⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ | ⟨_, call⟩)
    · rw [call.result]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, sending, _, rfl⟩ := call.does
      exact Path.at sending.sender (.pair (.of_token sending.owned))
    · rw [serve call]; exact .refl _
  cases h with
  | HostTxReady => exact ready call
  | SwitchTxReady => exact ready call
  | HostTxComplete => rw [complete call]; exact .refl _
  | SwitchTxComplete => rw [complete call]; exact .refl _
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]; exact Moved.injects (raised (congrArg Prod.snd call.branch)) call.does
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact Moved.alarms .of_timeout call
    · rw [call.result]; exact Moved.timeouts call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]; exact Moved.replies call.does
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact Moved.alarms .of_tick call
    · rw [call.result]; exact Moved.paces (raised (congrArg Prod.snd call.branch)) call.does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end DispatchProof.OnSpec
