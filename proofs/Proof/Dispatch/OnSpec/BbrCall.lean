import Proof.Dispatch.OnSpec.BbrAside
import Proof.Dispatch.OnSpec.NsccCall

/-! # One event of a host, seen from one flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SackSpec (Segment)
open Nscc (hostFrame)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {f : Frame Rows} {b b' : Book}
  {node : NodeDescriptor} {gens gens' : List image.FlowGeneratorState} {o o' : Scores} {stages stages' : Records}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}

/-! ## The one sender -/

/-- The host and the position of the sender are those of the flow, and it is a sender of TCP. -/
structure Located (p : Flow) (node : NodeDescriptor) (gens : List image.FlowGeneratorState) : Prop where
  unique : ∀ {i g}, gens[i]? = some g → g.flow = p.flow → node = p.source ∧ i = p.place ∧ ∃ t, g.kind = .Tcp t
  has : node = p.source → ∃ g, gens[p.place]? = some g ∧ g.flow = p.flow

/-- **No other timer of the image has the packet of the departure events of the flow.** -/
structure Alone (net : image.SimulationImage) (p : Flow) : Prop where
  pairs : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, tokenIn (fixedOf g) ≠ some p.token
  departs : ∀ s ∈ net.host_states.val, ∀ k ∈ tickersOf (scores s.tcp_receivers), k.2 = p.token → k.1 = p.flow
  drains : ∀ s ∈ net.host_states.val, p.token ∉ (receiversOf s).fixed.2.1
  acks : ∀ s ∈ net.host_states.val, p.token ∉ (receiversOf s).fixed.2.2

/-- What the first image says of the flow. -/
structure Placed (run : Setting HeapT M A Y) (p : Flow) : Prop where
  member : p.source ∈ run.image.nodes
  host : p.source.kind = .host
  slot : ∃ initial g t, run.net.host_states.val[p.source.stateSlot]? = some initial ∧
    initial.generators.val[p.place]? = some g ∧ g.flow = p.flow ∧ g.kind = .Tcp t
  one : OneSender run.net
  owned : ExactStateOwnership run.image
  single : UniqueNodeIds run.image
  pin : Pin run p
  alone : Alone run.net p
  initial : p.token.val ∈ initialPayloadIds run.image

namespace Alone

variable {net : image.SimulationImage} {k : HostArm.Kept}

theorem pair (alone : Alone net p) (now : OccursAt net slot k) {g : image.FlowGeneratorState} (mem : g ∈ k.state.generators.val) {token : event.PayloadId}
    (is : tokenIn (fixedOf g) = some token) : token ≠ p.token := by
  rintro rfl
  obtain ⟨s, first⟩ := now.host
  obtain ⟨g₀, was, same⟩ := List.mem_map.mp (now.fixed first ▸ List.mem_map_of_mem mem)
  exact alone.pairs s (List.mem_of_getElem? first) g₀ was (same ▸ is)

private theorem other (now : OccursAt net slot k) : ∃ s, net.host_states.val[slot]? = some s ∧
    tickersOf (scores k.state.tcp_receivers) = tickersOf (scores s.tcp_receivers) ∧ (receiversOf k.state).fixed = (receiversOf s).fixed := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have rows := congrArg (·[slot]?) still.tickers
  have replies := congrArg (·[slot]?) still.replies
  simp only [HostArm.others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at rows replies
  obtain ⟨s₀, first, same⟩ := Option.map_eq_some_iff.mp rows.symm
  obtain ⟨s₁, first', same'⟩ := Option.map_eq_some_iff.mp replies.symm
  obtain rfl := Option.some.inj (first.symm.trans first')
  refine ⟨s₀, first, ?_, ?_⟩
  · rw [state]
    change tickersOf (scores (withoutOptions s.tcp_receivers)) = _
    rw [scores_withoutOptions]; exact same.symm
  · rw [state, receivers_erased]; exact same'.symm

theorem depart (alone : Alone net p) (now : OccursAt net slot k) {t : event.FlowId × event.PayloadId} (mem : t ∈ tickersOf (scores k.state.tcp_receivers))
    (is : t.2 = p.token) : t.1 = p.flow := by
  obtain ⟨s, first, same, _⟩ := other now
  exact alone.departs s (List.mem_of_getElem? first) t (same ▸ mem) is

theorem drain (alone : Alone net p) (now : OccursAt net slot k) {t : image.SwiftReceiverState} (mem : t ∈ (receiversOf k.state).swift) :
    t.drain_timer_payload ≠ p.token := by
  obtain ⟨s, first, _, same⟩ := other now
  intro is
  refine alone.drains s (List.mem_of_getElem? first) ?_
  rw [← same, ← is]
  exact List.mem_map_of_mem mem

theorem ack (alone : Alone net p) (now : OccursAt net slot k) {t : event.FlowId × falcon.FalconReceiver} (mem : t ∈ (receiversOf k.state).falcon) :
    t.2.ack_timer_payload ≠ p.token := by
  obtain ⟨s, first, _, same⟩ := other now
  intro is
  refine alone.acks s (List.mem_of_getElem? first) ?_
  rw [← same, ← is]
  exact List.mem_map_of_mem (f := fun r : event.FlowId × falcon.FalconReceiver => r.2.ack_timer_payload) mem

end Alone

/-- An event of another node is no departure event of the flow. -/
theorem Placed.other (known : Placed run p) (step : Crossing run m f u) (off : f.node ≠ p.source) :
    Other p f.parent := fun home => absurd (List.inj_on_of_nodup_map known.single step.member known.member (step.owner.symm.trans home)) off

/-- Another node asks for no departure event of the flow. -/
theorem Placed.quiet (known : Placed run p) (step : Crossing run m f u) (off : f.node ≠ p.source) : ∀ e ∈ f.result.children, Other p e := by
  intro e child home _ same
  refine step.links e child (fun here => off ?_) ?_
  · exact List.inj_on_of_nodup_map known.single step.member known.member (here.symm.trans home)
  · rw [same, known.pin.ticks]; rfl

theorem Placed.located (known : Placed run p) {k : HostArm.Kept}
    (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes) (now : OccursAt run.net slot k) :
    Located p ⟨id, .host, slot⟩ k.state.generators.val := by
  obtain ⟨initial, g₀, t, first, at₀, flow, kind⟩ := known.slot
  have fixed : ∀ {i : Nat} {g : image.FlowGeneratorState}, k.state.generators.val[i]? = some g → ∀ s₀, run.net.host_states.val[slot]? = some s₀ →
      ∃ g', s₀.generators.val[i]? = some g' ∧ fixedOf g' = fixedOf g := by
    intro i g here s₀ src
    have same := congrArg (·[i]?) (now.fixed src)
    simp only [List.getElem?_map, here, Option.map_some] at same
    obtain ⟨g', there, eq⟩ := Option.map_eq_some_iff.mp same.symm
    exact ⟨g', there, eq⟩
  constructor
  · intro i g here own
    obtain ⟨s, src⟩ := now.host
    obtain ⟨prev, was, same⟩ := fixed here s src
    obtain ⟨slotEq, place⟩ := known.one src first was at₀ ((congrArg Prod.fst same).trans (own.trans flow.symm))
    have source := sole known.owned mem known.member ⟨known.host.symm, slotEq⟩
    subst i
    rw [slotEq, first] at src
    cases src
    cases was.symm.trans at₀
    exact ⟨source, rfl, tcp_fixed same.symm kind⟩
  · intro source
    have eq : slot = p.source.stateSlot := congrArg NodeDescriptor.stateSlot source
    rw [← eq] at first
    obtain ⟨g, at', same, _⟩ := now.after first at₀
    exact ⟨g, at', same.trans flow⟩

theorem Placed.around (known : Placed run p) (step : Crossing run m (hostFrame id slot a mark input res) u) :
    Located p ⟨id, .host, slot⟩ input.privateState.rest.state.generators.val ∧
    Located p ⟨id, .host, slot⟩ res.nextState.privateState.rest.state.generators.val := by
  obtain ⟨_, before⟩ := step.source
  obtain ⟨_, after⟩ := step.result
  have here : input = m.localState ⟨id, .host, slot⟩ := step.input
  have next : u.localState ⟨id, .host, slot⟩ = res.nextState := step.here
  rw [here, ← next]
  exact ⟨known.located step.member (occurs before step.member), known.located step.member (occurs after step.member)⟩

/-! ## The data in a queue -/

/-- A data packet of the flow. -/
def mine (p : Flow) (d : image.PacketDescriptor) : Bool :=
  decide (d.flow = p.flow) && (match d.kind with | .TcpData _ => true | _ => false)

theorem mine_iff {d : image.PacketDescriptor} : mine p d = true ↔ d.flow = p.flow ∧ ∃ h, d.kind = .TcpData h := by
  unfold mine
  cases d.kind <;> simp

theorem datas_cons {x : Seen} {w : List Seen} : datas p (x :: w) = ((x.map (·.2)).toList.filter (mine p)) ++ datas p w := by
  unfold datas
  cases x with
  | none => rfl
  | some x => simp only [List.filterMap_cons, Option.map_some, Option.toList_some]; rw [← List.singleton_append, List.filter_append]; rfl

theorem datas_line {time : U64} : ∀ {ds : List image.PacketDescriptor} {l : List Nat × List Seen},
    (datas p (line time l ds).2).Perm (datas p l.2 ++ (ds.map fun d => { d with ecn_marked := false }).filter (mine p))
  | [], l => by simp [line]
  | d :: ds, l => by
    refine (datas_line (ds := ds) (l := enter time l d)).trans ?_
    have one : (datas p (enter time l d).2).Perm (([{ d with ecn_marked := false }].filter (mine p)) ++ datas p l.2) := by
      have perm := List.perm_insertIdx (some (some time.val, { d with ecn_marked := false })) l.2 (spot_le d time l.2)
      refine ((perm.filterMap _).filter _).trans ?_
      change (datas p (_ :: _)).Perm _
      rw [datas_cons]; rfl
    refine (one.append_right _).trans ?_
    rw [List.map_cons, ← List.singleton_append (l := ds.map _), List.filter_append, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem Sent.perm {now : Nat} {before after after' : List Seen} {out : List Segment} (old : Sent p now before out after)
    (same : (datas p after').Perm (datas p after)) : Sent p now before out after' := by
  obtain ⟨kept, made, sub, bears, perm⟩ := old
  exact ⟨kept, made, sub, bears, same.trans perm⟩

/-- Packets of other flows, and answers, are no data of the flow. -/
theorem Sent.line {now : Nat} {before : List Seen} {l : List Nat × List Seen} {out : List Segment} {time : U64} {ds : List image.PacketDescriptor}
    (old : Sent p now before out l.2) (off : ∀ d ∈ ds, ¬mine p d = true) : Sent p now before out (HostArm.line time l ds).2 := by
  refine old.perm (datas_line.trans ?_)
  rw [List.filter_eq_nil_iff.mpr, List.append_nil]
  intro d mem
  obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
  exact off d inside

/-- The packets of a step of the flow. -/
theorem Sent.made {now : Nat} {l : List Nat × List Seen} {out : List Segment} {time : U64} {ds : List image.PacketDescriptor} {before : List Seen}
    (old : Sent p now before [] l.2) (bears : List.Forall₂ (Bears p now) out ds) : Sent p now before out (HostArm.line time l ds).2 := by
  obtain ⟨kept, made, sub, none', perm⟩ := old
  cases none'
  refine ⟨kept, ds, sub, bears, datas_line.trans ?_⟩
  have all : ∀ {out : List Segment} {ds : List image.PacketDescriptor}, List.Forall₂ (Bears p now) out ds →
      (ds.map fun d => { d with ecn_marked := false }).filter (mine p) = ds := by
    intro out ds bears
    induction bears with
    | nil => rfl
    | @cons x d _ _ one _ ih =>
      obtain ⟨flow, ecn, _, h, kind, _⟩ := one
      have clean : { d with ecn_marked := false } = d := by rw [← ecn]
      rw [List.map_cons, clean, List.filter_cons, ite_eq_left (mine_iff.mpr ⟨flow, h, kind⟩), ih]
  rw [all bears]
  exact (perm.trans (by rw [List.append_nil])).append_right _

theorem Queued.line {awake : Prop} {rows : Nat → Option image.SackReply} {time : U64} : ∀ {ds : List image.PacketDescriptor} {l : List Nat × List Seen},
    Queued p awake rows l.2 → (∀ d ∈ ds, ∀ row, Travels p awake d row) → Queued p awake rows (HostArm.line time l ds).2
  | [], _, old, _ => old
  | d :: ds, l, old, made => by
    refine Queued.line (ds := ds) (l := enter time l d) (fun time pkt mem => ?_) fun pkt mem => made pkt (List.mem_cons_of_mem _ mem)
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
    · cases eq; exact made d List.mem_cons_self _
    · exact old time pkt mem

/-! ## Part of an event -/

/-- The host asks for no departure event of the flow. -/
def Calm (p : Flow) (op : scalar.ChildEmission) : Prop := op.kind = .PacingTimer → op.payload ≠ p.token

/-- **What the book says after a part of the event.** `before` is the queue before the event, and `asks` are the events that the host has asked
    for. A list of stages can start, but at most one of the starts is that of this flow. -/
def Progress (p : Flow) (now : Nat) (κ : Cause) (u : MachineState Rows) (node : NodeDescriptor) (b : Book) (before : List Seen)
    (gens : List image.FlowGeneratorState) (o : Scores) (stages : Records) (rows : Nat → Option image.SackReply) (w : List Seen)
    (asks : List scalar.ChildEmission) : Prop :=
  ∃ b' out, Rule p now κ b out b' ∧ (node ≠ p.source → b' = b) ∧ (node = p.source → b' = .asleep → ∀ op ∈ asks, Calm p op) ∧ (b' ≠ .over →
    (node = p.source → Sends p u b' gens o stages) ∧ Queued p b'.awake rows w ∧ (node = p.source → Sent p now before out w))

/-- The event list has what the host asks for. -/
def Arises (u : MachineState Rows) (op : scalar.ChildEmission) : Prop :=
  ∃ e ∈ u.pending, e.target = op.target.val ∧ e.kind = kind op.kind ∧ e.payload = op.payload.val ∧ e.key.timeNs = op.time_ns.val

/-- What each host state of the run says of the flow: its place, and no other timer has the packet of its departure events. -/
structure Rests (p : Flow) (node : NodeDescriptor) (k : HostArm.Kept) : Prop extends Located p node k.state.generators.val where
  pairs : ∀ g ∈ k.state.generators.val, ∀ token, tokenIn (fixedOf g) = some token → token ≠ p.token
  departs : ∀ t ∈ tickersOf (scores k.state.tcp_receivers), t.2 = p.token → t.1 = p.flow

/-- The cut of a host event in the run. -/
structure AtCall (run : Setting HeapT M A Y) (p : Flow) (m u : MachineState Rows) (b : Book)
    (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  step : Crossing run m (hostFrame id slot a mark input res) u
  before : (history run p).At m b
  on : b ≠ .over
  position : Placed run p
  small : id < run.image.nodes.length
  size : run.net.nodes.val.length = run.image.nodes.length
  listed : Listed run.image run.values.identity
  joined : Joined run.net
  controlled : Controlled run.net
  staffed : Staffed run.net
  stands : HostStands run.net input.privateState.rest
  heeds : Heeds run a input.privateState.rest
  listens : Listens run.net input.privateState.rest.state.tcp_receivers

/-- The host after a part of the event. -/
structure MovedTo (run : Setting HeapT M A Y) (p : Flow) (u : MachineState Rows) (b : Book) (id slot : Nat) (a : Raw) (input : RoleState Rows .host)
    (k : HostArm.Kept) (w : List Seen) (asks : List scalar.ChildEmission) : Prop where
  progress : ∃ κ, ((⟨id, .host, slot⟩ : NodeDescriptor) = p.source → Means run p a input.privateState.rest.state κ) ∧
    Progress p a.key.time_ns.val κ u ⟨id, .host, slot⟩ b input.privateState.waiting k.state.generators.val (scores k.state.tcp_receivers)
    k.state.stages.val k.options w asks
  receiver : Hearing p k.state.tcp_receivers
  mode : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → ∃ table, k.state.tcp_receivers = .WithSack table

abbrev Handled (run : Setting HeapT M A Y) (p : Flow) (u : MachineState Rows) (b : Book)
    (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ b', (history run p).Advances u b (hostFrame id slot a mark input res) b'

/-- An event that is nothing for this flow. -/
structure Else (run : Setting HeapT M A Y) (p : Flow) (id slot : Nat) (a : Raw) (input : RoleState Rows .host) : Prop where
  departs : ∀ mark, Other p (wire a mark)
  means : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → Means run p a input.privateState.rest.state .other

private theorem not_departure (off : a.kind ≠ .PacingTimer) : Other p (wire a mark) := .notPacing (by
  change EventProof.kind a.kind ≠ _
  cases k : a.kind <;> first | exact absurd k off | nofun)

theorem Else.idle (kind : a.kind = .TxReady ∨ a.kind = .TxComplete) : Else run p id slot a input where
  departs _ := not_departure (by rcases kind with is | is <;> rw [is] <;> decide)
  means _ := .other (fun is => by rcases kind with k | k <;> cases k.symm.trans is) (fun is => by rcases kind with k | k <;> cases k.symm.trans is)
    (fun is => by rcases kind with k | k <;> cases k.symm.trans is) (fun is => by rcases kind with k | k <;> cases k.symm.trans is)

theorem Else.source (kind : a.kind = .PacketArrival) (off : ∀ time d, run.brings a = some (time, d) → d.flow ≠ p.flow) : Else run p id slot a input where
  departs _ := not_departure (by rw [kind]; decide)
  means _ := .other (fun _ => off) (fun is => by cases kind.symm.trans is) (fun is => by cases kind.symm.trans is) (fun is => by cases kind.symm.trans is)

theorem Else.remote (kind : a.kind = .RemoteArrival) {d : image.PacketDescriptor} (came : Brings run.values.content a d)
    (off : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → d.flow = p.flow → heardAck d (run.values.carried a.payload.val a.target.val).sack = none) :
    Else run p id slot a input where
  departs _ := not_departure (by rw [kind]; decide)
  means home := .other (fun is => by cases kind.symm.trans is) (fun _ d' came' own => by obtain rfl := came.once came'; exact off home own)
    (fun is => by cases kind.symm.trans is) (fun is => by cases kind.symm.trans is)

theorem Else.alarm (kind : a.kind = .RetransmissionTimeout)
    (off : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → HostArm.Ticks run.image a ∨ Sack.expiryOf input.privateState.rest.state a ≠ some p.flow) :
    Else run p id slot a input where
  departs _ := not_departure (by rw [kind]; decide)
  means home := .other (fun is => by cases kind.symm.trans is) (fun is => by cases kind.symm.trans is) (fun _ => off home) (fun is => by cases kind.symm.trans is)

theorem Else.pacing (kind : a.kind = .PacingTimer) (pin : Pin run p) (off : ¬Departs run p a) : Else run p id slot a input where
  departs _ := fun _ _ same => off (pin.departs (UScalar.eq_of_val_eq same))
  means _ := .other (fun is => by cases kind.symm.trans is) (fun is => by cases kind.symm.trans is) (fun is => by cases kind.symm.trans is) (fun _ => off)

variable {k : HostArm.Kept} {w : List Seen} {seq : Nat} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}

theorem Arises.follows (step : Crossing run m (hostFrame id slot a mark input res) u) (fired : Follows input a mark seq plan res timer) :
    ∀ op ∈ plan.ops, Arises u op := by
  intro op mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have member := List.mem_of_getElem? (show (emits a seq plan.ops)[i]? = some
      ⟨⟨op.time_ns.val, eventPhase (kind op.kind), a.target.val, seq + i⟩, op.target.val, kind op.kind, op.payload.val, false⟩ from by
    rw [emits, List.getElem?_mapIdx, at']; rfl)
  exact ⟨_, step.child (by rw [fired.sends]; exact member), rfl, rfl, rfl, rfl⟩

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem now : OccursAt run.net slot input.privateState.rest := by
  obtain ⟨_, sync⟩ := c.step.source
  have eq : input = m.localState ⟨id, .host, slot⟩ := c.step.input
  rw [eq]; exact occurs sync c.step.member

theorem old : AtHost p m b ⟨id, .host, slot⟩ input := c.before.input c.step c.on

theorem loc : Located p ⟨id, .host, slot⟩ input.privateState.rest.state.generators.val := (c.position.around c.step).1

theorem post : Located p ⟨id, .host, slot⟩ res.nextState.privateState.rest.state.generators.val := (c.position.around c.step).2

theorem rests : Rests p ⟨id, .host, slot⟩ res.nextState.privateState.rest := by
  obtain ⟨_, sync⟩ := c.step.result
  have now : OccursAt run.net slot res.nextState.privateState.rest := by
    have eq : u.localState ⟨id, .host, slot⟩ = res.nextState := c.step.here
    rw [← eq]; exact occurs sync c.step.member
  exact ⟨c.post, fun g mem _ is => c.position.alone.pair now mem is, fun _ mem is => c.position.alone.depart now mem is⟩

theorem arrived {packet : image.PacketDescriptor} (remote : a.kind = .RemoteArrival)
    (came : Brings run.values.content a packet) : Travels p b.awake packet (run.values.carried a.payload.val a.target.val).sack :=
  c.before.arrives c.step.live remote came c.on

/-- The state of the book before the event, at the end of the event. -/
theorem still (other : Else run p id slot a input) : Progress p a.key.time_ns.val .other u ⟨id, .host, slot⟩ b input.privateState.waiting
    input.privateState.rest.state.generators.val (scores input.privateState.rest.state.tcp_receivers) input.privateState.rest.state.stages.val
    input.privateState.rest.options input.privateState.waiting [] :=
  ⟨_, _, .still, fun _ => rfl, fun _ _ _ mem => by (cases mem), fun _ => ⟨fun home => (c.old.sender home).moves c.step (other.departs mark), c.old.queue, fun _ => .rest⟩⟩

/-- The host of the sender has the tables of SACK. -/
theorem mode (home : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source) : ∃ table, input.privateState.rest.state.tcp_receivers = .WithSack table := by
  obtain ⟨_, _, _, _, _, _, _, board, _⟩ := c.old.sender home
  cases is : input.privateState.rest.state.tcp_receivers with
  | Plain rows => rw [is] at board; cases board
  | WithSack table => exact ⟨table, rfl⟩

/-- The packet of the departure events is an old one. -/
theorem spent : Spent id run.image.nodes.length input.privateState.rest.state.next_payload_seq.val p.token.val := by
  obtain ⟨x, sync⟩ := c.step.source
  have during : run.During x m := sync.valid.2.2.2.2.2.2.2.2.2
  have below := during.opening _ c.position.initial _ c.step.member
  intro q above same
  have mod : id = p.token.val % run.image.nodes.length := by rw [same, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.small]
  have bad := below mod
  rw [same, Nat.add_mul_div_left _ _ (by have := c.small; omega), Nat.div_eq_of_lt c.small, Nat.zero_add] at bad
  have eq : input = m.localState ⟨id, .host, slot⟩ := c.step.input
  rw [eq] at above
  exact absurd bad (Nat.not_lt.mpr above)

theorem quiet (other : Else run p id slot a input) : MovedTo run p u b id slot a input input.privateState.rest input.privateState.waiting [] :=
  ⟨⟨_, other.means, c.still other⟩, c.old.receiver, c.mode⟩

/-- **A flow that has not started has no departure event** after the call. -/
theorem idle {asks : List scalar.ChildEmission} {κ : Cause} {b' : Book} {out : List SackSpec.Segment} (rule : Rule p a.key.time_ns.val κ b out b')
    (children : ∀ e ∈ res.children, e.kind = .pacingTimer → (∃ op ∈ asks, op.kind = .PacingTimer ∧ e.payload = op.payload.val) ∨ e.payload ≠ p.token.val)
    (calm : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → b' = .asleep → ∀ op ∈ asks, Calm p op) :
    (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → b' = .asleep → ∀ e ∈ u.pending, Other p e := by
  intro home sleeps e mem
  rcases c.step.sent mem with child | was
  · intro _ kind same
    rcases children e child kind with ⟨op, inside, is, eq⟩ | off
    · exact calm home sleeps op inside is (UScalar.eq_of_val_eq (eq.symm.trans same))
    · exact off same
  · subst sleeps
    exact c.old.idle home (rule.asleep).2.1 e was

theorem finish {asks : List scalar.ChildEmission} (none' : NoTraffic run res)
    (children : ∀ e ∈ res.children, e.kind = .pacingTimer → (∃ op ∈ asks, op.kind = .PacingTimer ∧ e.payload = op.payload.val) ∨ e.payload ≠ p.token.val)
    (other : (⟨id, .host, slot⟩ : NodeDescriptor) ≠ p.source → Else run p id slot a input)
    (after : MovedTo run p u b id slot a input res.nextState.privateState.rest res.nextState.privateState.waiting asks) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨⟨κ, means, b', out, rule, away, calm, told⟩, receiver, _⟩ := after
  refine ⟨b', ⟨⟨κ, out, rule, fun home _ _ => ⟨a, mark, rfl, means home⟩, fun home _ on => (told on).2.2 home⟩, fun off => ⟨away off, (other off).departs mark, c.position.quiet c.step off⟩⟩, fun on => ?_, fun e child remote packet carried on => ?_⟩
  · exact ⟨(told on).1, c.idle rule children calm, receiver, (told on).2.1⟩
  · have same := (c.step.identity c.listed child remote carried).2
    exact .quiet fun tells => none' e child remote (same.mpr tells.carrying)

theorem follows (none' : NoTraffic run res) (fired : Follows input a mark seq plan res timer)
    (other : (⟨id, .host, slot⟩ : NodeDescriptor) ≠ p.source → Else run p id slot a input)
    (after : Rests p ⟨id, .host, slot⟩ plan.rest → (∀ op ∈ plan.ops, Arises u op) →
      MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops) :
    Handled run p u b id slot a mark input res := by
  have loc := c.rests
  rw [fired.rest] at loc
  refine c.finish none' (fun e mem is => ?_) other (by rw [fired.rest, fired.waiting]; exact after loc (.follows c.step fired))
  rw [fired.sends] at mem
  obtain ⟨op, inside, kind, same, _⟩ := emitted mem
  exact .inl ⟨op, inside, kind_injective (kind.symm.trans is), same⟩

end AtCall

end DispatchProof.OnSpec.Bbr
