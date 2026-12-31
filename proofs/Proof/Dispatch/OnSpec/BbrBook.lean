import Proof.Dispatch.OnSpec.BbrTravel
import Proof.Dispatch.OnSpec.NsccPlace
import Proof.Dispatch.OnSpec.BbrSteps
import Proof.Dispatch.OnSpec.SackExpired

/-! # The state of the specification at a cut of one flow with BBR

`Book` is the state of the sender in the specification: before the start, or after its last step, or `over`. A run leaves the
specification only at a limit that `Leaves` names: the fixed-size numbers of the code hold every rate and every time below it. -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SackSpec (Segment)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {f : Frame Rows}

/-! ## The senders of a host -/

/-- The scoreboard of a flow. -/
def boardOf (o : Scores) (flow : event.FlowId) : Option SackProof.Board :=
  ((o.map (·.senders.entries)).getD []).find? (·.1 = flow) |>.map (·.2)

/-- The record of a flow with BBR. -/
def rowOf (o : Scores) (flow : event.FlowId) : Option BbrProof.Row :=
  (((o.bind (·.bbr)).map (·.senders.entries)).getD []).find? (·.1 = flow) |>.map (·.2)

theorem rowOf.on {o : Scores} {flow : event.FlowId} {r : BbrProof.Row} (has : rowOf o flow = some r) : WithBbr o flow := by
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp has
  have mem := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  unfold WithBbr tickersOf
  cases b : o.bind (·.bbr) with
  | none => rw [b] at mem; cases mem
  | some t =>
    rw [b] at mem
    exact ⟨(e.1, e.2.token), List.mem_map.mpr ⟨e, mem, rfl⟩, by simpa using same⟩

/-- The rows of a sender, without its host. -/
def rowsOf (g : image.FlowGeneratorState) (t : SackProof.Gen) (k : SackProof.Board) (r : BbrProof.Row) : BbrProof.Host.Rows :=
  ⟨g, t, k, r, ⟨Slice.from [] (by scalar_tac), ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, none⟩, ([], []), ([], [])⟩

/-! ## The rules -/

/-- The sender of the specification when the flow starts, before its first packet. -/
def Flow.opens (p : Flow) (now : Nat) : BbrSpec.Sender :=
  ((BbrProof.opened p.seed p.key p.mss p.total p.rtt now).initPacingRate (p.rtt.getD BbrSpec.milli)).setSendQuantum

/-- The step of the specification with which the flow starts. -/
def Flow.begin (p : Flow) (now : Nat) : BbrSpec.Sender × List Segment := BbrSpec.Sender.begin p.seed p.key p.mss p.total p.rtt now

/-- The budget of the counters after the start (`Room`). -/
def Flow.startCost (p : Flow) : Nat := BbrProof.startBudget p.mss + p.mss + 1

inductive Book where
  | asleep
  /-- `n` is the budget of the counters (`Room`), and `last` the time of the last step. -/
  | running (last n : Nat) (s : BbrSpec.Sender)
  | over

def Book.awake : Book → Prop
  | .running .. => True
  | _ => False

/-- The limits of the code at the start. -/
def StartFits (p : Flow) (now : Nat) : Prop := now ≤ BbrProof.lastTime ∧ BbrProof.Paces (p.opens now) now

/-- Those at a departure event. -/
def TickFits (s : BbrSpec.Sender) (n now : Nat) : Prop := BbrProof.Within s n (BbrProof.sendCost s) now ∧ BbrProof.Paces s now

/-- Those at a timeout. -/
def TimeoutFits (s : BbrSpec.Sender) (n now : Nat) : Prop :=
  BbrProof.Within s n (BbrProof.timeoutCost s) now ∧ BbrProof.Paces (BbrProof.expired s now) now

/-- Those at an ACK. -/
def AckFits (s : BbrSpec.Sender) (n : Nat) (ack : SackSpec.Ack) (now : Nat) : Prop :=
  BbrProof.Within s n (BbrProof.ackCost s) now ∧ BbrProof.RateOk s ack now ∧
    BbrProof.Paces ((BbrProof.judged s ack now).updateOnAck (BbrProof.heard s ack now).2 s.checkAppLimited.conn.inflight now) now

/-- **What an event is for the flow.** -/
inductive Cause where
  /-- Nothing. A stage can still start the flow. -/
  | other
  /-- Its first packet is due at its host. -/
  | first
  | ack (ack : SackSpec.Ack)
  /-- Its resend timer. -/
  | timeout
  /-- Its departure event. -/
  | tick

/-- **Why a run leaves the specification.** Each case is a limit of the fixed-size numbers. -/
inductive Leaves (p : Flow) (now : Nat) : Cause → Book → Prop
  | start {κ} (free : κ = .other ∨ κ = .first) (no : ¬StartFits p now) : Leaves p now κ .asleep
  | tick {last n s} (no : ¬TickFits s n now) : Leaves p now .tick (.running last n s)
  | timeout {last n s} (no : ¬TimeoutFits s n now) : Leaves p now .timeout (.running last n s)
  | ack {last n s ack} (whole : BbrProof.Whole.Ack s ack) (no : ¬AckFits s n ack now) : Leaves p now (.ack ack) (.running last n s)

/-- **One event** at `now`, and the segments of the flow that leave with it. Each ACK, timeout and departure event of the flow is the step of the
    specification with this name. Any other event leaves the flow alone, or starts it. -/
inductive Rule (p : Flow) (now : Nat) : Cause → Book → List Segment → Book → Prop
  | still {b} : Rule p now .other b [] b
  | start {κ} (free : κ = .other ∨ κ = .first) (fits : StartFits p now) :
      Rule p now κ .asleep (p.begin now).2 (.running now p.startCost (p.begin now).1)
  | tick {last n s} (fits : TickFits s n now) :
      Rule p now .tick (.running last n s) (s.onTick now).2 (.running now (n + BbrProof.sendCost s) (s.onTick now).1)
  | timeout {last n s} (due : s.tcp.timer = some now) (fits : TimeoutFits s n now) :
      Rule p now .timeout (.running last n s) (s.onTimeout now).2 (.running now (n + BbrProof.timeoutCost s) (s.onTimeout now).1)
  | ack {last n s ack} (whole : BbrProof.Whole.Ack s ack) (fits : AckFits s n ack now) :
      Rule p now (.ack ack) (.running last n s) (s.onAck ack now).2 (.running now (n + BbrProof.ackCost s) (s.onAck ack now).1)
  | leaves {κ b out} (why : Leaves p now κ b) : Rule p now κ b out .over
  /-- Nothing is said after that. -/
  | closed {κ out} : Rule p now κ .over out .over

variable {now : Nat} {κ : Cause} {b b' : Book} {out : List Segment}

theorem Rule.awake (a : Rule p now κ b out b') (on : b' ≠ .over) : b.awake → b'.awake := by
  cases a <;> first | exact id | exact fun _ => trivial | exact absurd rfl on

theorem Rule.over (a : Rule p now κ b out b') (on : b' ≠ .over) : b ≠ .over := by
  rintro rfl
  cases a with
  | still | closed => exact on rfl
  | leaves why => cases why

/-- A flow that has not started at the end of an event did nothing. -/
theorem Rule.asleep (a : Rule p now κ b out .asleep) : κ = .other ∧ b = .asleep ∧ out = [] := by cases a; exact ⟨rfl, rfl, rfl⟩

/-! ## The departure event -/

/-- The packet of the departure events, at a cut with or without such an event. -/
structure Pin (r : Setting HeapT M A Y) (p : Flow) : Prop where
  ticks : (r.image.packetIdentity p.token.val).kind = .rocePacingTimer
  named : (r.image.packetIdentity p.token.val).flow = p.flow.val
  loaded : ∃ x, r.values.loaded p.token.val = some x ∧ x.2.kind = .TcpPacingTimer
  /-- The flow has one such packet. -/
  sole : ∀ i, (r.image.packetIdentity i).kind = .rocePacingTimer → (∃ x, r.values.loaded i = some x ∧ x.2.kind = .TcpPacingTimer) →
    (r.image.packetIdentity i).flow = p.flow.val → i = p.token.val

/-- The event is no departure event of this flow. -/
def Other (p : Flow) (e : DaysExecutor.Event) : Prop := e.target = p.source.id → e.kind = .pacingTimer → e.payload ≠ p.token.val

theorem Other.notPacing {e : DaysExecutor.Event} (off : e.kind ≠ .pacingTimer) : Other p e := fun _ eq => (off eq).elim

/-- **A departure event of the flow**: in the first image, its packet is one of departure events, and of this flow. -/
def Departs (run : Setting HeapT M A Y) (p : Flow) (a : Raw) : Prop :=
  TimedBy run.image run.values.loaded .TcpPacingTimer a ∧ tokenFlow run.image a = p.flow.val

theorem Pin.departs {a : Raw} (pin : Pin run p) (same : a.payload = p.token) : Departs run p a := by
  rw [Departs, TimedBy, HostArm.Ticks, tokenFlow, same]
  exact ⟨⟨pin.ticks, pin.loaded⟩, pin.named⟩

/-- A departure event of the flow has its packet. -/
theorem Pin.same {a : Raw} (pin : Pin run p) (is : Departs run p a) : a.payload = p.token :=
  UScalar.eq_of_val_eq (pin.sole _ is.1.1 is.1.2 is.2)

/-- The next departure has its event. -/
def Alert (p : Flow) (m : MachineState Rows) (time : Nat) : Prop :=
  ∃ e ∈ m.pending, e.target = p.source.id ∧ e.kind = .pacingTimer ∧ e.payload = p.token.val ∧ e.key.timeNs = time

theorem Alert.moves (has : Alert p m now) (step : Crossing run m f u) (off : Other p f.parent) : Alert p u now := by
  obtain ⟨e, mem, home, kind, same, rfl⟩ := has
  refine ⟨e, ?_, home, kind, same, rfl⟩
  rw [step.pending]
  exact non_timer_stays mem (by rintro rfl; exact off home kind same) (by rw [kind]; decide)

/-! ## A host at a cut -/

/-- **The sender between two events**: its rows are those of the specification. The event of the next departure is in the event list. -/
structure Between (p : Flow) (m : MachineState Rows) (g : image.FlowGeneratorState) (a : BbrProof.Host.Rows) (last n : Nat) (s : BbrSpec.Sender) : Prop where
  known : Known last a (if last < a.row.armed_ns.val then [a.row.armed_ns.val] else []) n s
  event : last < a.row.armed_ns.val → Alert p m a.row.armed_ns.val
  since : Since m last
  sent : g.next_emission.status ≠ .Scheduled

/-- The sender in each state of the book. `off` says that its stage has not started. Such a sender has no first packet in the event list. -/
inductive Phase (p : Flow) (m : MachineState Rows) (off : Prop) (g : image.FlowGeneratorState) (a : BbrProof.Host.Rows) : Book → Prop
  | asleep (ready : Dormant a false) (seed : a.row.seed.val = p.seed) (key : a.row.key.val = p.key) (rtt : BbrProof.knownOf a.row = p.rtt)
      (gate : off → g.next_emission.status ≠ .Scheduled) : Phase p m off g a .asleep
  | running {last n s} (on : ¬off) (at_ : Between p m g a last n s) : Phase p m off g a (.running last n s)

/-- **The sender of the flow** in the three tables of its host. -/
def Sends (p : Flow) (m : MachineState Rows) (b : Book) (gens : List image.FlowGeneratorState) (o : Scores) (stages : Records) : Prop :=
  ∃ g t k r, gens[p.place]? = some g ∧ g.flow = p.flow ∧ g.kind = .Tcp t ∧ boardOf o p.flow = some k ∧ rowOf o p.flow = some r ∧
    r.token = p.token ∧ t.mss_bytes.val = p.mss ∧ t.total_bytes.val = p.total ∧ Phase p m (OnSpec.Dormant stages p.place) g (rowsOf g t k r) b

/-- The packets of the flow in a queue of a host. -/
def Queued (p : Flow) (awake : Prop) (rows : Nat → Option image.SackReply) (queue : List Seen) : Prop :=
  ∀ time d, some (time, d) ∈ queue → Travels p awake d (rows d.id.val)

theorem Queued.later {awake awake' : Prop} {rows : Nat → Option image.SackReply} {queue : List Seen} (old : Queued p awake rows queue)
    (more : awake → awake') : Queued p awake' rows queue := fun time d mem => (old time d mem).later more

/-- What the book says about a host. -/
structure AtHost (p : Flow) (m : MachineState Rows) (b : Book) (node : NodeDescriptor) (st : RoleState Rows .host) : Prop where
  sender : node = p.source → Sends p m b st.privateState.rest.state.generators.val (scores st.privateState.rest.state.tcp_receivers)
    st.privateState.rest.state.stages.val
  /-- A flow that has not started has no departure event. -/
  idle : node = p.source → b = .asleep → ∀ e ∈ m.pending, Other p e
  receiver : Hearing p st.privateState.rest.state.tcp_receivers
  queue : Queued p b.awake (st.privateState.rest.options) st.privateState.waiting

theorem Phase.moves {off : Prop} {g : image.FlowGeneratorState} {a : BbrProof.Host.Rows} (old : Phase p m off g a b) (step : Crossing run m f u)
    (other : Other p f.parent) : Phase p u off g a b := by
  cases old with
  | asleep ready seed key rtt gate => exact .asleep ready seed key rtt gate
  | running on at_ => exact .running on ⟨at_.known, fun later => (at_.event later).moves step other, at_.since.moves step, at_.sent⟩

theorem Sends.moves {gens : List image.FlowGeneratorState} {o : Scores} {stages : Records} (old : Sends p m b gens o stages)
    (step : Crossing run m f u) (other : Other p f.parent) : Sends p u b gens o stages := by
  obtain ⟨g, t, k, r, at', flow, kind, board, row, token, mss, total, phase⟩ := old
  exact ⟨g, t, k, r, at', flow, kind, board, row, token, mss, total, phase.moves step other⟩

/-! ## The packets that leave -/

/-- Data packets of the flow in a queue. -/
def datas (p : Flow) (queue : List Seen) : List image.PacketDescriptor :=
  (queue.filterMap fun x => x.map (·.2)).filter fun d => decide (d.flow = p.flow) && (match d.kind with | .TcpData _ => true | _ => false)

/-- A packet for the segment `x`, made at `now`. -/
def Bears (p : Flow) (now : Nat) (x : Segment) (d : image.PacketDescriptor) : Prop :=
  d.flow = p.flow ∧ d.ecn_marked = false ∧ d.size_bytes.val = x.size ∧
    ∃ h, d.kind = .TcpData h ∧ h.sequence.val = x.start ∧ h.sent_time_ns.val = now ∧ h.retransmission = x.again

/-- **The segments `out` enter the queue**, and no other data of the flow does. -/
def Sent (p : Flow) (now : Nat) (before : List Seen) (out : List Segment) (after : List Seen) : Prop :=
  ∃ kept made, kept.Sublist (datas p before) ∧ List.Forall₂ (Bears p now) out made ∧ (datas p after).Perm (kept ++ made)

theorem Sent.rest {before : List Seen} : Sent p now before [] before := ⟨_, [], .refl _, .nil, by simp⟩

/-! ## What an event is for the flow -/

/-- An ACK as the specification reads it. `row` holds its blocks. The specification of BBR does not read the size of the packet. -/
def heardAck (d : image.PacketDescriptor) (row : Option image.SackReply) : Option SackSpec.Ack :=
  match d.kind with
  | .TcpAck h => some ⟨h.acknowledgment.val, [], h.echoed_sent_time_ns.val, d.ecn_marked, 0⟩
  | .TcpSackAck h => row.map fun v =>
      ⟨h.acknowledgment.val, (v.ranges.val.take h.block_count.val).map SackProof.pair, h.echoed_sent_time_ns.val, d.ecn_marked, 0⟩
  | _ => none

/-- **What the event `a` at the host of the sender is for the flow.** `st` is the state of the host. A timer event belongs to the first sender with
    a scoreboard whose timer has the packet and the time of the event (`expiryOf`), unless its packet is that of a queue pair. -/
inductive Means (run : Setting HeapT M A Y) (p : Flow) (a : Raw) (st : image.HostState) : Cause → Prop
  | first {time d} (kind : a.kind = .PacketArrival) (came : run.brings a = some (time, d)) (own : d.flow = p.flow) : Means run p a st .first
  | ack {d ack} (kind : a.kind = .RemoteArrival) (came : Brings run.values.content a d) (own : d.flow = p.flow)
      (reads : heardAck d (run.values.carried a.payload.val a.target.val).sack = some ack) : Means run p a st (.ack ack)
  | timeout (kind : a.kind = .RetransmissionTimeout) (due : Sack.expiryOf st a = some p.flow) : Means run p a st .timeout
  | tick (kind : a.kind = .PacingTimer) (own : Departs run p a) : Means run p a st .tick
  | other (first : a.kind = .PacketArrival → ∀ time d, run.brings a = some (time, d) → d.flow ≠ p.flow)
      (ack : a.kind = .RemoteArrival → ∀ d, Brings run.values.content a d → d.flow = p.flow →
        heardAck d (run.values.carried a.payload.val a.target.val).sack = none)
      (timeout : a.kind = .RetransmissionTimeout → HostArm.Ticks run.image a ∨ Sack.expiryOf st a ≠ some p.flow)
      (tick : a.kind = .PacingTimer → ¬Departs run p a) : Means run p a st .other

/-! ## The history -/

/-- The book changes at the host of the sender only, and what leaves there is what the specification sends. -/
structure Change (run : Setting HeapT M A Y) (p : Flow) (f : Frame Rows) (b b' : Book) : Prop where
  rule : ∃ κ out, Rule p f.parent.key.timeNs κ b out b' ∧
    (f.node = p.source → b ≠ .over → ∀ host : f.node.kind = .host, ∃ a mark, f.parent = wire a mark ∧ Means run p a (host ▸ f.input).privateState.rest.state κ) ∧
    ∀ (home : f.node = p.source) (host : f.node.kind = .host), b' ≠ .over →
    Sent p f.parent.key.timeNs (host ▸ f.input).privateState.waiting out (host ▸ f.result.nextState).privateState.waiting
  away : f.node ≠ p.source → b' = b ∧ Other p f.parent ∧ ∀ e ∈ f.result.children, Other p e

/-- **The history of one flow.** After `over` it says nothing. -/
def history (run : Setting HeapT M A Y) (p : Flow) : History (r := run) Book History.rowBeside where
  atHost m b n st := b ≠ .over → AtHost p m b n st
  onWire b (x : image.PacketDescriptor × Option image.SackReply) := b ≠ .over → Travels p b.awake x.1 x.2
  record b f b' := Change run p f b b'
  beside {m u f b b' n st} step change ne old on := by
    obtain ⟨_, _, rule, _⟩ := change.rule
    have old := old (rule.over on)
    refine ⟨fun is => ?_, fun is => ?_, old.receiver, old.queue.later (rule.awake on)⟩
    · obtain ⟨rfl, other, _⟩ := change.away (by rw [← is]; exact Ne.symm ne)
      exact (old.sender is).moves step other
    · obtain ⟨rfl, _, quiet⟩ := change.away (by rw [← is]; exact Ne.symm ne)
      exact fun sleeps e mem => (step.sent mem).elim (quiet e) (old.idle is sleeps e)
  later {_ _ _ _ _ _ _} change _ old on := by
    obtain ⟨_, _, rule, _⟩ := change.rule
    exact (old (rule.over on)).later (rule.awake on)

end DispatchProof.OnSpec.Bbr
