import Proof.Bbr.HostParts

/-!
# The host around a sender with BBR: a whole step

`step` of `executor/src/scalar/host/bbr.rs` calls one function of the join and then does the same for each: the event of the next
departure, the numbers of the packets, the resend timer, and the tables. `Done` says what a step leaves behind, and it is the
specification's step together with the frame of the host.

* `start_spec`: the flow begins.
* `expiry_spec`: the resend timer runs out.
* `tick_spec`: a departure event, also one that finds nothing to do.
* `feedback_spec`: an ACK.
-/

namespace BbrProof.Host

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Rep senderOf segmentOf ackOf timerAfter)
open SackSpec (Segment)
open BbrSpec (Sender)
open TcpProof (stepped)
open TcpProof.Host (armed install clock)
open RustTime.image (HostState SackHost TcpTimerState TcpAckHeader GeneratorStatus)
open RustTime.scalar.host.bbr (Step Input)

/-! ## The rows of a flow in its host -/

abbrev Board := sack.SackSender

/-- The rows of one sender, and the table around them. -/
structure Rows where
  gen : Generator
  tcp : Tcp
  board : Board
  row : Row
  table : SackHost
  boards : List (event.FlowId × Board) × List (event.FlowId × Board)
  rows : List (event.FlowId × Row) × List (event.FlowId × Row)

/-- These are the rows of the flow in the host. -/
structure At (src : Source) (host : HostState) (pos : Usize) (a : Rows) : Prop where
  position : host.generators.val[pos.val]? = some a.gen
  flow : a.gen.flow = src.flow
  kind : a.gen.kind = .Tcp a.tcp
  mode : host.tcp_receivers = .WithSack a.table
  senders : a.table.senders.entries = a.boards.1 ++ (src.flow, a.board) :: a.boards.2
  boards : ∀ e ∈ a.boards.1, e.1 ≠ src.flow
  bbr : ∃ t, a.table.bbr = some t ∧ t.senders.entries = a.rows.1 ++ (src.flow, a.row) :: a.rows.2
  rows : ∀ e ∈ a.rows.1, e.1 ≠ src.flow

/-- The table with other rows of the flow. -/
def tableOf (src : Source) (a : Rows) (live : Replies) (b : Board) (row : Row) : SackHost :=
  { a.table with
    senders := ⟨a.boards.1 ++ (src.flow, b) :: a.boards.2⟩
    live
    bbr := some ⟨⟨a.rows.1 ++ (src.flow, row) :: a.rows.2⟩⟩ }

def storeRow (gen : Generator) (g : Tcp) : Generator :=
  { gen with
    next_emission.status := if g.highest_ack ≥ g.total_bytes then .Finished else .Blocked
    feedback := { gen.feedback with outstanding_bytes := g.bytes_in_flight, unacknowledged_bytes := g.bytes_in_flight }
    kind := .Tcp g }

/-- When the resend timer runs out. -/
def deadline (g : Tcp) : Option ℕ := g.active_timer.map (·.deadline_ns.val)

/-- The timer that has to run after a step. -/
def requested (src : Source) (g : Tcp) : Option ℕ :=
  deadline g <|> if g.next_sequence.val ≤ g.highest_ack.val then none else some (src.now.val + g.rto_ns.val)

/-! ## The timer of the specification -/

/-- No timer runs if and only if nothing is outstanding. It holds after each step. -/
def Timed (s : Sender) : Prop := s.tcp.timer = none ↔ s.tcp.nxt ≤ s.tcp.una

theorem finish_timed (s : Sender) (now : ℕ) (restart : Bool) : Timed (s.finish now restart).1 := by
  show ((s.act now).1.tcp.setTimer now restart (s.act now).2).timer = none ↔ (s.act now).1.tcp.nxt ≤ (s.act now).1.tcp.una
  unfold SackSpec.Sender.setTimer
  dsimp only
  split
  · rename_i c; simp [c]
  · rename_i c
    split
    · simp [c]
    · cases (s.act now).1.tcp.timer <;> simp [c]

theorem onTick_timed {s : Sender} (t : Timed s) (now : ℕ) : Timed (s.onTick now).1 := by
  unfold BbrSpec.Sender.onTick
  split
  · exact finish_timed _ _ _
  · exact t

/-- The timer that `tcp::arm` starts after the action is that of the specification. -/
theorem requested_action {src : Source} {g : Tcp} {b : Board} {row : Row} {n : ℕ} {s : Sender} {old : Option Timer} {a : sack.TimerAction}
    (h : Holds g b row (timerAfter a (src.now.val + g.rto_ns.val) (old.map (·.deadline_ns.val))) n s) (t : Timed s) :
    requested src { g with active_timer := retained old a } = timerAfter a (src.now.val + g.rto_ns.val) (old.map (·.deadline_ns.val)) := by
  unfold Timed at t
  rw [h.tcp] at t
  change timerAfter a (src.now.val + g.rto_ns.val) (old.map (·.deadline_ns.val)) = none ↔ g.next_sequence.val ≤ g.highest_ack.val at t
  unfold requested deadline
  dsimp only
  cases a with
  | Stop =>
    rw [ite_eq_left (t.mp rfl)]; rfl
  | Restart =>
    rw [ite_eq_right (fun c => by cases t.mpr c)]; rfl
  | Keep =>
    rw [ite_eq_right (fun c => by have q := t.mpr c; cases old <;> cases q)]; rfl

/-! ## The relation does not read the host's own fields -/

theorem hosted {g : Tcp} {b : Board} {row : Row} {tm : Option ℕ} {n : ℕ} {s : Sender} (h : Holds g b row tm n s)
    (last : U64) (gen : U64) (active : Option Timer) :
    Holds { g with last_attempt := last, timer_generation := gen, active_timer := active } b row tm n s :=
  ⟨⟨⟨h.rep.good, h.rep.sound, h.rep.ready, h.rep.mss, h.rep.room, h.rep.again⟩, h.reno, h.tcp, h.whole, h.room, h.first, h.last, h.una, h.nxt,
    h.high, h.point, h.ranges, h.held, h.limited⟩, h.flight⟩

/-! ## What each step does after the function of the join -/

/-- The departure event of a step. -/
def tickOf (src : Source) (row : Row) (time : Option U64) : Option scalar.ChildEmission :=
  time.map fun t => ⟨src.node, .PacingTimer, row.token, t⟩

def place (src : Source) (host : HostState) (pos : Usize) (a : Rows) (live : Replies) (gen : Generator) (b : Board) (row : Row)
    (next sourced : U64) : HostState :=
  { host with
    generators := host.generators.set pos gen
    tcp_receivers := .WithSack (tableOf src a live b row)
    next_payload_seq := next
    sourced_packets := sourced }

def closing (src : Source) (host : HostState) (pos : Usize) (a : Rows) (live : Replies) (gen : Generator) (superseded : Option scalar.SupersededTimer)
    (completed : Option TcpAckHeader) (g : Tcp) (b : Board) (row : Row) (out : alloc.vec.Vec sack.Segment) :
    Result (core.result.Result Step scalar.ExecutionError × HostState) := do
  let (o3, row2) ← sack.bbr.arm g b row
  let (row3, departure) ←
    match o3 with
    | none => ok (row2, none)
    | some time_ns => ok (row2, some ({ target := src.node, kind := event.EventKind.PacingTimer, payload := row2.token, time_ns } : scalar.ChildEmission))
  let s := alloc.vec.Vec.deref out
  let (r, gen1, g1, i) ← scalar.sack.attempts src s gen g host.next_payload_seq
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, g2) ← scalar.tcp.arm src g1 false
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let gs ← if g2.highest_ack >= g2.total_bytes then ok image.GeneratorStatus.Finished else ok image.GeneratorStatus.Blocked
      let gen2 ← scalar.tcp.store { gen1 with next_emission := { gen1.next_emission with status := gs } } g2
      let i1 := alloc.vec.Vec.len val
      let i2 ← lift (UScalar.cast .U64 i1)
      let r2 ← scalar.tcp.add src.node host.sourced_packets i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok { plan := { packets := val, timer := val1 }, departure, superseded, completed },
          place src host pos a live gen2 b row3 i val2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step (core.convert.FromSame scalar.ExecutionError) residual
        ok (r3, place src host pos a live gen2 b row3 i host.sourced_packets)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step (core.convert.FromSame scalar.ExecutionError) residual
      ok (r2, place src host pos a live gen1 b row3 i host.sourced_packets)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Step (core.convert.FromSame scalar.ExecutionError) residual
    ok (r1, place src host pos a live gen1 b row3 i host.sourced_packets)

/-! ## The step is the function of the join and `closing` -/

theorem generator_mut {src : Source} {host : HostState} {pos : Usize} {a : Rows} (w : At src host pos a) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Generator) host.generators pos = ok (a.gen, fun x => host.generators.set pos x) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp w.position
  rw [StoreProof.vindex_mut _ _ lt, eq]

theorem start_eq {src : Source} {host : HostState} {pos : Usize} {a : Rows} (w : At src host pos a) :
    scalar.host.bbr.step src host pos .Start = (do
      let (g, b, row, out) ← sack.bbr.begin a.tcp a.board a.row src.now (alloc.vec.Vec.new sack.Segment)
      closing src host pos a a.table.live a.gen none none g b row out) := by
  obtain ⟨t, e1, e2⟩ := w.bbr
  obtain ⟨back1, r1, k1⟩ := table_mut w.senders w.boards
  obtain ⟨back2, r2, k2⟩ := table_mut e2 w.rows
  simp only [scalar.host.bbr.step, generator_mut w, bind_ok, uncurry, w.kind, w.mode, image.TcpReceivers.sack_mut, r1, e1, r2, k1, k2]
  rfl

theorem expiry_eq {src : Source} {host : HostState} {pos : Usize} {a : Rows} (w : At src host pos a) :
    scalar.host.bbr.step src host pos .Expiry = (do
      let (g, b, row, out) ← sack.bbr.on_timeout { a.tcp with active_timer := none } a.board a.row src.now (alloc.vec.Vec.new sack.Segment)
      closing src host pos a a.table.live a.gen none none g b row out) := by
  obtain ⟨t, e1, e2⟩ := w.bbr
  obtain ⟨back1, r1, k1⟩ := table_mut w.senders w.boards
  obtain ⟨back2, r2, k2⟩ := table_mut e2 w.rows
  simp only [scalar.host.bbr.step, generator_mut w, bind_ok, uncurry, w.kind, w.mode, image.TcpReceivers.sack_mut, r1, e1, r2, k1, k2]
  rfl

theorem tick_eq {src : Source} {host : HostState} {pos : Usize} {a : Rows} (w : At src host pos a) :
    scalar.host.bbr.step src host pos .Tick = (do
      let (action, g, b, row, out) ← sack.bbr.on_tick a.tcp a.board a.row src.now (alloc.vec.Vec.new sack.Segment)
      closing src host pos a a.table.live a.gen (cancelled src g.active_timer action) none
        { g with active_timer := retained g.active_timer action } b row out) := by
  obtain ⟨t, e1, e2⟩ := w.bbr
  obtain ⟨back1, r1, k1⟩ := table_mut w.senders w.boards
  obtain ⟨back2, r2, k2⟩ := table_mut e2 w.rows
  simp only [scalar.host.bbr.step, generator_mut w, bind_ok, uncurry, w.kind, w.mode, image.TcpReceivers.sack_mut, r1, e1, r2, k1, k2, release_spec]
  rfl

/-- The completion of the flow, which the ACK of its last octet reports. -/
def completion (old new : Tcp) (h : TcpAckHeader) : Option TcpAckHeader :=
  if old.highest_ack < new.total_bytes then
    if new.highest_ack = new.total_bytes then some { h with acknowledgment := new.highest_ack } else none
  else none

private theorem completed {A B C D : Type} (a : A) (b : B) (c : C) (d : D) (before total now : U64) (header : TcpAckHeader) :
    (if before < total then do
      let o ← if now = total then ok (some header) else ok none
      ok (a, b, c, d, o)
    else ok (a, b, c, d, none)) = ok (a, b, c, d, if before < total then if now = total then some header else none else none) := by
  split_ifs <;> simp

theorem feedback_eq {src : Source} {host : HostState} {pos : Usize} {a : Rows} (w : At src host pos a) {p : Packet}
    {header : TcpAckHeader} {blocks : sack.SackBlocks} {live : Replies} {gen : Generator}
    (read : scalar.host.bbr.read_ack a.table p = ok (.Ok (header, blocks), { a.table with live }))
    (count : scalar.apply_generator_feedback a.gen src.node = ok (.Ok (), gen)) :
    scalar.host.bbr.step src host pos (.Feedback p) = (do
      let (action, g, b, row, out) ← sack.bbr.on_ack a.tcp a.board a.row ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩ src.now
        (alloc.vec.Vec.new sack.Segment)
      closing src host pos a live gen (cancelled src g.active_timer action) (completion a.tcp { g with active_timer := retained g.active_timer action } header)
        { g with active_timer := retained g.active_timer action } b row out) := by
  obtain ⟨t, e1, e2⟩ := w.bbr
  obtain ⟨back1, r1, k1⟩ := table_mut w.senders w.boards
  obtain ⟨back2, r2, k2⟩ := table_mut e2 w.rows
  simp only [scalar.host.bbr.step, generator_mut w, bind_ok, uncurry, w.kind, w.mode, image.TcpReceivers.sack_mut, read, count,
    core.result.Result.Insts.CoreOpsTry.branch, r1, e1, r2, k1, k2, release_spec, completed]
  rfl

/-! ## What a step leaves behind -/

/-- **What each step does around the rule**, whatever the rule decides. `list` are the packets that it sends, and `old` is the
resend timer that ran before. -/
structure Left (src : Source) (host : HostState) (pos : Usize) (a : Rows) (old : Option Timer) (live : Replies) (arrivals : ℕ)
    (completed : Option TcpAckHeader) (list : List Segment) (step : Step) (host' : HostState) (o : Rows) : Prop where
  /-- One packet for each segment, with the next numbers of the host. -/
  length : step.plan.packets.val.length = list.length
  packet : ∀ i x, list[i]? = some x → ∃ p, step.plan.packets.val[i]? = some p ∧
    Carries src (src.node.val + src.nodes.val * (host.next_payload_seq.val + i)) x p
  event : ∀ c ∈ step.departure, c = ⟨src.node, .PacingTimer, a.row.token, c.time_ns⟩
  armed : o.row.armed_ns = (step.departure.map (·.time_ns)).getD a.row.armed_ns
  /-- The old timer goes on, or it is withdrawn and the new one starts. -/
  timer : (o.tcp.active_timer = old ∧ step.plan.timer = none ∧ step.superseded = none) ∨
    (step.plan.timer = o.tcp.active_timer ∧ step.superseded = old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩)
  new : ∀ t ∈ step.plan.timer, clock t =
    ⟨o.tcp.last_attempt.val, o.tcp.highest_ack.val, src.now.val + o.tcp.rto_ns.val, a.tcp.timer_generation.val + 1, o.tcp.rto_ns.val⟩
  completed : step.completed = completed
  /-- The fields of the sender that no rule changes. -/
  tcp : o.tcp.total_bytes = a.tcp.total_bytes ∧ o.tcp.mss_bytes = a.tcp.mss_bytes ∧ o.tcp.ack_size_bytes = a.tcp.ack_size_bytes
  last : o.tcp.last_attempt = lastAttempt a.tcp.last_attempt step.plan.packets.val
  generation : o.tcp.timer_generation.val = a.tcp.timer_generation.val + step.plan.timer.isSome.toNat
  row : o.row = { a.row with
    state := o.row.state, first := o.row.first, «end» := o.row.end, packets := o.row.packets, armed_ns := o.row.armed_ns }
  /-- The counters of the host. A packet that is sent again does not count. -/
  packets : o.gen.packets_emitted.val = a.gen.packets_emitted.val + freshCount list
  bytes : o.gen.bytes_emitted.val = a.gen.bytes_emitted.val + freshBytes list
  feedback : o.gen.feedback.arrivals.val = a.gen.feedback.arrivals.val + arrivals
  gen : o.gen = storeRow { a.gen with
    packets_emitted := o.gen.packets_emitted
    bytes_emitted := o.gen.bytes_emitted
    feedback := { a.gen.feedback with arrivals := o.gen.feedback.arrivals } } o.tcp
  next : host'.next_payload_seq.val = host.next_payload_seq.val + list.length
  sourced : host'.sourced_packets.val = host.sourced_packets.val + list.length
  /-- Nothing else in the host changes. -/
  table : o.table = tableOf src a live o.board o.row
  others : o.boards = a.boards ∧ o.rows = a.rows
  frame : host' = place src host pos a live o.gen o.board o.row host'.next_payload_seq host'.sourced_packets

/-- **After a step.** `s` is the sender of the specification after the event, and `list` are the packets that it sends. -/
structure Done (src : Source) (host : HostState) (pos : Usize) (a : Rows) (old : Option Timer) (live : Replies) (arrivals : ℕ)
    (completed : Option TcpAckHeader) (n : ℕ) (s : Sender) (list : List Segment) (step : Step) (host' : HostState) (o : Rows) : Prop
    extends Left src host pos a old live arrivals completed list step host' o where
  holds : Holds o.tcp o.board o.row (deadline o.tcp) n s
  timed : Timed s
  /-- An event for the next departure, unless the last one was set for the same time. -/
  departure : step.departure.map (·.time_ns.val) = s.departure.filter (fun d => decide (d ≠ a.row.armed_ns.val))

/-- The rows after a step are those of the flow. -/
theorem Left.at {src : Source} {host host' : HostState} {pos : Usize} {a o : Rows} {old : Option Timer} {live : Replies} {arrivals : ℕ}
    {completed : Option TcpAckHeader} {list : List Segment} {step : Step} (w : At src host pos a)
    (d : Left src host pos a old live arrivals completed list step host' o) : At src host' pos o := by
  have lt : pos.val < host.generators.val.length := (List.getElem?_eq_some_iff.mp w.position).1
  have fr := d.frame
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fr]; simp only [place, alloc.vec.Vec.set_val_eq, List.getElem?_set_self lt]
  · rw [d.gen]; exact w.flow
  · rw [d.gen]; rfl
  · rw [fr, d.table]; rfl
  · rw [d.table, d.others.1]; rfl
  · rw [d.others.1]; exact w.boards
  · rw [d.table, d.others.2]; exact ⟨_, rfl, rfl⟩
  · rw [d.others.2]; exact w.rows

private theorem arm_deadline {src : Source} {g : Tcp} {timer : Option TcpTimerState}
    (installed : timer.map clock = install src g false) :
    deadline (armed g timer) = requested src g := by
  cases h : g.active_timer with
  | some old =>
    simp [install, TcpHost.installation, h] at installed
    subst timer
    simp [armed, deadline, requested, h]
  | none =>
    by_cases live : g.highest_ack.val < g.next_sequence.val
    · rw [TcpProof.Host.install_eq _ _ _ ⟨rfl, h, live⟩] at installed
      cases timer with
      | none => contradiction
      | some t =>
        have e : t.deadline_ns.val = src.now.val + g.rto_ns.val :=
          congrArg TcpHost.Timer.deadline (Option.some.inj installed)
        simp [armed, deadline, requested, e, h, not_le.mpr live]
    · simp [install, TcpHost.installation, h, live] at installed
      subst timer
      simp [armed, deadline, requested, h, le_of_not_gt live]

/-- `arm` writes the time of the event that it asks for. -/
theorem arm_frame {g : Tcp} {b : Board} {row row' : Row} {o : Option U64} (run : sack.bbr.arm g b row = ok (o, row')) :
    row' = { row with armed_ns := o.getD row.armed_ns } := by
  unfold sack.bbr.arm at run
  obtain ⟨d, -, run⟩ := stepped run
  cases d with
  | none => rw [ok.injEq, Prod.mk.injEq] at run; obtain ⟨rfl, rfl⟩ := run; rfl
  | some t =>
    dsimp only at run
    split_ifs at run <;> (rw [ok.injEq, Prod.mk.injEq] at run; obtain ⟨rfl, rfl⟩ := run; rfl)

/-- The end of a step hands over the timer that the rule withdrew. -/
theorem closing_superseded {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {live : Replies} {gen : Generator}
    {sup : Option scalar.SupersededTimer} {completed : Option TcpAckHeader} {g : Tcp} {b : Board} {row : Row} {out : alloc.vec.Vec sack.Segment}
    {step : Step} (run : closing src host pos a live gen sup completed g b row out = ok (.Ok step, host')) : step.superseded = sup := by
  unfold closing at run
  obtain ⟨⟨o3, row2⟩, -, run⟩ := stepped run
  dsimp only at run
  obtain ⟨⟨row3, departure⟩, -, run⟩ := stepped run
  try dsimp only at run
  obtain ⟨⟨result, gen1, g1, i⟩, -, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ps =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨result, g2⟩, -, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok timer =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨gs, -, run⟩ := stepped run
  simp only [scalar.tcp.store, lift, bind_ok] at run
  obtain ⟨result, -, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sourced =>
  simp only [bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  rw [← run.1]

/-- **The end of a step, on every successful call.** `g`, `b` and `row` are the rows after the rule. -/
theorem closing_left {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {live : Replies} {gen : Generator}
    {sup : Option scalar.SupersededTimer} {completed : Option TcpAckHeader} {g : Tcp} {b : Board} {row : Row} {out : alloc.vec.Vec sack.Segment}
    {arrivals : ℕ} {step : Step} {old : Option Timer} (flight : g.bytes_in_flight.val = g.next_sequence.val - g.highest_ack.val)
    (kept : (g.active_timer = old ∧ sup = none) ∨ (g.active_timer = none ∧ sup = old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩))
    (same : g.total_bytes = a.tcp.total_bytes ∧ g.mss_bytes = a.tcp.mss_bytes ∧ g.ack_size_bytes = a.tcp.ack_size_bytes)
    (last : g.last_attempt = a.tcp.last_attempt) (generation : g.timer_generation = a.tcp.timer_generation)
    (still : row = { a.row with state := row.state, first := row.first, «end» := row.end, packets := row.packets })
    (from' : gen = { a.gen with feedback.arrivals := gen.feedback.arrivals })
    (count : gen.feedback.arrivals.val = a.gen.feedback.arrivals.val + arrivals)
    (run : closing src host pos a live gen sup completed g b row out = ok (.Ok step, host')) :
    ∃ o o3, Left src host pos a old live arrivals completed (out.val.map segmentOf) step host' o ∧ deadline o.tcp = requested src g ∧
      o.tcp = { g with last_attempt := o.tcp.last_attempt, timer_generation := o.tcp.timer_generation, active_timer := o.tcp.active_timer } ∧
      o.board = b ∧ sack.bbr.arm g b row = ok (o3, o.row) ∧ step.departure = tickOf src o.row o3 := by
  unfold closing at run
  obtain ⟨⟨o3, row2⟩, r, run⟩ := stepped run
  have frame := arm_frame r
  have armed' : row2.armed_ns = o3.getD row.armed_ns := by rw [frame]
  dsimp only at run
  obtain ⟨⟨row3, departure⟩, e, run⟩ := stepped run
  have e' : row3 = row2 ∧ departure = tickOf src row2 o3 := by
    cases o3 <;> (rw [ok.injEq, Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.symm⟩)
  obtain ⟨rfl, rfl⟩ := e'
  clear e
  try dsimp only at run
  obtain ⟨⟨result, gen1, g1, i⟩, call, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ps =>
  have sent := attempts_spec call
  rw [show (alloc.vec.Vec.deref out).val = out.val by simp [alloc.vec.Vec.deref]] at sent
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨result, g2⟩, arm, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok timer =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨gs, status, run⟩ := stepped run
  have gs' : gs = if g2.highest_ack ≥ g2.total_bytes then .Finished else .Blocked := by
    split_ifs at status ⊢ <;> (rw [ok.injEq] at status; exact status.symm)
  simp only [scalar.tcp.store, lift, bind_ok] at run
  obtain ⟨result, sum, run⟩ := stepped run
  cases result with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sourced =>
  simp only [bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  have flight1 : g1.bytes_in_flight.val = g1.next_sequence.val - g1.highest_ack.val := by
    rw [sent.transport]; exact flight
  obtain ⟨g2eq, clockEq⟩ := arm_ran flight1 arm
  have g1eq := sent.transport
  have time : deadline g2 = requested src g := by
    rw [g2eq, arm_deadline clockEq, g1eq]; rfl
  have len : (UScalar.cast .U64 ps.len).val = (out.val.map segmentOf).length := by simpa using sent.length
  have started : ∀ t', timer = some t' → g1.active_timer = none ∧ g1.highest_ack.val < g1.next_sequence.val := by
    intro t' e
    rw [e] at clockEq
    have := (TcpProof.Host.installs_iff src g1 false).mp (by rw [← clockEq]; rfl)
    exact this.2
  have active : g1.active_timer = g.active_timer := by rw [g1eq]
  have generation' : g1.timer_generation = a.tcp.timer_generation := by rw [g1eq]; exact generation
  refine ⟨⟨storeRow gen1 g2, g2, b, row3, tableOf src a live b row3, a.boards, a.rows⟩, o3, ?_, time, ?_, rfl, r, rfl⟩
  swap
  · show g2 = _
    rw [g2eq, g1eq]
    cases timer <;> rfl
  constructor
  case length => exact sent.length
  case packet => exact sent.packet
  case event =>
    intro c mem
    change (tickOf src row3 o3) = some c at mem
    have token : row3.token = a.row.token := by rw [frame, still]
    cases o3 with
    | none => cases mem
    | some x => cases mem; rw [token]
  case armed =>
    show row3.armed_ns = _
    have k : row.armed_ns = a.row.armed_ns := by rw [still]
    rw [armed', k]
    cases o3 <;> rfl
  case timer =>
    show (g2.active_timer = old ∧ timer = none ∧ sup = none) ∨ (timer = g2.active_timer ∧ sup = _)
    cases timer with
    | none =>
      have : g2.active_timer = g.active_timer := by rw [g2eq]; exact active
      rcases kept with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact .inl ⟨this.trans k1, rfl, k2⟩
      · exact .inr ⟨(this.trans k1).symm, k2⟩
    | some t' =>
      refine .inr ⟨by rw [g2eq]; rfl, ?_⟩
      have none' := (started t' rfl).1
      rw [active] at none'
      rcases kept with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [k2, ← k1, none']; rfl
      · exact k2
  case new =>
    intro t' mem
    change timer = some t' at mem
    subst mem
    have en := (TcpProof.Host.installs_iff src g1 false).mp (by rw [← clockEq]; rfl)
    rw [TcpProof.Host.install_eq _ _ _ en] at clockEq
    have q := Option.some.inj clockEq
    rw [q, generation', g2eq]
    rfl
  case completed => rfl
  case tcp =>
    show g2.total_bytes = _ ∧ g2.mss_bytes = _ ∧ g2.ack_size_bytes = _
    rw [g2eq, g1eq]
    cases timer <;> exact same
  case last =>
    show g2.last_attempt = _
    rw [g2eq, g1eq, ← last]
    cases timer <;> rfl
  case generation =>
    show g2.timer_generation.val = _ + timer.isSome.toNat
    cases timer with
    | none => rw [g2eq]; exact congrArg _ generation'
    | some t' =>
      have en := (TcpProof.Host.installs_iff src g1 false).mp (by rw [← clockEq]; rfl)
      rw [TcpProof.Host.install_eq _ _ _ en] at clockEq
      have q := congrArg TcpHost.Timer.generation (Option.some.inj clockEq)
      rw [g2eq, ← generation']
      exact q
  case row =>
    show row3 = _
    rw [frame, still]
  case packets =>
    show gen1.packets_emitted.val = _
    rw [sent.count, congrArg (·.packets_emitted) from']
  case bytes =>
    show gen1.bytes_emitted.val = _
    rw [sent.bytes, congrArg (·.bytes_emitted) from']
  case feedback =>
    show gen1.feedback.arrivals.val = _
    rw [sent.generator]; exact count
  case gen =>
    show storeRow gen1 g2 = storeRow _ g2
    congr 1
    rw [sent.generator, from']
    rfl
  case next => exact sent.advance
  case sourced => exact (add_ok sum).trans (by rw [len])
  case table => rfl
  case others => exact ⟨rfl, rfl⟩
  case frame =>
    rw [gs']
    rfl

theorem closing_spec {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {live : Replies} {gen : Generator}
    {sup : Option scalar.SupersededTimer} {completed : Option TcpAckHeader} {g : Tcp} {b : Board} {row : Row} {out : alloc.vec.Vec sack.Segment}
    {n arrivals : ℕ} {s : Sender} {step : Step} {old : Option Timer}
    (h : Holds g b row (requested src g) n s) (hn : n ≤ topBudget) (t : Timed s)
    (kept : (g.active_timer = old ∧ sup = none) ∨ (g.active_timer = none ∧ sup = old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩))
    (same : g.total_bytes = a.tcp.total_bytes ∧ g.mss_bytes = a.tcp.mss_bytes ∧ g.ack_size_bytes = a.tcp.ack_size_bytes)
    (last : g.last_attempt = a.tcp.last_attempt) (generation : g.timer_generation = a.tcp.timer_generation)
    (still : row = { a.row with state := row.state, first := row.first, «end» := row.end, packets := row.packets })
    (from' : gen = { a.gen with feedback.arrivals := gen.feedback.arrivals })
    (count : gen.feedback.arrivals.val = a.gen.feedback.arrivals.val + arrivals)
    (run : closing src host pos a live gen sup completed g b row out = ok (.Ok step, host')) :
    ∃ o, Done src host pos a old live arrivals completed n s (out.val.map segmentOf) step host' o := by
  obtain ⟨o3, row2, r, frame, dep, -⟩ := arm_spec h hn
  obtain ⟨o, o3', left, time, shape, rfl, r', event⟩ := closing_left h.flight kept same last generation still from' count run
  obtain ⟨rfl, rfl⟩ : o3 = o3' ∧ row2 = o.row := by have := r.symm.trans r'; rwa [ok.injEq, Prod.mk.injEq] at this
  refine ⟨o, { left with holds := ?_, timed := t, departure := ?_ }⟩
  · rw [time, frame, shape]
    exact hosted (h.armed _) _ _ _
  · rw [event, ← show row.armed_ns = a.row.armed_ns by rw [still], ← dep]
    cases o3 <;> rfl

/-! ## The four steps -/

/-- No timer runs before a call of `tcp::arm`: it starts one if and only if something is outstanding. -/
private theorem starts {src : Source} {g : Tcp} {b : Board} {row : Row} {n : ℕ} {s : Sender} (off : g.active_timer = none)
    (h : Holds g b row (some (src.now.val + g.rto_ns.val)) n s) (t : Timed s) : requested src g = some (src.now.val + g.rto_ns.val) := by
  unfold Timed at t
  rw [h.tcp] at t
  have no : ¬ g.next_sequence.val ≤ g.highest_ack.val := fun c => by cases t.mpr c
  unfold requested deadline
  rw [off, ite_eq_right no]; rfl

private theorem segments_nil : (alloc.vec.Vec.new sack.Segment).val = [] := rfl

/-- **The flow begins.** `sent` says that its first packet has left with the event that starts it. Then this step sends nothing. -/
theorem start_spec {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {step : Step} {sent : Bool} (w : At src host pos a)
    (o : Opens a.tcp a.board a.row sent) (off : a.tcp.active_timer = none) (early : src.now.val ≤ lastTime)
    (pace : Paces (opens a.tcp a.row src.now.val) src.now.val)
    (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) :
    let s := BbrSpec.Sender.begin a.row.seed.val a.row.key.val a.tcp.mss_bytes.val a.tcp.total_bytes.val (knownOf a.row) src.now.val
    ∃ list o', before a.tcp sent ++ list = s.2 ∧
      Done src host pos a none a.table.live 0 none (startBudget a.tcp.mss_bytes.val + a.tcp.mss_bytes.val + 1) s.1 list step host' o' := by
  dsimp only
  obtain ⟨g', b', row', out', call, holds, list, -, still⟩ := begin_spec o src.now early pace (alloc.vec.Vec.new _) segments_nil
  rw [start_eq w, call, bind_ok] at run
  have timed : Timed (BbrSpec.Sender.begin a.row.seed.val a.row.key.val a.tcp.mss_bytes.val a.tcp.total_bytes.val (knownOf a.row) src.now.val).1 := by
    rw [begin_opens]; exact finish_timed _ _ _
  have off' : g'.active_timer = none := by rw [still.gen]; exact off
  have most := o.admitted.2.1
  have small : startBudget a.tcp.mss_bytes.val + a.tcp.mss_bytes.val + 1 ≤ topBudget := by unfold startBudget topBudget; omega
  obtain ⟨o', done⟩ := closing_spec (a := a) (old := none) (arrivals := 0) (by rw [starts off' holds timed]; exact holds) small timed (.inl ⟨off', rfl⟩)
    ⟨by rw [still.gen], by rw [still.gen], by rw [still.gen]⟩ (by rw [still.gen]) (by rw [still.gen]) (by rw [still.row]) rfl rfl run
  exact ⟨_, o', list, done⟩

/-- **The resend timer runs out.** -/
theorem expiry_spec {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {step : Step} {n : ℕ} {s : Sender} (w : At src host pos a)
    (h : Holds a.tcp a.board a.row (deadline a.tcp) n s) (t : Timed s) (due : deadline a.tcp = some src.now.val)
    (fits : Within s n (timeoutCost s) src.now.val) (pace : Paces (expired s src.now.val) src.now.val)
    (run : scalar.host.bbr.step src host pos .Expiry = ok (.Ok step, host')) :
    ∃ o', Done src host pos a none a.table.live 0 none (n + timeoutCost s) (s.onTimeout src.now.val).1 (s.onTimeout src.now.val).2 step host' o' := by
  have flying : a.tcp.highest_ack.val < a.tcp.next_sequence.val := by
    unfold Timed at t
    rw [h.tcp] at t
    change deadline a.tcp = none ↔ a.tcp.next_sequence.val ≤ a.tcp.highest_ack.val at t
    by_contra c
    have := t.mpr (by omega)
    rw [due] at this; cases this
  have runs : s.tcp.timer = some src.now.val := by rw [h.tcp]; exact due
  obtain ⟨g', b', row', out', call, holds, list, gen, row⟩ :=
    on_timeout_joined (hosted h a.tcp.last_attempt a.tcp.timer_generation none) src.now due flying fits pace (alloc.vec.Vec.new _) segments_nil
  rw [expiry_eq w, call, bind_ok] at run
  have timed : Timed (s.onTimeout src.now.val).1 := by rw [onTimeout_eq runs]; exact finish_timed _ _ _
  have off' : g'.active_timer = none := by rw [gen]
  have time : requested src g' = if g'.next_sequence.val ≤ g'.highest_ack.val then none else some (src.now.val + g'.rto_ns.val) := by
    unfold requested deadline; rw [off']; rfl
  obtain ⟨o', done⟩ := closing_spec (a := a) (old := none) (arrivals := 0) (by rw [time]; exact holds) fits.budget timed (.inl ⟨off', rfl⟩)
    ⟨by rw [gen], by rw [gen], by rw [gen]⟩ (by rw [gen]) (by rw [gen]) (by rw [row]) rfl rfl run
  rw [list] at done
  exact ⟨o', done⟩

private theorem kept_or (src : Source) (old : Option Timer) (a : sack.TimerAction) :
    (retained old a = old ∧ cancelled src old a = none) ∨ (retained old a = none ∧ cancelled src old a = old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩) := by
  cases a
  · exact .inr ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-- **A departure event.** If the sender has no departure at this time, the step changes nothing in it. -/
theorem tick_spec {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {step : Step} {n : ℕ} {s : Sender} (w : At src host pos a)
    (h : Holds a.tcp a.board a.row (deadline a.tcp) n s) (t : Timed s)
    (fits : Within s n (sendCost s) src.now.val) (pace : Paces s src.now.val)
    (run : scalar.host.bbr.step src host pos .Tick = ok (.Ok step, host')) :
    ∃ o', Done src host pos a a.tcp.active_timer a.table.live 0 none (n + sendCost s) (s.onTick src.now.val).1 (s.onTick src.now.val).2 step host' o' := by
  obtain ⟨action, g', b', row', out', call, list, still, hit, miss⟩ := on_tick_spec h src.now fits pace (alloc.vec.Vec.new _) segments_nil
  rw [tick_eq w, call, bind_ok] at run
  have timed := onTick_timed t src.now.val
  have active : g'.active_timer = a.tcp.active_timer := by rw [still.gen]
  have holds : Holds g' b' row' (timerAfter action (src.now.val + g'.rto_ns.val) (deadline a.tcp)) (n + sendCost s) (s.onTick src.now.val).1 ∨
      (action = .Keep ∧ Holds g' b' row' (deadline a.tcp) (n + sendCost s) (s.onTick src.now.val).1) := by
    by_cases c : s.departure = some src.now.val
    · exact .inl (hit c)
    · obtain ⟨rfl, rfl, rfl, rfl, -, e⟩ := miss c
      refine .inr ⟨rfl, ?_⟩
      rw [e]; exact h.budget (by omega)
  have time : Holds g' b' row' (requested src { g' with active_timer := retained g'.active_timer action }) (n + sendCost s) (s.onTick src.now.val).1 := by
    rw [active]
    rcases holds with x | ⟨rfl, x⟩
    · rw [requested_action x timed]; exact x
    · have q := timed
      unfold Timed at q
      rw [x.tcp] at q
      change deadline a.tcp = none ↔ g'.next_sequence.val ≤ g'.highest_ack.val at q
      have : requested src { g' with active_timer := retained a.tcp.active_timer .Keep } = deadline a.tcp := by
        show (deadline a.tcp <|> if g'.next_sequence.val ≤ g'.highest_ack.val then none else some (src.now.val + g'.rto_ns.val)) = deadline a.tcp
        cases e : deadline a.tcp with
        | none => rw [ite_eq_left (q.mp e)]; rfl
        | some x => rfl
      rw [this]; exact x
  obtain ⟨o', done⟩ := closing_spec (a := a) (old := a.tcp.active_timer) (arrivals := 0) (hosted time g'.last_attempt g'.timer_generation _) fits.budget timed
    (by rw [active]; exact kept_or src _ action)
    ⟨by rw [still.gen], by rw [still.gen], by rw [still.gen]⟩ (by rw [still.gen]) (by rw [still.gen]) (by rw [still.row]) rfl rfl run
  rw [list] at done
  exact ⟨o', done⟩

/-- **An ACK.** `header` and `blocks` are what the sender reads. -/
theorem feedback_spec {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {step : Step} {n : ℕ} {s : Sender} {p : Packet}
    (w : At src host pos a) (h : Holds a.tcp a.board a.row (deadline a.tcp) n s)
    (good : ∀ header blocks live, Decoded p a.table.live live header blocks →
      let ack := ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩
      Whole.Ack s ack ∧ RateOk s ack src.now.val ∧
      Paces ((judged s ack src.now.val).updateOnAck (heard s ack src.now.val).2 s.checkAppLimited.conn.inflight src.now.val) src.now.val)
    (fits : Within s n (ackCost s) src.now.val)
    (run : scalar.host.bbr.step src host pos (.Feedback p) = ok (.Ok step, host')) :
    ∃ header blocks live o', Decoded p a.table.live live header blocks ∧
      let r := s.onAck (ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩) src.now.val
      Done src host pos a a.tcp.active_timer live 1
        (if a.tcp.highest_ack < a.tcp.total_bytes ∧ o'.tcp.highest_ack = a.tcp.total_bytes then some { header with acknowledgment := a.tcp.total_bytes } else none)
        (n + ackCost s) r.1 r.2 step host' o' := by
  obtain ⟨header, blocks, live, gen, read, count, decoded⟩ : ∃ header blocks live gen,
      scalar.host.bbr.read_ack a.table p = ok (.Ok (header, blocks), { a.table with live }) ∧
      scalar.apply_generator_feedback a.gen src.node = ok (.Ok (), gen) ∧ Decoded p a.table.live live header blocks := by
    simp only [scalar.host.bbr.step, generator_mut w, bind_ok, uncurry, w.kind, w.mode, image.TcpReceivers.sack_mut] at run
    obtain ⟨⟨r, table⟩, read, run⟩ := stepped run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok x =>
    obtain ⟨header, blocks⟩ := x
    obtain ⟨e, decoded⟩ := read_ack_spec read
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r, gen⟩, count, run⟩ := stepped run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u => exact ⟨header, blocks, table.live, gen, by rw [read, ← e], count, decoded⟩
  obtain ⟨whole, rate, pace⟩ := good header blocks live decoded
  obtain ⟨action, g', b', row', out', call, holds, list, total, mss, size, still, row⟩ :=
    on_ack_joined h ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩ whole src.now fits rate pace (alloc.vec.Vec.new _) segments_nil
  obtain ⟨updated, plus⟩ := feedback_count count
  rw [feedback_eq w read count, call, bind_ok] at run
  have timed : Timed (s.onAck (ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩) src.now.val).1 := by
    rw [onAck_eq]; exact finish_timed _ _ _
  have active : g'.active_timer = a.tcp.active_timer := by rw [still]
  have time : Holds g' b' row' (requested src { g' with active_timer := retained g'.active_timer action }) (n + ackCost s)
      (s.onAck (ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩) src.now.val).1 := by
    rw [active, requested_action holds timed]; exact holds
  obtain ⟨o', done⟩ := closing_spec (a := a) (old := a.tcp.active_timer) (arrivals := 1) (hosted time g'.last_attempt g'.timer_generation _) fits.budget timed
    (by rw [active]; exact kept_or src _ action) ⟨total, mss, size⟩ (by rw [still]) (by rw [still]) row updated plus run
  rw [list] at done
  refine ⟨header, blocks, live, o', decoded, ?_⟩
  have una : g'.highest_ack = o'.tcp.highest_ack := by
    have x := congrArg SackSpec.Sender.una (time.tcp.symm.trans done.holds.tcp)
    exact UScalar.eq_of_val_eq x
  have e : completion a.tcp { g' with active_timer := retained g'.active_timer action } header =
      if a.tcp.highest_ack < a.tcp.total_bytes ∧ o'.tcp.highest_ack = a.tcp.total_bytes then some { header with acknowledgment := a.tcp.total_bytes } else none := by
    unfold completion
    dsimp only
    rw [total, una]
    by_cases c1 : a.tcp.highest_ack < a.tcp.total_bytes <;> by_cases c2 : o'.tcp.highest_ack = a.tcp.total_bytes <;> simp [c1, c2]
  rw [← e]
  exact done

end BbrProof.Host
