import Proof.Dispatch.Attempts
import Proof.Dispatch.TcpIssued
import Proof.Dispatch.TcpInside
import Proof.Dispatch.SackBegin
import Proof.Dispatch.BbrBoards

/-! # The first window of a TCP sender

A TCP sender whose stage starts sends its first window at once. `Bursts` is this step on the
sending side of its host: the window is planned, its segments join the queue, and an
idle transmitter wakes. A flow with a SACK scoreboard at the host plans with `sack::step`, and every other flow with `tcp::prepare`, which
records the segments. A flow with BBR plans with `bbr::step`, which may also ask for the event of its next departure. `Attempted.bursts` says that the shipped calls take this step.
`Bursts.kept` and `Bursts.recorded` say what the run may rely on after it. -/

namespace DispatchProof.TcpBurst

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm
open TcpSend (ledger)

/-- **The sending side of a host.** `queue` holds the waiting packets with what a policy sees of
    them, and `busy` the packet in service. `sent` holds the segments of the flows that start here. -/
structure Port where
  queue : List Nat × List Seen
  busy : List Nat
  wake : Bool
  sourced : U64
  sent : TcpLedger.Table
  /-- The scoreboards of the senders with SACK. -/
  boards : Scores

/-- The sending side of the host `h`. `keep` accepts the flows of its senders. -/
def portOf (keep : event.FlowId → Bool) (x : Rust) (h : image.HostState) : Port where
  queue := (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
  busy := (h.in_service.map (·.val)).toList
  wake := h.tx_ready_pending
  sourced := h.sourced_packets
  sent := TcpLedger.slice keep x.tcp_sent_segments
  boards := scores h.tcp_receivers

/-- The event of the next departure of a sender with BBR: the packet of its row, and the time. -/
def ticking (node : event.NodeId) (t : event.PayloadId × U64) : scalar.ChildEmission := ⟨node, .PacingTimer, t.1, t.2⟩

theorem ticking_same {node : event.NodeId} {o o' : Option (event.PayloadId × U64)} (eq : o.map (ticking node) = o'.map (ticking node)) : o = o' := by
  cases o <;> cases o' <;> simp [ticking] at eq ⊢
  exact Prod.ext eq.1 eq.2

/-- **The plan of the first window**, on the shipped code. `count` is the number of LPs. The scoreboards of the host select the rule. -/
inductive Plans (node : event.NodeId) (count : Nat) (flow : event.FlowId) (now : U64)
    (g g' : image.FlowGeneratorState) (next next' : U64) (p p' : Port) (ps : List image.PacketDescriptor)
    (timer : Option image.TcpTimerState) (tick : Option (event.PayloadId × U64)) : Prop
  | plain {nodes : U64} {plan : scalar.TcpSendPlan} (off : sacked (scored p.boards) flow true = false) (free : ¬ WithBbr p.boards flow)
    (still : tick = none) (many : nodes.val = count)
    (prepares : scalar.tcp.prepare { node := node, nodes := nodes, flow := flow, now := now } g next p.sourced none true false =
      ok (.Ok plan, g', next', p'.sourced))
    (made : plan.packets.val = ps) (armed : plan.timer = timer)
    (records : scalar.tcp.record_attempts ledger p.sent plan.packets.deref = ok (.Ok (), p'.sent)) (keeps : p'.boards = p.boards)
  | sack {nodes : U64} {step : scalar.sack.Step} (on : sacked (scored p.boards) flow true = true) (free : ¬ WithBbr p.boards flow)
    (still : tick = none) (many : nodes.val = count)
    (steps : scalar.sack.step { node := node, nodes := nodes, flow := flow, now := now } (TcpTimeout.lone g next p.sourced p.boards)
      0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' p'.sourced p'.boards))
    (made : step.plan.packets.val = ps) (armed : step.plan.timer = timer) (keeps : p'.sent = p.sent)
  | paced {nodes : U64} {step : scalar.host.bbr.Step} (on : WithBbr p.boards flow) (many : nodes.val = count)
    (steps : scalar.host.bbr.step { node := node, nodes := nodes, flow := flow, now := now } (TcpTimeout.lone g next p.sourced p.boards)
      0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' p'.sourced p'.boards))
    (made : step.plan.packets.val = ps) (armed : step.plan.timer = timer) (departs : step.departure = tick.map (ticking node)) (keeps : p'.sent = p.sent)

/-- **The first window of a sender.** `count` is the number of LPs. The segments `ps` leave, `timer` is armed, `ready` wakes the transmitter, and
    `tick` is the next departure of a sender with BBR. -/
structure Bursts (node : event.NodeId) (count : Nat) (flow : event.FlowId) (now : U64)
    (g g' : image.FlowGeneratorState) (next next' : U64) (p p' : Port) (ps : List image.PacketDescriptor)
    (timer : Option image.TcpTimerState) (ready : Option event.PayloadId) (tick : Option (event.PayloadId × U64)) : Prop where
  plans : Plans node count flow now g g' next next' p p' ps timer tick
  queue : p'.queue = line now p.queue ps
  busy : p'.busy = p.busy
  wakes : ready.map (·.val) = TcpTimeout.wakes p.busy p.wake p'.queue.1
  wake : p'.wake = (p.wake || ready.isSome)

/-- State and time fix the plan. -/
theorem Plans.once {node : event.NodeId} {count : Nat} {flow : event.FlowId} {now : U64}
    {g g1 g2 : image.FlowGeneratorState} {next next1 next2 : U64} {p p1 p2 : Port} {ps1 ps2 : List image.PacketDescriptor}
    {timer1 timer2 : Option image.TcpTimerState} {tick1 tick2 : Option (event.PayloadId × U64)}
    (one : Plans node count flow now g g1 next next1 p p1 ps1 timer1 tick1) (two : Plans node count flow now g g2 next next2 p p2 ps2 timer2 tick2) :
    g2 = g1 ∧ next2 = next1 ∧ p2.sourced = p1.sourced ∧ p2.sent = p1.sent ∧ p2.boards = p1.boards ∧ ps2 = ps1 ∧ timer2 = timer1 ∧ tick2 = tick1 := by
  cases one with
  | @plain n plan off free still many prepares made armed records keeps =>
    cases two with
    | sack on => rw [off] at on; cases on
    | paced on => exact absurd on free
    | @plain n' plan' _ _ still' many' prepares' made' armed' records' keeps' =>
      obtain rfl : n' = n := UScalar.eq_of_val_eq (many'.trans many.symm)
      have eq := same (prepares.symm.trans prepares')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl, rfl, sourced⟩ := eq
      have eq := same (records.symm.trans records')
      simp only [Prod.mk.injEq, true_and] at eq
      exact ⟨rfl, rfl, sourced.symm, eq.symm, keeps'.trans keeps.symm, made'.symm.trans made, armed'.symm.trans armed, still'.trans still.symm⟩
  | @sack n step on free still many steps made armed keeps =>
    cases two with
    | plain off => rw [on] at off; cases off
    | paced on => exact absurd on free
    | @sack n' step' _ _ still' many' steps' made' armed' keeps' =>
      obtain rfl : n' = n := UScalar.eq_of_val_eq (many'.trans many.symm)
      obtain ⟨step_eq, host⟩ := Prod.mk.inj (same (steps.symm.trans steps'))
      obtain rfl := core.result.Result.Ok.inj step_eq
      obtain ⟨g, next, sourced, boards⟩ := TcpTimeout.lone_same host
      exact ⟨g.symm, next.symm, sourced.symm, keeps'.trans keeps.symm, boards.symm, made'.symm.trans made, armed'.symm.trans armed, still'.trans still.symm⟩
  | @paced n step on many steps made armed departs keeps =>
    cases two with
    | plain _ free => exact absurd on free
    | sack _ free => exact absurd on free
    | @paced n' step' _ many' steps' made' armed' departs' keeps' =>
      obtain rfl : n' = n := UScalar.eq_of_val_eq (many'.trans many.symm)
      obtain ⟨step_eq, host⟩ := Prod.mk.inj (same (steps.symm.trans steps'))
      obtain rfl := core.result.Result.Ok.inj step_eq
      obtain ⟨g, next, sourced, boards⟩ := TcpTimeout.lone_same host
      exact ⟨g.symm, next.symm, sourced.symm, keeps'.trans keeps.symm, boards.symm, made'.symm.trans made, armed'.symm.trans armed,
        ticking_same (departs'.symm.trans departs)⟩

/-- **State and time fix the first window.** -/
theorem Bursts.once {node : event.NodeId} {count : Nat} {flow : event.FlowId} {now : U64}
    {g g1 g2 : image.FlowGeneratorState} {next next1 next2 : U64} {p p1 p2 : Port} {ps1 ps2 : List image.PacketDescriptor}
    {timer1 timer2 : Option image.TcpTimerState} {ready1 ready2 : Option event.PayloadId} {tick1 tick2 : Option (event.PayloadId × U64)}
    (one : Bursts node count flow now g g1 next next1 p p1 ps1 timer1 ready1 tick1)
    (two : Bursts node count flow now g g2 next next2 p p2 ps2 timer2 ready2 tick2) :
    g2 = g1 ∧ next2 = next1 ∧ p2 = p1 ∧ ps2 = ps1 ∧ timer2 = timer1 ∧ ready2 = ready1 ∧ tick2 = tick1 := by
  obtain ⟨rfl, rfl, sourced, sent, boards, rfl, rfl, rfl⟩ := one.plans.once two.plans
  have queue := two.queue.trans one.queue.symm
  have ready : ready2 = ready1 := by
    have wakes := two.wakes
    rw [queue, ← one.wakes] at wakes
    cases ready1 <;> cases ready2 <;> simp at wakes ⊢
    exact UScalar.eq_of_val_eq wakes
  subst ready
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  have wake := two.wake.trans one.wake.symm
  have busy := two.busy.trans one.busy.symm
  cases p1; cases p2
  simp_all

/-- **The shipped calls take this step.** `apart` says that no waiting packet has the id of a new
    one. -/
theorem _root_.DispatchProof.HostArm.Attempted.bursts {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {h h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize}
    {g g' : image.FlowGeneratorState} {choice : Option (U64 × U64)} {nodes cursor sourced : U64}
    {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {blank out : Children}
    (A : Attempted SPRAY x y node a flow scalar.tcp.Request.START h h' i position g g' choice nodes cursor sourced plan sent ready
      blank out) {keep : event.FlowId → Bool} (on : keep flow = true)
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries) (plain : sacked h.tcp_receivers flow true = false)
    (free : ¬ WithBbr (scores h.tcp_receivers) flow) (apart : ∀ o ∈ h.queue.contents, ∀ p ∈ plan.packets.val, o.val ≠ p.id.val) :
    Bursts node.id x.image.nodes.val.length flow a.key.time_ns g g' h.next_payload_seq
      h'.next_payload_seq (portOf keep x h) (portOf keep y h') plan.packets.val plan.timer ready none := by
  obtain rfl : choice = none := by
    have := A.chooses
    simp only [scalar.tcp.Request.START, scalar.tcp.select] at this
    simpa using this.symm
  have prepares := A.prepares
  have own : ∀ p ∈ plan.packets.deref.val, p.flow = flow := fun p mem => by
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem (show p ∈ plan.packets.val by simpa [alloc.vec.Vec.deref] using mem)
    exact ((TcpMade.prepared prepares).1.each i _ (List.getElem?_eq_getElem inside)).2.1
  have line := A.line apart
  obtain ⟨q, pending, seq, shape⟩ := A.row
  refine ⟨.plain (nodes := nodes) (plan := plan) ((sacked_scored _ _).trans plain) free rfl A.size ?_ rfl rfl ?_ (by rw [shape]; rfl), line, by rw [shape]; rfl, ?_, A.wake.2⟩
  · simp only [scalar.tcp.Request.START] at prepares
    rw [shape]; exact prepares
  · change _ = ok (_, TcpLedger.slice keep y.tcp_sent_segments)
    rw [A.segments]
    exact TcpLedger.recorded_slice sorted own on A.records
  · exact A.wake.1

/-- **What the release of a sender with SACK did.** The step ran on the host `h`, and its window left the host. The ledger of the
    segments stays, because the sender has its own scoreboard. -/
structure Filled (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId) (h h1 h' : image.HostState)
    (i : stage_index.HostStageSlot) (position : Usize) (nodes : U64) (step : scalar.sack.Step) (ready : Option event.PayloadId)
    (blank out : Children) : Prop extends Installed SPRAY x y node a h h1 h' step.plan x.tcp_sent_segments ready (TcpSend.issues a step.plan.timer ready) blank out where
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  board : sacked h.tcp_receivers flow true = true
  free : ¬ WithBbr (scores h.tcp_receivers) flow
  size : nodes.val = x.image.nodes.val.length
  steps : scalar.sack.step { node := node.id, nodes := nodes, flow := flow, now := a.key.time_ns } h position .Start = ok (.Ok step, h1)

/-- The step of a sender with SACK is this step. -/
theorem Filled.bursts {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {h h1 h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize} {nodes : U64} {step : scalar.sack.Step}
    {ready : Option event.PayloadId} {blank out : Children} (A : Filled SPRAY x y node a flow h h1 h' i position nodes step ready blank out)
    {g g' : image.FlowGeneratorState} {s m s' : image.TcpGenerator} {zs : List sack.Segment}
    (B : TcpTimeout.Begun { node := node.id, nodes := nodes, flow := flow, now := a.key.time_ns } h h1 position step g g' s m s' zs)
    {keep : event.FlowId → Bool} (apart : ∀ o ∈ h.queue.contents, ∀ p ∈ step.plan.packets.val, o.val ≠ p.id.val) :
    Bursts node.id x.image.nodes.val.length flow a.key.time_ns g g' h.next_payload_seq
      h'.next_payload_seq (portOf keep x h) (portOf keep y h') step.plan.packets.val step.plan.timer ready none := by
  obtain ⟨q, pending, seq, shape⟩ := A.port
  obtain ⟨table, senders, gens, cursor, sourced, _, _, frame⟩ := B.frame
  refine ⟨.sack (nodes := nodes) (step := step) ((sacked_scored _ _).trans A.board) A.free rfl A.size ?_ rfl rfl ?_, A.line apart, ?_, A.wake.1, A.wake.2⟩
  · rw [shape]; exact B.alone
  · exact congrArg (TcpLedger.slice keep) A.segments
  · rw [shape, frame]; rfl

/-- **What the release of a sender with BBR did.** The step ran on the host `h`. Its packet left the host, and `tick` is its next departure. -/
structure Poured (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId) (h h1 h' : image.HostState)
    (i : stage_index.HostStageSlot) (position : Usize) (nodes : U64) (step : scalar.host.bbr.Step) (ready : Option event.PayloadId)
    (blank out : Children) : Prop extends
    Installed SPRAY x y node a h h1 h' step.plan x.tcp_sent_segments ready (TcpSend.issues a step.plan.timer ready ++ step.departure.toList) blank out where
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  board : WithBbr (scores h.tcp_receivers) flow
  size : nodes.val = x.image.nodes.val.length
  steps : scalar.host.bbr.step { node := node.id, nodes := nodes, flow := flow, now := a.key.time_ns } h position .Start = ok (.Ok step, h1)

open BbrProof.Host BbrCall in
/-- The step of a sender with BBR is this step. -/
theorem Poured.bursts {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {h h1 h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize} {nodes : U64} {step : scalar.host.bbr.Step}
    {ready : Option event.PayloadId} {blank out : Children} (A : Poured SPRAY x y node a flow h h1 h' i position nodes step ready blank out)
    {b o : Rows} {segments : List sack.Segment}
    (W : Went { node := node.id, nodes := nodes, flow := flow, now := a.key.time_ns } h position b b.tcp.active_timer b.table.live 0 none step h1 o segments)
    {keep : event.FlowId → Bool} (apart : ∀ o ∈ h.queue.contents, ∀ p ∈ step.plan.packets.val, o.val ≠ p.id.val) :
    ∃ tick, step.departure = tick.map (ticking node.id) ∧
    Bursts node.id x.image.nodes.val.length flow a.key.time_ns b.gen o.gen h.next_payload_seq
      h'.next_payload_seq (portOf keep x h) (portOf keep y h') step.plan.packets.val step.plan.timer ready tick := by
  obtain ⟨q, pending, seq, shape⟩ := A.port
  have departs : step.departure = (step.departure.map fun c => (c.payload, c.time_ns)).map (ticking node.id) := by
    cases is : step.departure with
    | none => rfl
    | some c =>
      have e := (W.departs is).1
      have p : c.payload = b.row.token := congrArg scalar.ChildEmission.payload e
      exact congrArg some (e.trans (by unfold ticking; dsimp only; rw [p]))
  refine ⟨_, departs, .paced (nodes := nodes) (step := step) A.board A.size ?_ rfl rfl departs ?_, A.line apart, ?_, A.wake.1, A.wake.2⟩
  · rw [shape]; exact start_alone W.rows A.steps W.place
  · exact congrArg (TcpLedger.slice keep) A.segments
  · rw [shape, W.left.frame]; rfl

/-! ## What the step keeps -/

open BbrProof.Host BbrCall in
/-- The step of a sender with BBR, read on the host with this sender alone. -/
theorem first_went {sel} {src : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {t : image.TcpGenerator} {next next' sourced sourced' : U64} {o o' : Scores}
    {step : scalar.host.bbr.Step} (kind : g.kind = .Tcp t) (own : g.flow = src.flow) (counted : Counted sel g) (boards : Boarded [g] o)
    (run : scalar.host.bbr.step src (TcpTimeout.lone g next sourced o) 0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) :
    ∃ a b out, a.gen = g ∧ a.tcp = t ∧ b.gen = g' ∧ Steady a.gen a.tcp a.board ∧
      Went src (TcpTimeout.lone g next sourced o) 0#usize a a.tcp.active_timer a.table.live 0 none step (TcpTimeout.lone g' next' sourced' o') b out ∧
      step.superseded = none := by
  have T := ((TcpCounts.counted_tcp kind).mp counted).1
  obtain ⟨a, b, out, rfl, rfl, steady, W, _, kept⟩ := start_went (host := TcpTimeout.lone g next sourced o) (pos := 0#usize) (gen := g) (g := t)
    (by simp [TcpTimeout.lone]) own kind T.valid (fun e is => (T.timer e is).1) (by simpa [TcpTimeout.lone] using boards) run
  have now := W.place.position
  simp [TcpTimeout.lone] at now
  exact ⟨a, b, out, rfl, rfl, now.symm, steady, W, kept⟩

/-- The step of a sender with SACK, read on the host with this sender alone. -/
theorem first_begun {sel} {src : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {next next' sourced sourced' : U64} {o o' : Scores}
    {step : scalar.sack.Step} (counted : Counted sel g)
    (run : scalar.sack.step src (TcpTimeout.lone g next sourced o) 0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) :
    ∃ s m s' zs, TcpTimeout.Begun src (TcpTimeout.lone g next sourced o) (TcpTimeout.lone g' next' sourced' o') 0#usize step g g' s m s' zs := by
  obtain ⟨k, k', s, m, s', zs, B⟩ := TcpTimeout.first_window (fun k s at' kind => by
    obtain rfl : g = k := Option.some.inj at'
    have := (TcpCounts.counted_tcp kind).mp counted
    exact ⟨this.1.within, this.1.valid.mss⟩) run
  obtain rfl : g = k := Option.some.inj B.sender
  obtain ⟨_, _, gens, _, _, _, set, eq⟩ := B.frame
  have one : (TcpTimeout.lone g' next' sourced' o').generators.val = gens.val := by rw [eq]
  rw [set] at one
  obtain rfl : g' = k' := by simpa [TcpTimeout.lone] using one
  exact ⟨s, m, s', zs, B⟩

section
variable {node : event.NodeId} {count : Nat} {flow : event.FlowId} {now : U64}
  {g g' : image.FlowGeneratorState} {next next' : U64} {p p' : Port} {ps : List image.PacketDescriptor}
  {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} {tick : Option (event.PayloadId × U64)}

/-- **The sender keeps its counters and its fixed part.** -/
theorem Bursts.kept {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready tick) (own : g.flow = flow) (counted : Counted sel g) (boards : Boarded [g] p.boards)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) :
    Counted sel g' ∧ fixedOf g' = fixedOf g := by
  cases B.plans with
  | plain _ _ _ _ prepares => exact TcpCounts.prepared counted prepares
  | sack _ _ _ _ steps =>
    obtain ⟨_, _, _, _, S⟩ := first_begun counted steps
    exact S.counted counted
  | paced _ _ steps =>
    obtain ⟨_, _, _, rfl, rfl, rfl, _, W, _⟩ := first_went kind own counted boards steps
    exact W.counted counted

/-- **Each new segment has its own number**, belongs to the flow and is data without a mark. -/
theorem Bursts.minted {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready tick) (own : g.flow = flow) (counted : Counted sel g) (boards : Boarded [g] p.boards)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) (low : node.val < count) :
    next'.val = next.val + ps.length ∧ ∀ q ∈ ps, q.id.val % count = node.val ∧ next.val ≤ q.id.val / count ∧
      q.id.val / count < next'.val ∧ q.flow = flow ∧ (∃ h, q.kind = .TcpData h) ∧ q.ecn_marked = false := by
  cases B.plans with
  | paced _ many steps made =>
    subst many made
    obtain ⟨_, _, _, rfl, rfl, rfl, _, W, _⟩ := first_went kind own counted boards steps
    refine ⟨W.used, fun q mem => ?_⟩
    obtain ⟨home, least, below⟩ := W.numbered low mem
    obtain ⟨own, kind, plain, _⟩ := W.each mem
    exact ⟨home, least, below, own, kind, plain⟩
  | sack _ _ _ many steps made =>
    subst many made
    obtain ⟨_, _, _, zs, S⟩ := first_begun counted steps
    refine ⟨S.used.trans (by rw [S.length]; rfl), fun q mem => ?_⟩
    obtain ⟨home, least, below⟩ := S.numbered low mem
    obtain ⟨own, kind, plain, _⟩ := S.each mem
    exact ⟨home, least, below, own, kind, plain⟩
  | @plain n plan _ _ _ many prepares made =>
  subst many made
  obtain ⟨made, _⟩ := TcpMade.prepared prepares
  have used : next'.val = next.val + plan.packets.val.length := made.used
  refine ⟨used, fun q mem => ?_⟩
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨⟨c, number, issue⟩, rest⟩ := made.each i _ (List.getElem?_eq_getElem inside)
  have number : c.val = next.val + i := number
  rw [DispatchProof.made issue]
  dsimp only
  rw [idOf_mod low, idOf_div low]
  exact ⟨rfl, by omega, by omega, rest⟩

/-- **Each new segment lies within the flow.** -/
theorem Bursts.inside {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready tick) (own : g.flow = flow) (counted : Counted sel g) (boards : Boarded [g] p.boards)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) : ∀ q ∈ ps, TcpLedger.Inside t.total_bytes q := by
  cases B.plans with
  | paced _ _ steps made =>
    subst made
    obtain ⟨_, _, _, rfl, rfl, rfl, _, W, _⟩ := first_went kind own counted boards steps
    exact fun q mem => (W.each mem).2.2.2
  | plain _ _ _ _ prepares made =>
    subst made
    exact TcpCounts.planned kind ((TcpCounts.counted_tcp kind).mp counted).1.within (fun _ _ is => by cases is) prepares
  | sack _ _ _ _ steps made =>
    subst made
    obtain ⟨s, _, _, _, S⟩ := first_begun counted steps
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (S.kind.symm.trans kind)
    exact fun q mem => (S.each mem).2.2.2

/-- **The sender's timer**: it stays, or a sender without a timer arms one in the future. -/
theorem Bursts.timed {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready tick) (own : g.flow = flow) (counted : Counted sel g) (boards : Boarded [g] p.boards)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) :
    ∃ t', g'.kind = .Tcp t' ∧ ((timer = none ∧ t'.active_timer = t.active_timer) ∨
      ∃ e, timer = some e ∧ t.active_timer = none ∧ t'.active_timer = some e ∧ now.val < e.deadline_ns.val) := by
  have rto := ((TcpCounts.counted_tcp kind).mp counted).1.rto
  cases B.plans with
  | plain _ _ _ _ prepares _ armed => subst armed; exact TcpCounts.timed kind rto prepares
  | @paced n step _ _ steps _ armed _ _ =>
    subst armed
    obtain ⟨a, b, _, rfl, rfl, rfl, _, W, kept⟩ := first_went kind own counted boards steps
    refine ⟨b.tcp, W.kind, ?_⟩
    rcases W.left.timer with ⟨same', none', _⟩ | ⟨same', _⟩
    · exact .inl ⟨none', same'⟩
    · cases is : step.plan.timer with
      | some e => exact .inr ⟨e, rfl, W.fresh kept is, same'.symm.trans is, W.due rto is⟩
      | none =>
        rcases W.left.timer with ⟨same', _⟩ | ⟨_, sup⟩
        · exact .inl ⟨rfl, same'⟩
        · rw [kept] at sup
          exact .inl ⟨rfl, (same'.symm.trans is).trans (Option.map_eq_none_iff.mp sup.symm).symm⟩
  | sack _ _ _ _ steps _ armed =>
    subst armed
    obtain ⟨s, m, s', _, S⟩ := first_begun counted steps
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (S.kind.symm.trans kind)
    refine ⟨s', S.kind', ?_⟩
    rcases S.arms with ⟨eq, none'⟩ | ⟨_, _, e, _, some', _, _, eq⟩
    · have timer : m.active_timer = s.active_timer := by rw [S.fills.kept]
      exact .inl ⟨none', by rw [eq]; exact timer⟩
    · obtain ⟨off, due⟩ := S.clock e some'
      exact .inr ⟨e, some', off, by rw [eq], by have : e.deadline_ns.val = now.val + s.rto_ns.val := due; omega⟩

/-- **The host issued the attempts of the sender.** The timer of a sender that had nothing in flight carries the id of a new segment. -/
theorem Bursts.names {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready tick) (own : g.flow = flow) (counted : Counted sel g)
    (boards : Boarded [g] p.boards) (low : node.val < count) {t : image.TcpGenerator} (kind : g.kind = .Tcp t) (old : TcpIssued.Drawn count next.val t) :
    ∃ t', g'.kind = .Tcp t' ∧ TcpIssued.Drawn count next'.val t' ∧
      (t.bytes_in_flight.val = 0 → ∀ e, timer = some e → ∃ q ∈ ps, q.id = e.attempt) := by
  cases B.plans with
  | plain _ _ _ many prepares made armed => subst many made armed; exact TcpIssued.prepared low kind old prepares
  | sack _ _ _ many steps made armed =>
    subst many made armed
    obtain ⟨s, _, s', _, S⟩ := first_begun counted steps
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (S.kind.symm.trans kind)
    exact ⟨s', S.kind', S.drawn low ((TcpCounts.counted_tcp kind).mp counted).1.flight old⟩
  | paced _ many steps made armed =>
    subst many made armed
    obtain ⟨a, b, _, rfl, rfl, rfl, _, W, _⟩ := first_went kind own counted boards steps
    have flight := ((TcpCounts.counted_tcp kind).mp counted).1.flight
    exact ⟨b.tcp, W.kind, W.drawn low (by omega) old⟩

/-- **The next departure** is for the packet of the row of the flow. -/
theorem Bursts.ticks {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready tick) (own : g.flow = flow) (counted : Counted sel g) (boards : Boarded [g] p.boards)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) : ∀ k ∈ tick, (flow, k.1) ∈ tickersOf p.boards := by
  intro k is
  cases B.plans with
  | plain _ _ none' => rw [none'] at is; cases is
  | sack _ _ none' => rw [none'] at is; cases is
  | paced _ _ steps _ _ departs =>
    obtain ⟨a, b, _, rfl, rfl, rfl, _, W, _⟩ := first_went kind own counted boards steps
    obtain rfl : tick = some k := is
    obtain ⟨eq, mem⟩ := W.departs departs
    have : k.1 = a.row.token := congrArg scalar.ChildEmission.payload eq
    rw [this]; simpa [TcpTimeout.lone] using mem

/-- The senders with BBR stay. -/
theorem Bursts.tickers {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready tick) (own : g.flow = flow) (counted : Counted sel g) (boards : Boarded [g] p.boards)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) : tickersOf p'.boards = tickersOf p.boards := by
  cases B.plans with
  | plain _ _ _ _ _ _ _ _ keeps => rw [keeps]
  | sack _ _ _ _ steps =>
    obtain ⟨_, _, _, _, S⟩ := first_begun counted steps
    obtain ⟨table, senders, _, _, _, mode, _, frame⟩ := S.frame
    have before : scores (TcpTimeout.lone g next p.sourced p.boards).tcp_receivers = some ⟨table.senders, table.bbr⟩ := by rw [mode]; rfl
    have after : scores (TcpTimeout.lone g' next' p'.sourced p'.boards).tcp_receivers = some ⟨senders, table.bbr⟩ := by rw [frame]; rfl
    simp only [TcpTimeout.lone, scores_scored] at before after
    rw [before, after]; rfl
  | paced _ _ steps =>
    obtain ⟨a, b, _, rfl, rfl, rfl, _, W, _⟩ := first_went kind own counted boards steps
    simpa [TcpTimeout.lone] using W.tickers

/-- The new segments join the queue. -/
theorem Bursts.joins (B : Bursts node count flow now g g' next next' p p' ps timer ready tick)
    (even : p.queue.1.length = p.queue.2.length) : p'.queue.1.Perm (p.queue.1 ++ ps.map (·.id.val)) := by
  rw [B.queue]; exact line_perm even

end

/-! ## The segments of a host -/

/-- **What a call at a host with the senders `gs` does to the table of segments**: it keeps the order,
    the bounds of the host's TCP flows, and the entries of all other flows. It adds at most the packets `ps`. -/
structure Notes (gs : List image.FlowGeneratorState) (l l' : TcpLedger.Table) (ps : List image.PacketDescriptor) : Prop where
  order : TcpLedger.Ordered l.entries → TcpLedger.Ordered l'.entries
  within : (∀ g ∈ gs, ∀ t, g.kind = .Tcp t → TcpLedger.Within g.flow t.total_bytes l) →
    ∀ g ∈ gs, ∀ t, g.kind = .Tcp t → TcpLedger.Within g.flow t.total_bytes l'
  aside : ∀ keep : event.FlowId → Bool, (∀ g ∈ gs, ∀ t, g.kind = .Tcp t → keep g.flow = false) →
    l'.entries.filter (keep ·.1) = l.entries.filter (keep ·.1)
  adds : TcpLedger.Adds l l' ps

theorem Notes.refl (gs : List image.FlowGeneratorState) (l : TcpLedger.Table) (ps : List image.PacketDescriptor) : Notes gs l l ps :=
  ⟨id, id, fun _ _ => rfl, .refl _ _⟩

/-- `Notes` reads only the flow and the size of each sender. -/
theorem Notes.fixed {gs gs' : List image.FlowGeneratorState} {l l' : TcpLedger.Table} {ps : List image.PacketDescriptor}
    (fixed : gs'.map fixedOf = gs.map fixedOf) (N : Notes gs' l l' ps) : Notes gs l l' ps := by
  have there : ∀ {old new : List image.FlowGeneratorState}, new.map fixedOf = old.map fixedOf → ∀ g ∈ old, ∀ t, g.kind = .Tcp t →
      ∃ g' ∈ new, ∃ t', g'.kind = .Tcp t' ∧ g'.flow = g.flow ∧ t'.total_bytes = t.total_bytes := by
    intro old new eq g mem t kind
    obtain ⟨g', mem', eq'⟩ := List.mem_map.mp (eq ▸ List.mem_map_of_mem mem)
    obtain ⟨t', kind', total⟩ := TcpCounts.same_total eq' kind
    exact ⟨g', mem', t', kind', congrArg Prod.fst eq', total⟩
  refine ⟨N.order, fun old g mem t kind => ?_, fun keep off => N.aside keep fun g mem t kind => ?_, N.adds⟩
  · obtain ⟨g', mem', t', kind', flow, total⟩ := there fixed g mem t kind
    rw [← flow, ← total]
    refine N.within (fun g mem t kind => ?_) g' mem' t' kind'
    obtain ⟨g', mem', t', kind', flow, total⟩ := there fixed.symm g mem t kind
    rw [← flow, ← total]
    exact old g' mem' t' kind'
  · obtain ⟨g', mem', t', kind', flow, _⟩ := there fixed.symm g mem t kind
    rw [← flow]; exact off g' mem' t' kind'

theorem Notes.trans {gs : List image.FlowGeneratorState} {l m n : TcpLedger.Table} {ps qs : List image.PacketDescriptor} (one : Notes gs l m ps)
    (two : Notes gs m n qs) : Notes gs l n (ps ++ qs) :=
  ⟨two.order ∘ one.order, two.within ∘ one.within, fun keep off => (two.aside keep off).trans (one.aside keep off), one.adds.trans two.adds⟩

/-- **The first window is recorded within its flow.** -/
theorem _root_.DispatchProof.HostArm.Attempted.notes {SPRAY : Bool} {sel} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {h h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize}
    {g g' : image.FlowGeneratorState} {choice : Option (U64 × U64)} {nodes cursor sourced : U64}
    {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {blank out : Children}
    (A : Attempted SPRAY x y node a flow scalar.tcp.Request.START h h' i position g g' choice nodes cursor sourced plan sent ready
      blank out) (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries) (own : g.flow = flow) (counted : Counted sel g)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t)
    (sole : ∀ g1 ∈ h.generators.val, ∀ t1, g1.kind = .Tcp t1 → g1.flow = flow → t1.total_bytes = t.total_bytes) :
    Notes h.generators.val x.tcp_sent_segments y.tcp_sent_segments plan.packets.val := by
  obtain rfl : choice = none := by
    have := A.chooses
    simp only [scalar.tcp.Request.START, scalar.tcp.select] at this
    simpa using this.symm
  have flows : ∀ p ∈ plan.packets.deref.val, p.flow = flow := fun p mem => by
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem (show p ∈ plan.packets.val by simpa [alloc.vec.Vec.deref] using mem)
    exact ((TcpMade.prepared A.prepares).1.each i _ (List.getElem?_eq_getElem inside)).2.1
  obtain ⟨aside, order⟩ := TcpLedger.recorded_attempts sorted flows A.records
  have inside := TcpCounts.planned kind ((TcpCounts.counted_tcp kind).mp counted).1.within (fun _ _ is => by cases is) A.prepares
  rw [A.segments]
  refine ⟨fun _ => order, fun old g1 mem t1 kind1 => ?_, fun keep off => aside keep ?_, by simpa [alloc.vec.Vec.deref] using TcpLedger.recorded_adds A.records⟩
  · by_cases same' : g1.flow = flow
    · have total := sole g1 mem t1 kind1 same'
      refine TcpLedger.recorded_within (old g1 mem t1 kind1) (fun p is => ?_) A.records
      rw [total]
      exact inside p (by simpa [alloc.vec.Vec.deref] using is)
    · intro e mem' eq s is
      have was : e ∈ x.tcp_sent_segments.entries.filter fun e => decide (e.1 ≠ flow) := by
        rw [← aside (fun f => decide (f ≠ flow)) (by simp)]
        exact List.mem_filter.mpr ⟨mem', by simpa [eq] using same'⟩
      exact old g1 mem t1 kind1 e (List.mem_filter.mp was).1 eq s is
  · rw [← own]; exact off g (List.mem_of_getElem? A.generator) t kind

/-- **The table stays within the flows of the run.** -/
theorem Notes.segments {net : image.SimulationImage} {x : Completion.Rust} {l' : TcpLedger.Table} {ps : List image.PacketDescriptor} (still : Still net x)
    (single : Edges.Single net) {slot : Nat} {h : image.HostState} (host : (states x.hosts)[slot]? = some h)
    (N : Notes h.generators.val x.tcp_sent_segments l' ps) : Segments net l' := by
  have row : (senders x)[slot]? = some h.generators.val := by unfold senders; rw [List.getElem?_map, host]; rfl
  have within := N.within fun g mem t kind => by
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
    exact still.sent.mine still row here kind
  have old : ∀ e ∈ l'.entries, (¬∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow) → e ∈ x.tcp_sent_segments.entries := by
    classical
    intro e mem own
    have was : e ∈ x.tcp_sent_segments.entries.filter
        fun e => decide (¬∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow) := by
      rw [← N.aside (fun f => decide (¬∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ f = g.flow)) fun g is t kind => by
        simp only [decide_eq_false_iff_not, not_not]; exact ⟨g, is, ⟨t, kind⟩, rfl⟩]
      exact List.mem_filter.mpr ⟨mem, by simpa using own⟩
    exact (List.mem_filter.mp was).1
  refine ⟨N.order still.sent.order, fun e mem s inside => ?_, fun e mem some' => ?_⟩
  swap
  · by_cases own : ∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow
    · obtain ⟨g, is, _, eq⟩ := own
      obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp is
      obtain ⟨s, inS, g₀, inG, same, _⟩ := Edges.source still row here
      exact ⟨s, inS, g₀, inG, (congrArg Prod.fst same).trans eq.symm⟩
    · exact still.sent.sender e (old e mem own) some'
  by_cases own : ∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow
  · obtain ⟨g, is, ⟨t, kind⟩, eq⟩ := own
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp is
    obtain ⟨full, ends⟩ := within g is t kind e mem eq s inside
    exact ⟨full, eq ▸ Edges.reaches still single row here kind ends⟩
  · exact still.sent.within e (old e mem own) s inside

end DispatchProof.TcpBurst
