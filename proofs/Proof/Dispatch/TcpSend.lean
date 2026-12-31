import Proof.Dispatch.Arrival
import Proof.Dispatch.Injection
import Proof.Dispatch.SackEndpoint
import Proof.PacketStore.Sequence

/-! # A TCP sender's segments leave, on the shipped code

`prepare_tcp_attempts` and `install_tcp_attempts` (`executor/src/scalar/host.rs`)
are the sending half of every TCP arm: a sender's first segment, an arriving
acknowledgment, and a retransmission timeout. Each theorem here takes one
successful call apart into the protocol functions that `Proof/Tcp` proves and
the state that the call changes. In a run with spraying each segment gets its path when it
leaves (`DrawsAll`). -/

namespace DispatchProof.TcpSend

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival

/-- The shipped ledger of sent segments. -/
abbrev ledger := alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal
/-- The shipped transmit queue. -/
abbrev fifo := alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue
/-- The head of the queue. -/
theorem head_read (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) :
    fifo.head q = ok q.contents.head? := by
  change (do let o ← alloc.collections.vec_deque.VecDeque.front q; _) = _
  cases h : q.contents.head? <;>
    simp [alloc.collections.vec_deque.VecDeque.front, h, core.option.OptionShared0T.copied]

/-- The Scalar state as the place where `tcp::publish` sends. -/
abbrev segments := scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink

/-- A sourced packet waits in its host's queue at its place in the source order. -/
theorem enqueued {x y : Rust} {node : image.NodeDescriptor} {packet : image.PacketDescriptor}
    {time : U64} {t : scalar.HostTables} {look : Look} (whole : x.local_node = none)
    (table : tableOf x.hosts = some t) (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.enqueue_source_packet x node packet time = ok (.Ok (), y)) :
    ∃ h q, t.states.val[node.state_slot.val]? = some h ∧
      q.contents = placed look packet time h.queue.contents ∧
      Rehosted x y t node.state_slot.val { h with queue := q } := by
  unfold scalar.host.TransitionState.enqueue_source_packet at run
  obtain ⟨⟨r, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨h, hostAt, rfl, put⟩ := port_viewed whole table source
  obtain ⟨q, wait, run⟩ := bound run
  cases same run
  exact ⟨h, q, hostAt, SourceTick.enqueued reads wait, put _ _⟩

/-- **The timer and the wake after a batch of segments.** `tcp::wake` claims an
    idle transmitter, and `tcp::issue` sends the timer before the `TxReady`. -/
theorem issued {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {timer : Option image.TcpTimerState} {before out : Children} {t : scalar.HostTables}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.host.TransitionState.issue_tcp x node parent timer before =
      ok (.Ok (), y, out)) :
    ∃ h ready pending seq, t.states.val[node.state_slot.val]? = some h ∧
      scalar.tcp.wake fifo h.queue h.in_service h.tx_ready_pending = ok (ready, pending) ∧
      scalar.tcp.issue node.id parent timer ready h.next_origin_seq before =
        ok (.Ok (), seq, out) ∧
      Rehosted x y t node.state_slot.val
        { h with tx_ready_pending := pending, next_origin_seq := seq } := by
  unfold scalar.host.TransitionState.issue_tcp at run
  obtain ⟨⟨r, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨h, hostAt, rfl, put⟩ := port_viewed whole table source
  obtain ⟨⟨ready, pending⟩, wake, run⟩ := bound run
  obtain ⟨⟨r1, seq, all⟩, send, run⟩ := bound run
  cases same run
  exact ⟨h, ready, pending, seq, hostAt, wake, send, put _ _⟩

/-- **The sender's part of a plan.** `tcp::prepare` works on the flow's first
    generator, the host's identity cursor and its count of sourced packets.
    Nothing else changes. -/
theorem planned {x y : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64}
    {request : scalar.tcp.Request} {retry : Option (U64 × U64)} {plan : scalar.TcpSendPlan}
    {t : scalar.HostTables} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.host.TransitionState.plan_tcp_attempts x node flow now request retry =
      ok (.Ok plan, y)) :
    ∃ h h' g g' position nodes cursor sourced,
      t.states.val[node.state_slot.val]? = some h ∧
      Finds t node.state_slot.val flow position ∧ h.generators.val[position.val]? = some g ∧
      scalar.tcp.prepare { node := node.id, nodes := nodes, flow := flow, now := now } g
        h.next_payload_seq h.sourced_packets retry request.fill request.reserved =
          ok (.Ok plan, g', cursor, sourced) ∧
      Stored h h' position { view h g x.packets with
        generator := g', next_payload_seq := cursor, sourced_packets := sourced } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.plan_tcp_attempts at run
  obtain ⟨r0, _, run⟩ := bound run
  obtain ⟨nodes, _, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨h, g, hostAt, finds, generatorAt, rfl, put⟩ := flow_viewed whole table source
  obtain ⟨⟨r2, g', cursor, sourced⟩, step, run⟩ := bound run
  cases same run
  obtain ⟨h', stored, moved⟩ := put { view h g x.packets with
    generator := g', next_payload_seq := cursor, sourced_packets := sourced }
  exact ⟨h, h', g, g', position, nodes, cursor, sourced, hostAt, finds, generatorAt, step, stored,
    moved⟩

/-- **`prepare_tcp_attempts` on the shipped code.** The ledger chooses the segment
    to repeat, the sender plans, and the ledger records the plan's packets. -/
theorem prepared {x y : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64}
    {request : scalar.tcp.Request} {plan : scalar.TcpSendPlan}
    (run : scalar.host.TransitionState.prepare_tcp_attempts x node flow now request =
      ok (.Ok plan, y)) :
    ∃ choice w sent,
      scalar.tcp.select ledger x.tcp_sent_segments flow request.retry = ok (.Ok choice) ∧
      scalar.host.TransitionState.plan_tcp_attempts x node flow now request choice =
        ok (.Ok plan, w) ∧
      scalar.tcp.record_attempts ledger w.tcp_sent_segments plan.packets.deref =
        ok (.Ok (), sent) ∧
      y = { w with tcp_sent_segments := sent } := by
  unfold scalar.host.TransitionState.prepare_tcp_attempts at run
  obtain ⟨r, choose, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok choice =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r1, w⟩, step, run⟩ := bound run
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok plan' =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨r2, sent⟩, note, run⟩ := bound run
  cases r2 with
  | Err e =>
    obtain ⟨_, _, run⟩ := bound run
    cases same run
  | Ok u =>
    cases same run
    exact ⟨choice, w, sent, choose, step, note, rfl⟩

/-- **The injection in the middle of a call.** `go` is the rest of the call. With spraying the packet gets
    its path first, and without it `go` runs at once. -/
theorem injecting {SPRAY : Bool} {α : Type} {v : Rust} {packet : image.PacketDescriptor} {now : U64}
    {go : Rust → Result α} {bad : core.result.Result Never scalar.ExecutionError → Rust → Result α} {b : α}
    (run : (if SPRAY then do
        let (r, w) ← scalar.TransitionState.spray_commit_injection v packet.flow packet.id now
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => go w
        | .Break residual => bad residual w
      else go v) = ok b) (never : ∀ e w, bad (.Err e) w ≠ ok b) :
    ∃ sprayer, DrawsAll v { v with spray := sprayer } (drawing SPRAY [packet]) ∧ go { v with spray := sprayer } = ok b := by
  cases SPRAY with
  | false => exact ⟨v.spray, ⟨rfl, rfl⟩, run⟩
  | true =>
  simp only [ite_true] at run
  obtain ⟨⟨r, w⟩, inject, run⟩ := bound run
  cases r with
  | Err e =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact absurd run (never e w)
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨sprayer, rfl⟩ := injection_rest inject
  exact ⟨sprayer, Draws.injects (SPRAY := true) ⟨rfl, v, _, now, rfl, rfl, inject, rfl⟩, run⟩

/-- **One planned segment leaves.** It enters the packet store with this instant
    as its source time, gets its path in a run with spraying, waits in the host's queue, and
    is recorded. -/
theorem segment {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {now : U64}
    {packet : image.PacketDescriptor}
    (run : segments.send SPRAY x node now packet = ok (.Ok (), y)) :
    ∃ v sprayer w, scalar.TransitionState.insert_packet x packet (some now) = ok (.Ok (), v) ∧
      DrawsAll v { v with spray := sprayer } (drawing SPRAY [packet]) ∧
      scalar.host.TransitionState.enqueue_source_packet { v with spray := sprayer } node packet now = ok (.Ok (), w) ∧
      Recorded w y ∧ Completion.Wrote [.sourced packet] w y := by
  change scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send SPRAY x node now packet =
    _ at run
  unfold scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send at run
  obtain ⟨⟨r, v⟩, enter, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨sprayer, injects, run⟩ := injecting run fun _ _ => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨⟨r1, w⟩, wait, run⟩ := bound run
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  exact ⟨v, sprayer, w, enter, injects, wait, recorded run, sourced_wrote run⟩

/-- The planned segments leave one after the other. -/
def Leave (SPRAY : Bool) (node : image.NodeDescriptor) (now : U64) : Rust → List image.PacketDescriptor → Rust → Prop
  | x, [], y => y = x
  | x, p :: ps, y => ∃ z, segments.send SPRAY x node now p = ok (.Ok (), z) ∧ Leave SPRAY node now z ps y

private theorem leaving {SPRAY : Bool} {node : image.NodeDescriptor} {now : U64}
    (ps : Slice image.PacketDescriptor) (y : Rust) :
    ∀ (n : Nat) (x : Rust) (i : Usize), ps.val.length - i.val = n → i.val ≤ ps.val.length →
      scalar.tcp.publish_loop SPRAY segments x node now ps i = ok (.Ok (), y) →
      Leave SPRAY node now x (ps.val.drop i.val) y := by
  intro n
  induction n with
  | zero =>
    intro x i size le run
    rw [scalar.tcp.publish_loop] at run
    rw [ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    rw [List.drop_eq_nil_of_le (by omega)]
    cases same run; rfl
  | succ n more =>
    intro x i size le run
    have lt : i.val < ps.val.length := by omega
    rw [scalar.tcp.publish_loop] at run
    rw [ite_eq_left (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt,
      bind_ok] at run
    obtain ⟨⟨r, z⟩, send, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨j, add, run⟩ := bound run
    obtain ⟨j', add', step⟩ := Protocols.success
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain rfl := same (add.symm.trans add')
    change j.val = i.val + 1 at step
    rw [List.drop_eq_getElem_cons lt, ← step]
    exact ⟨z, send, more z j (by omega) (by omega) run⟩

/-- **`install_tcp_attempts` on the shipped code.** The planned segments leave in
    their order, then the timer and the wake are issued. -/
theorem installed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {plan : scalar.TcpSendPlan} {before out : Children}
    (run : scalar.host.TransitionState.install_tcp_attempts SPRAY x node parent plan before =
      ok (.Ok (), y, out)) :
    ∃ w, Leave SPRAY node parent.key.time_ns x plan.packets.val w ∧
      scalar.host.TransitionState.issue_tcp w node parent plan.timer before = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.install_tcp_attempts at run
  obtain ⟨⟨r, w⟩, all, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  exact ⟨w, by simpa [alloc.vec.Vec.deref] using leaving _ w _ x 0#usize rfl (by simp) all, run⟩

/-- **Which rule fills the window.** `start_tcp` asks the side tables of the host once more. A flow with a
    SACK row there takes the SACK step, and every other flow is planned as before. -/
theorem begun {x y : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64} {plan : scalar.TcpSendPlan}
    (run : scalar.host.TransitionState.start_tcp x node flow now = ok (.Ok plan, y)) :
    (scalar.sack.TransitionState.sack_endpoint x node flow true = ok (.Ok false) ∧
      scalar.host.TransitionState.prepare_tcp_attempts x node flow now scalar.tcp.Request.START = ok (.Ok plan, y)) ∨
    (scalar.sack.TransitionState.sack_endpoint x node flow true = ok (.Ok true) ∧
      ∃ step, scalar.sack.TransitionState.sack_step x node flow now .Start = ok (.Ok step, y) ∧ step.plan = plan) := by
  unfold scalar.host.TransitionState.start_tcp at run
  obtain ⟨r, probe, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok hit =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases hit with
  | false => exact .inl ⟨probe, run⟩
  | true =>
  simp only [ite_true] at run
  obtain ⟨⟨r1, z⟩, took, run⟩ := bound run
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok step =>
  simp only [uncurry, bind_ok] at run
  cases same run
  exact .inr ⟨probe, step, took, rfl⟩

/-- **The first window of a TCP sender** after its first segment: BBR takes a step of its own, and every other rule makes a plan that is then
    installed. -/
def Launched (SPRAY : Bool) (c : Rust) (node : image.NodeDescriptor) (parent : event.Event) (flow : event.FlowId) (before : Children) (y : Rust)
    (out : Children) : Prop :=
  (scalar.host.bbr.TransitionState.bbr_endpoint c node flow = ok (.Ok false) ∧ ∃ d plan,
    scalar.host.TransitionState.start_tcp c node flow parent.key.time_ns = ok (.Ok plan, d) ∧
    scalar.host.TransitionState.install_tcp_attempts SPRAY d node parent plan before = ok (.Ok (), y, out)) ∨
  (scalar.host.bbr.TransitionState.bbr_endpoint c node flow = ok (.Ok true) ∧
    scalar.host.bbr.TransitionState.host_bbr SPRAY c node parent flow .Start before = ok (.Ok (), y, out))

/-- **A TCP sender's first segment, in the order of the shipped code.** The host
    charges the segment, it waits in the queue and is recorded, and the sender fills its window.
    An ordinary sender's ledger records the segment. A SACK sender keeps its own record of what it
    sent, so the ledger stays as it is and the SACK step chooses the window. A sender with BBR takes its own step, which
    also gives the event of its next departure. -/
theorem started {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {position : Usize}
    {before out : Children}
    (run : scalar.host.TransitionState.host_tcp_initial_send SPRAY x node parent packet header
      position before = ok (.Ok (), y, out)) :
    ∃ a sent sprayer b c,
      scalar.host.TransitionState.tcp_initial x node parent.key.time_ns packet header position =
        ok (.Ok (), a) ∧
      DrawsAll a { a with spray := sprayer } (drawing SPRAY [packet]) ∧
      scalar.host.TransitionState.enqueue_source_packet { a with tcp_sent_segments := sent, spray := sprayer } node
        packet parent.key.time_ns = ok (.Ok (), b) ∧
      Recorded b c ∧ Completion.Wrote [.sourced packet] b c ∧
      ((scalar.host.bbr.TransitionState.bbr_endpoint c node packet.flow = ok (.Ok false) ∧ ∃ d plan,
       ((scalar.sack.TransitionState.sack_endpoint a node packet.flow true = ok (.Ok false) ∧
        tcp_ledger.seed_segment ledger a.tcp_sent_segments packet = ok (.Ok (), sent) ∧
        scalar.host.TransitionState.prepare_tcp_attempts c node packet.flow parent.key.time_ns
          scalar.tcp.Request.START = ok (.Ok plan, d)) ∨
       (scalar.sack.TransitionState.sack_endpoint a node packet.flow true = ok (.Ok true) ∧
        sent = a.tcp_sent_segments ∧
        ∃ step, scalar.sack.TransitionState.sack_step c node packet.flow parent.key.time_ns .Start =
          ok (.Ok step, d) ∧ step.plan = plan)) ∧
      scalar.host.TransitionState.install_tcp_attempts SPRAY d node parent plan before =
        ok (.Ok (), y, out)) ∨
       (scalar.host.bbr.TransitionState.bbr_endpoint c node packet.flow = ok (.Ok true) ∧
        (scalar.sack.TransitionState.sack_endpoint a node packet.flow true = ok (.Ok true) → sent = a.tcp_sent_segments) ∧
        (scalar.sack.TransitionState.sack_endpoint a node packet.flow true = ok (.Ok true) ∨
          scalar.sack.TransitionState.sack_endpoint a node packet.flow true = ok (.Ok false)) ∧
        scalar.host.bbr.TransitionState.host_bbr SPRAY c node parent packet.flow .Start before = ok (.Ok (), y, out))) := by
  unfold scalar.host.TransitionState.host_tcp_initial_send at run
  obtain ⟨⟨r, a⟩, first, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨p, probe, run⟩ := bound run
  -- Both ways queue, record and start alike.
  have tail : ∀ {sent : _}, (∃ sprayer b c,
      DrawsAll { a with tcp_sent_segments := sent } { a with tcp_sent_segments := sent, spray := sprayer }
        (drawing SPRAY [packet]) ∧
      scalar.host.TransitionState.enqueue_source_packet { a with tcp_sent_segments := sent, spray := sprayer } node
        packet parent.key.time_ns = ok (.Ok (), b) ∧
      scalar.record.sourced scalar.TransitionState.Insts.Days_executorScalarRecordSink b node.id packet =
        ok (.Ok (), c) ∧
      Launched SPRAY c node parent packet.flow before y out) →
      ∃ sprayer b c,
        DrawsAll a { a with spray := sprayer } (drawing SPRAY [packet]) ∧
        scalar.host.TransitionState.enqueue_source_packet { a with tcp_sent_segments := sent, spray := sprayer } node
          packet parent.key.time_ns = ok (.Ok (), b) ∧
        Recorded b c ∧ Completion.Wrote [.sourced packet] b c ∧
        scalar.sack.TransitionState.sack_endpoint c node packet.flow true = ok p ∧
        Launched SPRAY c node parent packet.flow before y out := by
    rintro sent ⟨sprayer, b, c, injects, wait, log, launch⟩
    obtain ⟨_, _, _, _, rfl⟩ := recorded log
    exact ⟨sprayer, b, _,
      (injects.before (x := a) rfl rfl).after (y := { a with spray := sprayer }) rfl rfl, wait, recorded log,
      sourced_wrote log, ((endpoint_queued wait packet.flow true).trans probe : _), launch⟩
  cases p with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok hit =>
  simp only [bind_ok] at run
  have rest : ∃ sent, (hit = false ∧ tcp_ledger.seed_segment ledger a.tcp_sent_segments packet = ok (.Ok (), sent) ∨
      hit = true ∧ sent = a.tcp_sent_segments) ∧ ∃ sprayer b c,
        DrawsAll { a with tcp_sent_segments := sent } { a with tcp_sent_segments := sent, spray := sprayer }
          (drawing SPRAY [packet]) ∧
        scalar.host.TransitionState.enqueue_source_packet { a with tcp_sent_segments := sent, spray := sprayer } node
          packet parent.key.time_ns = ok (.Ok (), b) ∧
        scalar.record.sourced scalar.TransitionState.Insts.Days_executorScalarRecordSink b node.id packet =
          ok (.Ok (), c) ∧
        Launched SPRAY c node parent packet.flow before y out := by
    cases hit
    case' false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨r1, sent⟩, seed, run⟩ := bound run
      cases r1
      case Err =>
        obtain ⟨_, _, run⟩ := bound run
        cases same run
      refine ⟨sent, .inl ⟨rfl, seed⟩, ?_⟩
    case' true =>
      simp only [ite_true] at run
      refine ⟨a.tcp_sent_segments, .inr ⟨rfl, rfl⟩, ?_⟩
    all_goals
      obtain ⟨sprayer, injects, run⟩ := injecting run fun _ _ => by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      obtain ⟨⟨r2, b⟩, wait, run⟩ := bound run
      cases r2
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp only [uncurry, bind_ok] at run
      obtain ⟨⟨r3, c⟩, log, run⟩ := bound run
      cases r3
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp only [uncurry, bind_ok] at run
      refine ⟨sprayer, b, c, injects, wait, log, ?_⟩
      obtain ⟨r4, asked, run⟩ := bound run
      cases r4
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      rename_i on
      simp only [bind_ok] at run
      cases on
      case true => exact .inr ⟨asked, by simpa using run⟩
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨r5, d⟩, start, run⟩ := bound run
      cases r5
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp only [uncurry, bind_ok] at run
      exact .inl ⟨asked, d, _, start, run⟩
  obtain ⟨sent, way, more⟩ := rest
  obtain ⟨sprayer, b, c, injects, wait, kept, wrote, again, launch⟩ := tail more
  refine ⟨a, sent, sprayer, b, c, first, injects, wait, kept, wrote, ?_⟩
  rcases launch with ⟨free, d, plan, start, install⟩ | ⟨on, ran⟩
  swap
  · refine .inr ⟨on, fun hit => ?_, ?_, ran⟩ <;> rcases way with ⟨rfl, seed⟩ | ⟨rfl, still⟩
    · cases same (probe.symm.trans hit)
    · exact still
    · exact .inr probe
    · exact .inl probe
  refine .inl ⟨free, d, plan, ?_, install⟩
  rcases begun start with ⟨miss, prepare⟩ | ⟨found, step⟩ <;> rcases way with ⟨rfl, seed⟩ | ⟨rfl, still⟩
  · exact .inl ⟨probe, seed, prepare⟩
  · cases same (again.symm.trans miss)
  · cases same (again.symm.trans found)
  · exact .inr ⟨probe, still, step⟩

/-! ## All segments of a plan -/

/-- `y` is `x` after host `slot` got the state `h`: only the packet store, that
    host, the sprayer and the observation fields differ. -/
def Sent (x y : Rust) (t : scalar.HostTables) (slot : Nat) (h : image.HostState) : Prop :=
  ∃ packets states sprayer, Recorded { x with packets := packets, hosts := retable x.hosts { t with states := states }, spray := sprayer } y ∧
    states.val = t.states.val.set slot h

theorem Sent.whole {x y : Rust} {t : scalar.HostTables} {slot : Nat} {h : image.HostState}
    (sent : Sent x y t slot h) : y.local_node = x.local_node ∧ ∃ states,
      y.hosts = retable x.hosts { t with states := states } ∧ states.val = t.states.val.set slot h := by
  obtain ⟨_, states, _, ⟨_, _, _, _, rfl⟩, eq⟩ := sent
  exact ⟨rfl, states, rfl, eq⟩

/-- The packet table after the packets `ps` enter at `now`, one after the other. -/
def Enter (now : U64) : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor) →
    List image.PacketDescriptor → StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)
  | m, [] => m
  | m, p :: ps => Enter now (m.put p.id.val ⟨p, some now.val, ⟨0, false⟩⟩) ps

/-- The packets that enter are resident afterwards, and nothing else changes. -/
theorem Enter.other {now : U64} {k : Nat} : ∀ {ps : List image.PacketDescriptor}
    {m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)},
    k ∉ ps.map (·.id.val) → Enter now m ps k = m k
  | [], _, _ => rfl
  | p :: ps, m, out => by
    simp only [List.map_cons, List.mem_cons, not_or] at out
    rw [Enter, Enter.other out.2, StoreSpec.Map.put, if_neg out.1]

theorem Enter.here {now : U64} {p : image.PacketDescriptor} : ∀ {ps : List image.PacketDescriptor}
    {m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)},
    p ∈ ps → (ps.map (·.id.val)).Nodup → Enter now m ps p.id.val = some ⟨p, some now.val, ⟨0, false⟩⟩
  | q :: ps, m, mem, distinct => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    replace mem := List.mem_cons.mp mem
    rcases mem with rfl | mem
    · rw [Enter, Enter.other distinct.1, StoreSpec.Map.put, if_pos rfl]
    · rw [Enter]; exact Enter.here mem distinct.2

theorem placed_perm (look : Look) (packet : image.PacketDescriptor) (time : U64)
    (q : List event.PayloadId) : (placed look packet time q).Perm (packet.id :: q) :=
  List.perm_insertIdx _ _ (place_le look packet time q)

/-- The source order reads the packets that the store holds. -/
theorem reads_of {packets : packet_store.PacketStore scalar.ResidentPacket} (inv : Inv packets) :
    SourceProof.Reads packets fun p => StoreProof.storeView packets p.val :=
  fun p => by
    rw [StoreProof.storeView_eq]
    exact StoreProof.store_get _ _ _ StoreProof.reads _ inv p

/-- **The segments of a plan leave.** They were not resident and have distinct
    ids. They wait in the host's queue, and the other packets keep their order
    of residence. Nothing else of the host changes. -/
theorem left {SPRAY : Bool} {node : image.NodeDescriptor} {now : U64} :
    ∀ (ps : List image.PacketDescriptor) {x y : Rust} {t : scalar.HostTables} {h : image.HostState},
      x.local_node = none → tableOf x.hosts = some t → t.states.val[node.state_slot.val]? = some h →
      Inv x.packets → Leave SPRAY node now x ps y →
      ∃ q, Sent x y t node.state_slot.val { h with queue := q } ∧ Inv y.packets ∧ SwitchArm.saved y.packets = SwitchArm.saved x.packets ∧
        q.contents.Perm (h.queue.contents ++ ps.map (·.id)) ∧
        (ps.map (·.id.val)).Nodup ∧ (∀ p ∈ ps, entries x p.id.val = none) ∧
        entries y = Enter now (entries x) ps ∧ DrawsAll x y (drawing SPRAY ps) ∧ Completion.Wrote (ps.map .sourced) x y := by
  intro ps
  induction ps with
  | nil =>
    intro x y t h whole table hostAt inv run
    subst run
    refine ⟨h.queue, ⟨y.packets, t.states, y.spray, ?_, ?_⟩, inv, rfl, by simp, by simp, by simp, rfl, by rw [drawing_nil]; exact ⟨rfl, rfl⟩, .refl y⟩
    · refine ⟨y.summary, y.observed_packets, y.departures, y.mechanism_transitions, ?_⟩
      rw [show retable y.hosts { t with states := t.states } = y.hosts from retable_self table]
    · obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hostAt
      rw [← eq, List.set_getElem_self]
  | cons p ps more =>
    intro x y t h whole table hostAt inv run
    obtain ⟨z, send, rest⟩ := run
    obtain ⟨v, sprayer, w, enter, injects, wait, kept, books⟩ := segment send
    have lengths := entered_saved inv enter
    obtain ⟨absent, ⟨packets, rfl⟩, inv', after⟩ := entered inv enter
    obtain ⟨h0, q, at0, order, states, moved, set⟩ :=
      enqueued (x := { x with packets := packets, spray := sprayer }) whole table (reads_of inv') wait
    subst moved
    obtain rfl := Option.some.inj (at0.symm.trans hostAt)
    obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
    have hostAt' : states.val[node.state_slot.val]? = some { h0 with queue := q } := by
      rw [set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at0).1]
    obtain ⟨q', ⟨packets', states', _, ⟨_, _, _, _, rfl⟩, set'⟩, inv2, lengths', order', distinct, absent', after', injects', books'⟩ :=
      more (x := { x with
          packets := packets, spray := sprayer, hosts := retable x.hosts { t with states := states }, summary := summary
          observed_packets := observed, departures := departures, mechanism_transitions := mechanism })
        whole (tableOf_retable _ _) hostAt' inv' rest
    have mid : ∀ k, StoreSpec.Map.put (entries x) p.id.val ⟨p, some now.val, ⟨0, false⟩⟩ k =
        if k = p.id.val then some ⟨p, some now.val, ⟨0, false⟩⟩ else entries x k := fun _ => rfl
    have view : entries { x with packets := packets } =
        (entries x).put p.id.val ⟨p, some now.val, ⟨0, false⟩⟩ := after
    have new : ∀ r ∈ ps, r.id.val ≠ p.id.val ∧ entries x r.id.val = none := by
      intro r mem
      have gone : entries { x with packets := packets } r.id.val = none := absent' r mem
      rw [view, mid] at gone
      split at gone
      · cases gone
      · rename_i ne; exact ⟨ne, gone⟩
    refine ⟨q', ⟨packets', states', _, ⟨_, _, _, _, by rw [retable_retable]⟩, ?_⟩, inv2, lengths'.trans lengths, ?_, ?_, ?_, ?_, ?_,
      .trans (es := [.sourced p]) (books.frame rfl rfl) books'⟩
    · rw [set', set, List.set_set]
    · refine order'.trans ?_
      rw [order]
      refine ((placed_perm _ _ _ _).append_right _).trans ?_
      rw [List.map_cons, List.cons_append]
      exact List.perm_middle.symm
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, distinct⟩
      obtain ⟨r, inside, eq⟩ := List.mem_map.mp mem
      exact (new r inside).1 eq
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absent
      · exact (new r mem).2
    · rw [after']
      change Enter now (entries { x with packets := packets }) ps = _
      rw [view]; rfl
    · exact injects.join (qs := ps) injects' rfl rfl rfl rfl

end DispatchProof.TcpSend
