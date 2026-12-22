import Proof.Dispatch.Arrival

/-! # A TCP sender's segments leave, on the shipped code

`prepare_tcp_attempts` and `install_tcp_attempts` (`executor/src/scalar/host.rs`)
are the sending half of every TCP arm: a sender's first segment, an arriving
acknowledgment, and a retransmission timeout. Each theorem here takes one
successful call apart into the protocol functions that `Proof/Tcp` proves and
the state that the call changes. Runs without spraying. -/

namespace DispatchProof.TcpSend

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival

/-- The shipped ledger of sent segments. -/
abbrev ledger := alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal
/-- The shipped transmit queue. -/
abbrev fifo := alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue
/-- The Scalar state as the place where `tcp::publish` sends. -/
abbrev segments := scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink

/-- A sourced packet waits in its host's queue at its place in the source order. -/
theorem enqueued {x y : Rust} {node : image.NodeDescriptor} {packet : image.PacketDescriptor}
    {time : U64} {t : scalar.HostTables} {look : Look} (whole : x.local_node = none)
    (table : x.hosts = .Table t) (reads : SourceProof.Reads x.packets look)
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
    (whole : x.local_node = none) (table : x.hosts = .Table t)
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
    {t : scalar.HostTables} (whole : x.local_node = none) (table : x.hosts = .Table t)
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

/-- **One planned segment leaves.** It enters the packet store with this instant
    as its source time, waits in the host's queue, and is recorded. -/
theorem segment {x y : Rust} {node : image.NodeDescriptor} {now : U64}
    {packet : image.PacketDescriptor}
    (run : segments.send false x node now packet = ok (.Ok (), y)) :
    ∃ v w, scalar.TransitionState.insert_packet x packet (some now) = ok (.Ok (), v) ∧
      scalar.host.TransitionState.enqueue_source_packet v node packet now = ok (.Ok (), w) ∧
      Recorded w y := by
  change scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send false x node now packet =
    _ at run
  unfold scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send at run
  obtain ⟨⟨r, v⟩, enter, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
    ite_false] at run
  obtain ⟨⟨r1, w⟩, wait, run⟩ := bound run
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  exact ⟨v, w, enter, wait, recorded run⟩

/-- The planned segments leave one after the other. -/
def Leave (node : image.NodeDescriptor) (now : U64) : Rust → List image.PacketDescriptor → Rust → Prop
  | x, [], y => y = x
  | x, p :: ps, y => ∃ z, segments.send false x node now p = ok (.Ok (), z) ∧ Leave node now z ps y

private theorem leaving {node : image.NodeDescriptor} {now : U64}
    (ps : Slice image.PacketDescriptor) (y : Rust) :
    ∀ (n : Nat) (x : Rust) (i : Usize), ps.val.length - i.val = n → i.val ≤ ps.val.length →
      scalar.tcp.publish_loop false segments x node now ps i = ok (.Ok (), y) →
      Leave node now x (ps.val.drop i.val) y := by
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
theorem installed {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {plan : scalar.TcpSendPlan} {before out : Children}
    (run : scalar.host.TransitionState.install_tcp_attempts false x node parent plan before =
      ok (.Ok (), y, out)) :
    ∃ w, Leave node parent.key.time_ns x plan.packets.val w ∧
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

/-- **A TCP sender's first segment, in the order of the shipped code.** The host
    charges the segment, the ledger records it, it waits in the queue and is
    recorded, and the sender fills its window. -/
theorem started {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {position : Usize}
    {before out : Children}
    (run : scalar.host.TransitionState.host_tcp_initial_send false x node parent packet header
      position before = ok (.Ok (), y, out)) :
    ∃ a sent b c d plan,
      scalar.host.TransitionState.tcp_initial x node parent.key.time_ns packet header position =
        ok (.Ok (), a) ∧
      tcp_ledger.seed_segment ledger a.tcp_sent_segments packet = ok (.Ok (), sent) ∧
      scalar.host.TransitionState.enqueue_source_packet { a with tcp_sent_segments := sent } node
        packet parent.key.time_ns = ok (.Ok (), b) ∧
      Recorded b c ∧
      scalar.host.TransitionState.prepare_tcp_attempts c node packet.flow parent.key.time_ns
        scalar.tcp.Request.START = ok (.Ok plan, d) ∧
      scalar.host.TransitionState.install_tcp_attempts false d node parent plan before =
        ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_tcp_initial_send at run
  obtain ⟨⟨r, a⟩, first, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r1, sent⟩, seed, run⟩ := bound run
  cases r1 with
  | Err e =>
    obtain ⟨_, _, run⟩ := bound run
    cases same run
  | Ok u =>
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨r2, b⟩, wait, run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨r3, c⟩, log, run⟩ := bound run
  have kept := recorded log
  cases r3 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨r4, d⟩, prepare, run⟩ := bound run
  cases r4 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok plan =>
  simp only [uncurry, bind_ok] at run
  exact ⟨a, sent, b, c, d, plan, first, seed, wait, kept, prepare, run⟩

end DispatchProof.TcpSend
