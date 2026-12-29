import Proof.Dispatch.RoceData
import Proof.Dispatch.SwiftFeedback
import Proof.Dispatch.StageReceive
import Proof.Dispatch.AnswerFits
import Proof.Swift.Receiver

/-! # Swift data, as a case of `host_remote_arrival`

The receiver of the flow takes the packet (`swift::on_data`) and the host counts it. The packet
ends. If the receiver answers, the ACK, NACK or resource NACK takes its place in the source
order of the queue and wakes an idle transmitter. If the receive buffer was empty before, the
receiver sets its drain timer. No stage waits for the bytes of a Swift flow.

`received` (StageReceive.lean) has no place for the drain timer. So this file puts the timer
after the answer and calls `receiving` and `answering` itself. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The receiver -/

/-- The row of the trace is all that the observation mode decides. -/
theorem swift_received_plain {node : event.NodeId} {count stop received next sourced received' next' sourced' : U64}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.SwiftDataHeader} {full idle pending wake : Bool}
    {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut}
    (run : scalar.swift.receive_data node count a packet header stop full r received next sourced idle pending =
      ok (.Ok out, r', received', next', sourced', wake)) :
    scalar.swift.receive_data node count a packet header stop false r received next sourced idle pending =
      ok (.Ok { out with record := none }, r', received', next', sourced', wake) := by
  cases full with
  | false =>
    rw [run]
    suffices out.record = none by rw [← this]
    have all : Holds (scalar.swift.receive_data node count a packet header stop false r received next sourced idle pending)
        fun v => ∀ o, v.1 = .Ok o → o.record = none := by
      unfold scalar.swift.receive_data
      unwind
      all_goals intro o eq
      all_goals first | (cases eq; done) | (cases eq; rfl)
    exact all _ run _ rfl
  | true =>
  unfold scalar.swift.receive_data at run ⊢
  obtain ⟨⟨r1, r2⟩, step, run⟩ := bound run
  rw [step, bind_ok]
  simp only [uncurry] at run ⊢
  obtain ⟨r3, eq, run⟩ := bound run
  rw [eq, bind_ok]
  cases r3 with
  | Err e => simp at run
  | Ok took =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run ⊢
  obtain ⟨r4, eq, run⟩ := bound run
  rw [eq, bind_ok]
  cases r4 with
  | Err e => simp at run
  | Ok total =>
  simp only [bind_ok] at run ⊢
  cases word : took.feedback with
  | none =>
    simp only [word, ite_true, Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨level, eq, run⟩ := bound run
    rw [eq, bind_ok]
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    rfl
  | some fb =>
    simp only [word, ite_true, Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨⟨r5, n1, s1⟩, eq, run⟩ := bound run
    rw [eq, bind_ok]
    simp only [uncurry] at run ⊢
    cases r5 with
    | Err e => simp at run
    | Ok id =>
    simp only [bind_ok] at run ⊢
    obtain ⟨reply, eq, run⟩ := bound run
    rw [eq, bind_ok]
    obtain ⟨ready, eq, run⟩ := bound run
    rw [eq, bind_ok]
    obtain ⟨wake', eq, run⟩ := bound run
    rw [eq, bind_ok]
    obtain ⟨level, eq, run⟩ := bound run
    rw [eq, bind_ok]
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    rfl

/-- What a receiver never changes: its flow, the size of its answers and the packet of its
    drain timer. -/
def swiftFixed (r : image.SwiftReceiverState) : event.FlowId × U64 × event.PayloadId :=
  (r.flow, r.ack_size_bytes, r.drain_timer_payload)

private theorem on_data_fixed {r : image.SwiftReceiverState} {stop now size : U64} {header : image.SwiftDataHeader} :
    Holds (swift.on_data r stop now size header) fun v => swiftFixed v.2 = swiftFixed r := by
  have one : Holds (swift.reserve_rx_pool r stop now size) fun v => swiftFixed v.2 = swiftFixed r := by
    unfold swift.reserve_rx_pool; dsimp only; unwind; all_goals rfl
  have two : ∀ (r : image.SwiftReceiverState) psn, Holds (swift.apply_gbn_receive r now psn size)
      fun v => swiftFixed v.2 = swiftFixed r := by
    intro r psn; unfold swift.apply_gbn_receive; unwind; all_goals rfl
  unfold swift.on_data
  unwind
  all_goals first
    | rfl
    | exact one _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›
    | (have last := ‹(ite _ (ok _) (ok _) : Result image.SwiftReceiverState) = ok _›
       split at last <;> (cases same last
                          exact (two _ _ _ ‹swift.apply_gbn_receive _ _ _ _ = ok _›).trans
                            (one _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›)))

/-- **The answer of a Swift receiver** is unmarked feedback of the packet's flow with a new id
    and the size that the receiver has for it. The drain timer has the receiver's own packet. -/
theorem swift_received {node : event.NodeId} {count stop received next sourced received' next' sourced' : U64}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.SwiftDataHeader} {full idle pending wake : Bool}
    {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut}
    (run : scalar.swift.receive_data node count a packet header stop full r received next sourced idle pending =
      ok (.Ok out, r', received', next', sourced', wake)) :
    swiftFixed r' = swiftFixed r ∧ out.drain_token = r.drain_timer_payload ∧
      match out.reply with
      | none => next' = next
      | some f => f.id.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1 ∧ f.ecn_marked = false ∧
          kindOf f.kind = .feedback ∧ f.flow = packet.flow ∧ f.size_bytes = r.ack_size_bytes ∧ edgeOf f = none := by
  have run := swift_received_plain run
  obtain ⟨reply, ready, drain, token, record⟩ := out
  unfold scalar.swift.receive_data at run
  obtain ⟨⟨r1, r2⟩, step, run⟩ := bound run
  have fixed := on_data_fixed _ step
  have size : r2.ack_size_bytes = r.ack_size_bytes := congrArg (·.2.1) fixed
  have drains : r2.drain_timer_payload = r.drain_timer_payload := congrArg (·.2.2) fixed
  simp only [uncurry] at run
  obtain ⟨r3, _, run⟩ := bound run
  cases r3 with
  | Err e => simp at run
  | Ok took =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
  obtain ⟨r4, _, run⟩ := bound run
  cases r4 with
  | Err e => simp at run
  | Ok total =>
  simp only [bind_ok] at run
  cases word : took.feedback with
  | none =>
    simp only [word, Bool.false_eq_true, ite_false] at run
    obtain ⟨level, _, run⟩ := bound run
    cases same run
    exact ⟨fixed, drains, rfl⟩
  | some fb =>
    simp only [word, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r5, n1, s1⟩, alloc, run⟩ := bound run
    simp only [uncurry] at run
    cases r5 with
    | Err e => simp at run
    | Ok id =>
    obtain ⟨named, counter⟩ := allocated (by unfold scalar.qp.allocate; unfold scalar.swift.allocate at alloc; exact alloc)
    simp only [bind_ok] at run
    obtain ⟨f, made, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    refine ⟨fixed, drains, ?_⟩
    unfold scalar.swift.feedback_packet at made
    split at made <;> (cases same made; exact ⟨named, counter, rfl, rfl, rfl, size, rfl⟩)

/-- `on_data` is the receiver step of the Swift specification. -/
theorem on_data_shared : RustSwift.swift.on_data = swift.on_data := by
  with_unfolding_all rfl

/-- **The receiver takes the packet as the Swift specification word**, if its ring of arrivals
    is in the usual state (`RingInv`), and it stays so. -/
theorem swift_received_spec {node : event.NodeId} {count stop received next sourced received' next' sourced' : U64}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.SwiftDataHeader} {full idle pending wake : Bool}
    {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut} (usual : SwiftProof.RingInv r)
    (run : scalar.swift.receive_data node count a packet header stop full r received next sourced idle pending =
      ok (.Ok out, r', received', next', sourced', wake)) :
    ∃ sr, SwiftSpec.onData (SwiftProof.receiverConfigOf r) (SwiftProof.receiverStateOf r) stop.val a.key.time_ns.val
        packet.size_bytes.val (SwiftProof.dataHeaderOf header) = .ok sr ∧
      SwiftProof.receiverStateOf r' = sr.state ∧ out.drain_timer_ns.map (·.val) = sr.drainTimerNs ∧
      (out.reply.isSome = sr.feedback.isSome) ∧ SwiftProof.RingInv r' := by
  have run := swift_received_plain run
  obtain ⟨reply, ready, drain, token, record⟩ := out
  obtain ⟨res, r2, step, refines⟩ := SwiftProof.on_data_refines r stop a.key.time_ns packet.size_bytes header usual
  rw [on_data_shared] at step
  unfold scalar.swift.receive_data at run
  rw [step, bind_ok] at run
  simp only [uncurry] at run
  cases res with
  | Err e =>
    simp only [core.result.Result.map_err] at run
    obtain ⟨_, eq, run⟩ := bound run
    obtain ⟨_, _, eq⟩ := bound eq
    cases same eq
    simp at run
  | Ok took =>
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
  split at refines
  · rename_i o sr ok' spec
    cases ok'
    obtain ⟨state, -, -, timer, answer, inv⟩ := refines
    refine ⟨sr, spec, ?_⟩
    obtain ⟨r4, _, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok total =>
    simp only [bind_ok] at run
    cases word : took.feedback with
    | none =>
      simp only [word, Bool.false_eq_true, ite_false] at run answer
      obtain ⟨level, _, run⟩ := bound run
      cases same run
      refine ⟨state, timer, ?_, inv⟩
      cases said : sr.feedback with
      | none => rfl
      | some _ => rw [said] at answer; exact answer.elim
    | some fb =>
      simp only [word, Bool.false_eq_true, ite_false] at run answer
      obtain ⟨⟨r5, n1, s1⟩, _, run⟩ := bound run
      simp only [uncurry] at run
      cases r5 with
      | Err e => simp at run
      | Ok id =>
      simp only [bind_ok] at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      refine ⟨state, timer, ?_, inv⟩
      cases said : sr.feedback with
      | none => rw [said] at answer; exact answer.elim
      | some _ => rfl
  · rename_i no _; cases no
  · exact refines.elim

/-! ## The host -/

/-- The parts of a host, lent to the receivers of Swift. -/
theorem swift_parts {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) :
    ∃ s, (states x.hosts)[node.state_slot.val]? = some s ∧ v.swift_receivers = s.swift_receivers ∧
      v.received_packets = s.received_packets ∧ v.next_payload_seq = s.next_payload_seq ∧
      v.sourced_packets = s.sourced_packets ∧ v.in_service = s.in_service ∧ v.tx_ready_pending = s.tx_ready_pending ∧
      ∀ wake next sourced total receivers, Rehomed x (back (.Ok ({ v with
          tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
          received_packets := total, swift_receivers := receivers }, index))) node.state_slot.val { s with
            tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
            received_packets := total, swift_receivers := receivers } := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at run
  cases same run
  exact ⟨s, at' ▸ E.state, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rehomed E at' _⟩

/-- The answer of a Swift receiver was sent, from `w` to `y`. -/
def SwiftAnswered (w y : Rust) (node : image.NodeDescriptor) (a : Raw) (blank mid : Children) :
    Option (image.PacketDescriptor × Bool) → Prop
  | none => y = w ∧ mid = blank
  | some (reply, ready) => Completion.Wrote [.sourced reply] w y ∧ ∃ s s', Replied w y node.state_slot.val a reply s s' ∧
      if ready then scalar.switch.ChildEmission.emit ⟨node.id, .TxReady, reply.id, a.key.time_ns⟩ node.id
          s.next_origin_seq a blank = ok (.Ok (), s'.next_origin_seq, mid)
        else s'.next_origin_seq = s.next_origin_seq ∧ mid = blank

/-- An answer is recorded as a packet that this host injects. -/
theorem SwiftAnswered.wrote {w y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank mid : Children} :
    ∀ {out : Option (image.PacketDescriptor × Bool)}, SwiftAnswered w y node a blank mid out →
      Completion.Wrote ((out.map (·.1)).toList.map .sourced) w y
  | none, sent => .silent (by rw [sent.1])
  | some _, sent => sent.1

/-- The drain timer of a Swift receiver was sent, from `y` to `z`. -/
def Drains (y z : Rust) (node : image.NodeDescriptor) (a : Raw) (mid children : Children) (token : event.PayloadId) :
    Option U64 → Prop
  | none => z = y ∧ children = mid
  | some t => scalar.host.TransitionState.emit_from_host y node a ⟨node.id, .PacingTimer, token, t⟩ mid = ok (.Ok (), z, children)

/-- `emit_from_host` records nothing. -/
theorem emit_silent {v y : Rust} {node : image.NodeDescriptor} {a : Raw} {op : scalar.ChildEmission} {before out : Children}
    (whole : v.local_node = none)
    (run : scalar.host.TransitionState.emit_from_host v node a op before = ok (.Ok (), y, out)) :
    Completion.ledger y = Completion.ledger v := by
  unfold scalar.host.TransitionState.emit_from_host at run
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok s =>
  obtain ⟨_, put⟩ := state_lent whole lend
  simp only [uncurry] at run
  obtain ⟨⟨r1, last, out1⟩, _, run⟩ := bound run
  cases same run
  obtain ⟨_, eq, _⟩ := put { s with next_origin_seq := last }
  rw [eq]; rfl

theorem Drains.silent {y z : Rust} {node : image.NodeDescriptor} {a : Raw} {mid children : Children} {token : event.PayloadId}
    (whole : y.local_node = none) :
    ∀ {due : Option U64}, Drains y z node a mid children token due → Completion.ledger z = Completion.ledger y
  | none, sent => by rw [sent.1]
  | some _, sent => emit_silent whole sent

/-- **The packet of an answer waits in the queue**: `insert_packet`, `enqueue_source_packet`
    and the trace. It is the work of `send_reply` without its wake. -/
theorem swift_queued {w u v y : Rust} {node : image.NodeDescriptor} {a : Raw} {reply : image.PacketDescriptor}
    (whole : w.local_node = none) (inv : StoreProof.StoreInv StoreProof.payloadOf w.packets)
    (enter : scalar.TransitionState.insert_packet w reply (some a.key.time_ns) = ok (.Ok (), u))
    (wait : scalar.host.TransitionState.enqueue_source_packet u node reply a.key.time_ns = ok (.Ok (), v))
    (log : scalar.record.sourced scalar.TransitionState.Insts.Days_executorScalarRecordSink v node.id reply = ok (.Ok (), y)) :
    ∃ s s', Replied w y node.state_slot.val a reply s s' ∧ s'.next_origin_seq = s.next_origin_seq ∧
      Completion.Wrote [.sourced reply] w y := by
  obtain ⟨absent, ⟨ps, rfl⟩, inv', stock⟩ := SourceTick.entered inv enter
  unfold scalar.host.TransitionState.enqueue_source_packet at wait
  obtain ⟨⟨r2, back⟩, port, wait⟩ := bound wait
  cases r2 with
  | Err e => cases same wait
  | Ok p =>
  obtain ⟨s, host, rfl, put⟩ := port_lent (by exact whole) port
  obtain ⟨q, line, wait⟩ := bound wait
  have order := SourceTick.enqueued (packets := ps) (TcpSend.reads_of inv') line
  cases same wait
  obtain ⟨hs, eq, slots, state⟩ := put { Arrival.portOf s ps with queue := q } s.sourced_packets
  rw [eq] at log
  have wrote := Completion.sourced_wrote log
  obtain ⟨summary, observed, departures, mechanism, rfl⟩ := SourceTick.recorded log
  exact ⟨s, { s with queue := q }, ⟨host, state, slots, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, absent, inv', stock, order,
    ((KeepsPaths.of rfl rfl : KeepsPaths w { w with packets := ps }).weaken fun _ => False.elim).around rfl rfl rfl rfl rfl, rfl⟩, rfl,
    wrote.frame rfl rfl⟩

/-- The wake after the answer. -/
theorem swift_woken {w v y : Rust} {node : image.NodeDescriptor} {a : Raw} {reply : image.PacketDescriptor}
    {s s' : image.HostState} {op : scalar.ChildEmission} {before out : Children} (whole : w.local_node = none)
    (R : Replied w v node.state_slot.val a reply s s') (still : s'.next_origin_seq = s.next_origin_seq)
    (run : scalar.host.TransitionState.emit_from_host v node a op before = ok (.Ok (), y, out)) :
    ∃ t, Replied w y node.state_slot.val a reply s t ∧
      scalar.switch.ChildEmission.emit op node.id s.next_origin_seq a before = ok (.Ok (), t.next_origin_seq, out) ∧
      Completion.ledger y = Completion.ledger v := by
  unfold scalar.host.TransitionState.emit_from_host at run
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok s2 =>
  obtain ⟨host, put⟩ := state_lent (R.aside.2.2.2.1.trans whole) lend
  have at' : (states v.hosts)[node.state_slot.val]? = some s' := by
    rw [R.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp R.host).1]
  obtain rfl : s2 = s' := Option.some.inj (host.symm.trans at')
  simp only [uncurry] at run
  obtain ⟨⟨r1, last, out1⟩, emit, run⟩ := bound run
  cases same run
  obtain ⟨hs, eq, slots, state⟩ := put { s2 with next_origin_seq := last }
  rw [eq]
  refine ⟨{ s2 with next_origin_seq := last }, ⟨R.host, ?_, slots.trans R.slots, R.aside, R.absent, R.store, R.stock, R.queue,
    R.paths.around rfl rfl rfl rfl rfl, by rw [R.row]⟩, still ▸ emit, rfl⟩
  change states hs = _
  rw [state, R.hosts, List.set_set]

/-- **`host_swift_data_arrival` on the shipped code.** The packet ended in `w`. -/
theorem swift_data_does {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.SwiftDataHeader} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_swift_data_arrival x node a packet header blank = ok (.Ok (), y, children)) :
    ∃ s rs position r r' count out total next sourced wake f w x1 mid,
      s.swift_receivers = some rs ∧
      scalar.flow_position image.SwiftReceiverState.Insts.Days_executorScalarOfFlow rs.receivers packet.flow = ok (some position) ∧
      rs.receivers.val[position.val]? = some r ∧ count.val = x.image.nodes.val.length ∧
      scalar.swift.receive_data node.id count a packet header x.image.stop_time_ns false r s.received_packets s.next_payload_seq
        s.sourced_packets s.in_service.isNone s.tx_ready_pending = ok (.Ok out, r', total, next, sourced, wake) ∧
      flowOf x.image packet.flow = some f ∧ node.id = f.target ∧
      Taken x w node.state_slot.val packet s { s with
        tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
        swift_receivers := some { receivers := rs.receivers.set position r' } } ∧
      Completion.Wrote [.arrived packet a.key .Delivered] x w ∧
      SwiftAnswered w x1 node a blank mid (out.reply.map (·, out.schedule_ready)) ∧
      Drains x1 y node a mid children out.drain_token out.drain_timer_ns := by
  unfold scalar.host.TransitionState.host_swift_data_arrival at run
  obtain ⟨r0, look, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
  | Ok f =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, ends, run⟩ := bound run
  split at run
  · cases same run
  rename_i no
  obtain ⟨r1, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r2, back⟩, lend, run⟩ := bound run
  cases r2 with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, host, receivers, received, seq, sourced0, busy, pending, put⟩ := swift_parts whole lend
  simp only [uncurry] at run
  cases has : v.swift_receivers with
  | none => rw [has] at run; cases same run
  | some rs =>
  rw [has] at run
  obtain ⟨o, found, run⟩ := bound run
  cases o with
  | none => cases same run
  | some position =>
  obtain ⟨⟨r, putBack⟩, borrow, run⟩ := bound run
  unfold Slice.index_mut_usize at borrow
  obtain ⟨r', value, borrow⟩ := bound borrow
  cases same borrow
  have at' : rs.receivers.val[position.val]? = some r := by
    unfold Slice.index_usize at value
    split at value
    · simp at value
    · rename_i eq; cases same value; exact eq
  simp only [uncurry] at run
  obtain ⟨⟨r3, r', total, next, sourced, wake⟩, take, run⟩ := bound run
  cases r3 with
  | Err e => simp at run
  | Ok out =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨r4, x0⟩, log, run⟩ := bound run
  cases r4 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨r5, x2⟩, mark, run⟩ := bound run
  cases r5 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨trace, _, run⟩ := bound run
  obtain ⟨hs, eq, kept, state⟩ := put wake next sourced total (some { receivers := rs.receivers.set position r' })
  have ended : scalar.host.TransitionState.deliver false { x with hosts := hs } node.id a packet .Delivered = ok (.Ok (), x2) := by
    rw [← eq]
    simp only [scalar.host.TransitionState.deliver, log, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      scalar.TransitionState.mark_terminal_mode, mark, Bool.false_eq_true, ite_false]
  have T := (quiet (mark := none) store (.inl rfl) host ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ kept state (.of rfl rfl) ended).traced trace
  have wrote : Completion.Wrote [.arrived packet a.key .Delivered] x { x2 with mechanism_transitions := trace } :=
    (quiet_wrote store (.inl rfl) ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ ended).frame rfl rfl
  have wholeW : x2.local_node = none := T.whole.trans whole
  have storeW : StoreProof.StoreInv StoreProof.payloadOf x2.packets := T.store
  rw [received, seq, sourced0, busy, pending] at take
  have take := swift_received_plain take
  have here : flowOf x.image packet.flow = some f ∧ node.id = f.target := by
    refine ⟨by unfold scalar.TransitionState.flow at look; unfold flowOf; rw [look]; rfl, ?_⟩
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at ends
    obtain ⟨c, test, ends⟩ := bound ends
    simp only [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at test
    obtain rfl := same test
    have eq := same ends
    simp only [Bool.not_eq_true] at no
    rw [no] at eq
    exact (of_decide_eq_true (Classical.not_not.mp (of_decide_eq_false eq))).symm
  refine ⟨s, rs, position, r, r', count, { out with record := none }, total, next, sourced, wake, f,
    { x2 with mechanism_transitions := trace }, ?_⟩
  suffices ∃ x1 mid, SwiftAnswered { x2 with mechanism_transitions := trace } x1 node a blank mid (out.reply.map (·, out.schedule_ready)) ∧
      Drains x1 y node a mid children out.drain_token out.drain_timer_ns by
    obtain ⟨x1, mid, A, D⟩ := this
    exact ⟨x1, mid, receivers ▸ has, found, at', Arrival.node_count convert read, take, here.1, here.2, T, wrote, A, D⟩
  have drain : ∀ {z : Rust} {mid : Children}, (match out.drain_timer_ns with
      | none => ok (core.result.Result.Ok (), z, mid)
      | some t => do
        let (r, z', children') ← scalar.host.TransitionState.emit_from_host z node a ⟨node.id, .PacingTimer, out.drain_token, t⟩ mid
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => ok (core.result.Result.Ok (), z', children')
        | .Break residual => do
          let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
            (core.convert.FromSame scalar.ExecutionError) residual
          ok (r', z', children')) = ok (.Ok (), y, children) →
      Drains z y node a mid children out.drain_token out.drain_timer_ns := by
    intro z mid run
    cases timer : out.drain_timer_ns with
    | none => rw [timer] at run; cases same run; exact ⟨rfl, rfl⟩
    | some t =>
      rw [timer] at run
      obtain ⟨⟨r, z', children'⟩, emit, run⟩ := bound run
      cases r with
      | Err e => simp at run
      | Ok _ =>
        simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        cases same run; exact emit
  cases answer : out.reply with
  | none =>
    rw [answer] at run
    exact ⟨_, _, ⟨rfl, rfl⟩, drain run⟩
  | some reply =>
    rw [answer] at run
    obtain ⟨⟨r6, u⟩, enter, run⟩ := bound run
    cases r6 with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, bind_ok] at run
    obtain ⟨⟨r7, v'⟩, wait, run⟩ := bound run
    cases r7 with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, bind_ok] at run
    obtain ⟨⟨r8, z⟩, logged, run⟩ := bound run
    cases r8 with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, bind_ok] at run
    obtain ⟨t, t', R, still, joins⟩ := swift_queued (w := { x2 with mechanism_transitions := trace }) wholeW storeW enter wait logged
    cases ready : out.schedule_ready with
    | false =>
      simp only [ready, Bool.false_eq_true, ite_false] at run
      exact ⟨z, blank, ⟨joins, t, t', R, by simpa using still⟩, drain run⟩
    | true =>
      simp only [ready, ite_true] at run
      obtain ⟨⟨r9, z', mid⟩, wakes', run⟩ := bound run
      cases r9 with
      | Err e => simp at run
      | Ok _ =>
      simp only [uncurry, bind_ok] at run
      obtain ⟨t'', R', emit, kept'⟩ := swift_woken (w := { x2 with mechanism_transitions := trace }) wholeW R still wakes'
      exact ⟨z', mid, ⟨joins.frame rfl kept', t, t'', R', by simpa using emit⟩, drain run⟩

/-! ## The step of the protocol -/

/-- The drain timer that the receiver sets, if it sets one. -/
def drainOps (node : event.NodeId) (token : event.PayloadId) (due : Option U64) : List scalar.ChildEmission :=
  (due.map fun t => ⟨node, .PacingTimer, token, t⟩).toList

/-- The drain timer is no wake. -/
theorem drainOps_due {node : event.NodeId} {token : event.PayloadId} {due : Option U64} {now : U64} :
    ∀ o ∈ drainOps node token due, o.kind = .TxReady → o.time_ns = now := by
  intro o mem is
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  cases is

/-- **What Swift data does to a host.** -/
def swiftDataReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    let net := input.privateState.rest.net
    ∃ (packet : RustTime.image.PacketDescriptor) (header : RustTime.image.SwiftDataHeader)
      (rs : RustTime.image.SwiftHostReceivers) (position : Usize) (r r' : RustTime.image.SwiftReceiverState) (count : U64)
      (busy : Option event.PayloadId) (out : scalar.swift.DataOut) (total next sourced : U64) (wake : Bool),
      Brings sent a packet ∧ packet.kind = .SwiftData header ∧ st.swift_receivers = some rs ∧
      scalar.flow_position image.SwiftReceiverState.Insts.Days_executorScalarOfFlow rs.receivers packet.flow = ok (some position) ∧
      rs.receivers.val[position.val]? = some r ∧ count.val = net.nodes.val.length ∧
      (busy.map (·.val)).toList = input.committedService ∧
      scalar.swift.receive_data a.target count a packet header net.stop_time_ns false r st.received_packets st.next_payload_seq
        st.sourced_packets busy.isNone input.privateState.wake = ok (.Ok out, r', total, next, sourced, wake) ∧
      plan = { settles input a { st with
          swift_receivers := some { receivers := rs.receivers.set position r' }, received_packets := total
          next_payload_seq := next, sourced_packets := sourced } wake (out.reply.map (·, out.schedule_ready))
          (ends := some .Delivered) with
        ops := wakes a (out.reply.map (·, out.schedule_ready)) ++ drainOps a.target out.drain_token out.drain_timer_ns } ∧
      timer = none

theorem swiftDataReplies_once {sent : Sent} {k input a plan plan' timer timer'}
    (one : swiftDataReplies sent k input a plan timer) (two : swiftDataReplies sent k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, rs, position, r, r1, count, busy, out, total, next, sourced, wake, came, kind, has, found, at', nodes, serves, step, rfl, rfl⟩ := one
  obtain ⟨p', h', rs', position', r2, r3, count', busy', out', total', next', sourced', wake', came', kind', has', found', at2, nodes',
    serves', step', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl := image.PacketKind.SwiftData.inj (kind.symm.trans kind')
  obtain rfl := Option.some.inj (has.symm.trans has')
  obtain rfl := Option.some.inj (same (found.symm.trans found'))
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes.trans nodes'.symm)
  have idle : busy.isNone = busy'.isNone := by
    have := serves.trans serves'.symm
    cases busy <;> cases busy' <;> simp at this ⊢
  rw [idle] at step
  have eq := same (step.symm.trans step')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
  exact ⟨rfl, rfl⟩

/-- The packet of the event is Swift data. -/
def SwiftData (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .SwiftData header

/-- **The packet of each drain timer is a timer packet.** The image has it so, and no call
    changes the packet that a receiver has for its timer (`swift_received`). -/
def DrainTokens (image : SimulationImage (family (Role Kept))) (reached : Reached Kept) : Prop :=
  ∀ {x m} {slot : Nat} {s : RustTime.image.HostState}, reached x m → (states x.hosts)[slot]? = some s →
    ∀ r ∈ (receiversOf s).swift, (image.packetIdentity r.drain_timer_payload.val).kind = .rocePacingTimer

section
variable {image : SimulationImage (family (Role Kept))} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- The drain timer after the answer: one more event, and nothing else changes. -/
theorem drained {x x1 y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {s s' : RustTime.image.HostState}
    {reply : Option RustTime.image.PacketDescriptor} {ops : List scalar.ChildEmission} {blank mid children : Children}
    {token : event.PayloadId} {due : Option U64} {rows : List Recorded} (own : node.id = a.target)
    (F : Answering x x1 node.state_slot.val a s s' reply ops) (batch : Batch a s.next_origin_seq blank rows s'.next_origin_seq mid)
    (wires : rows.map Recorded.wire = emits a s.next_origin_seq.val ops) (drain : Drains x1 y node a mid children token due) :
    ∃ last rows', Answering x y node.state_slot.val a s { s' with next_origin_seq := last } reply (ops ++ drainOps a.target token due) ∧
      Batch a s.next_origin_seq blank (rows ++ rows') last children ∧
      (rows ++ rows').map Recorded.wire = emits a s.next_origin_seq.val (ops ++ drainOps a.target token due) ∧
      (∀ row ∈ rows', row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .PacingTimer ∧ row.event.payload = token) ∧
      y.packets = x1.packets ∧ y.superseded_timers = x1.superseded_timers ∧ states y.hosts =
        (states x1.hosts).set node.state_slot.val { s' with next_origin_seq := last } ∧ y.switch_states = x1.switch_states := by
  cases due with
  | none =>
    obtain ⟨rfl, rfl⟩ := drain
    refine ⟨s'.next_origin_seq, [], ?_, ?_, ?_, by simp, rfl, rfl, ?_, rfl⟩
    · simpa [drainOps] using F
    · simpa using batch
    · simpa [drainOps] using wires
    · rw [F.hosts, List.set_set]
  | some t =>
    have host1 : (states x1.hosts)[node.state_slot.val]? = some s' := by
      rw [F.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.host).1]
    unfold Drains scalar.host.TransitionState.emit_from_host at drain
    obtain ⟨⟨r, back⟩, lend, drain⟩ := bound drain
    cases r with
    | Err e => cases same drain
    | Ok s2 =>
    obtain ⟨host, put⟩ := state_lent F.whole lend
    obtain rfl : s2 = s' := Option.some.inj (host.symm.trans host1)
    simp only [uncurry] at drain
    obtain ⟨⟨r1, last, out1⟩, emit, drain⟩ := bound drain
    cases same drain
    obtain ⟨hs, eq, slots, state⟩ := put { s2 with next_origin_seq := last }
    obtain ⟨phase, named, one⟩ := emitted_one own emit
    have more : last.val = s2.next_origin_seq.val + 1 := (wrote_spec one).2.1
    have cursor := F.cursor
    have hosts' : states hs = (states x.hosts).set node.state_slot.val { s2 with next_origin_seq := last } := by
      rw [state, F.hosts, List.set_set]
    refine ⟨last, [⟨_, none, false⟩], ?_, batch_append batch (.cons one (.nil _ _)), ?_, ?_, ?_⟩
    · rw [eq]
      exact ⟨F.host, hosts', slots.trans F.slots, F.switches, F.whole, F.net, F.ledger, F.flag, F.store, F.stock, F.queue,
        F.paths.around rfl rfl rfl rfl rfl, F.grows, F.busy, F.departed, by simp [drainOps, more, cursor, Nat.add_assoc]⟩
    · rw [List.map_append, wires, emits_append, ← cursor]
      simp [drainOps, emits, Recorded.wire, EventProof.wire, EventProof.key, named, own]
    · intro row inside
      obtain rfl := List.mem_singleton.mp inside
      exact ⟨own, rfl, rfl, rfl⟩
    · rw [eq]; exact ⟨rfl, rfl, state, rfl⟩

/-- **Swift data at a host** is the step `swiftDataReplies`, in every run with Swift. -/
theorem swift_data_arrival
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (enters : Into.Enters d Into.swiftly)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (includes : ∀ {input a plan timer}, swiftDataReplies fix.content .host input a plan timer → replies .host input a plan timer)
    (run : InRun d image (reads false net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached) (tokens : DrainTokens image reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival SwiftData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  obtain ⟨e, header, stored, data⟩ := case
  obtain ⟨t, rs, position, r, r', count, out, total, next, sourced, wake, f, w, x1, mid, has, found, at', nodes, receive, target, here, T,
    wrote, sent, drain⟩ := swift_data_does real.whole real.store
      (Into.swift_data enters (hosted_by (Prod.mk.inj role).1) call real.store stored data ran)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, data, kindOf]
  rw [own] at receive
  obtain ⟨fixed, token, shape⟩ := swift_received receive
  have flow : r'.flow = r.flow := congrArg (·.1) fixed
  have size : r'.ack_size_bytes = r.ack_size_bytes := congrArg (·.2.1) fixed
  have called : r.flow = e.descriptor.flow := by
    obtain ⟨r0, there', called⟩ := position_flow found
    obtain rfl : r0 = r := Option.some.inj (there'.symm.trans at')
    exact Result.ok_injective called
  let s₁ : RustTime.image.HostState := { t with
    tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
    swift_receivers := some { receivers := rs.receivers.set position r' } }
  have hears : Reception net t s₁ := by
    refine ⟨rfl, rfl, id, ?_, rfl, ⟨rfl, fun _ => rfl⟩⟩
    simp only [Receivers.fixed, receiversOf, s₁, has, Option.map_some, Option.getD_some, Slice.set_val_eq]
    rw [set_view at' (fun r => (r.flow, r.ack_size_bytes)) (by simp only [flow, size]), set_view at' (·.drain_timer_payload) (congrArg (·.2.2) fixed)]
  let given' := out.reply.map (·, out.schedule_ready)
  have made : ∀ q ∈ given', Made x a e.descriptor t s₁ q.1 false := by
    intro q is
    obtain ⟨reply, answer, rfl⟩ := Option.map_eq_some_iff.mp is
    rw [answer] at shape
    obtain ⟨id, counter, mark, kind', flow', -, -⟩ := shape
    exact ⟨by rw [id, nodes], counter, mark, kind', flow'⟩
  have fitting : ∀ q ∈ given', fits (factsOf q.1) := by
    intro q is
    obtain ⟨reply, answer, rfl⟩ := Option.map_eq_some_iff.mp is
    rw [answer] at shape
    obtain ⟨-, -, -, kind', flow', bytes, edge⟩ := shape
    refine hears.answer_fits sized run there T.host stored (by rw [data]; rfl) kind' flow' (fun _ => by rw [data]; rfl) ?_ fun k is => nomatch edge.symm.trans is
    have mem : r' ∈ (receiversOf s₁).swift := by
      simp only [receiversOf, s₁, Option.map_some, Option.getD_some, Slice.set_val_eq]
      exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1)
    rw [show (reply.flow, reply.size_bytes) = (r'.flow, r'.ack_size_bytes) from Prod.ext
      (flow'.trans (called.symm.trans flow.symm)) (bytes.trans size.symm)]
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, .tail _ (.tail _ (.head _)), List.mem_map_of_mem mem⟩)
  have joins : Completion.Wrote ((given'.map (·.1)).toList.map .sourced) w x1 := sent.wrote
  -- The answer.
  obtain ⟨s', row', F, sends, timers⟩ : ∃ s', s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } ∧
      Answering x x1 n.state_slot.val a t s' (given'.map (·.1)) (wakes a given') none ∧
      Sends a t.next_origin_seq s'.next_origin_seq (alloc.vec.Vec.new _) mid given' ∧
      x1.superseded_timers = x.superseded_timers := by
    cases answer : out.reply with
    | none =>
      have is : given' = none := by simp only [given', answer, Option.map_none]
      rw [answer] at sent shape
      obtain ⟨rfl, rfl⟩ := sent
      rw [is]
      exact ⟨s₁, rfl, T.silent real.whole named (by change _ ≤ next.val; rw [show next = _ from shape]) ⟨rfl, rfl, rfl, rfl⟩, rfl, T.timers⟩
    | some reply =>
      have is : given' = some (reply, out.schedule_ready) := by simp only [given', answer, Option.map_some]
      rw [answer] at sent
      obtain ⟨_, s2, s', R, sends⟩ := sent
      have M := made _ is
      have start : s2.next_origin_seq = t.next_origin_seq := by
        have at2 : (states w.hosts)[n.state_slot.val]? = some s₁ := by
          rw [T.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp T.host).1]
        rw [Option.some.inj (R.host.symm.trans at2)]
      rw [own, start] at sends
      have cursor : s'.next_origin_seq.val = s2.next_origin_seq.val + (wakes a (some (reply, out.schedule_ready))).length := by
        rw [start]
        cases ready : out.schedule_ready with
        | false => rw [ready] at sends; simp only [Bool.false_eq_true, ite_false] at sends; rw [sends.1]; rfl
        | true =>
          rw [ready] at sends; simp only [ite_true] at sends
          obtain ⟨_, _, _, _, _, more, _⟩ := woken sends
          rw [more]; rfl
      have differs : reply.id.val ≠ e.descriptor.id.val := fun eq =>
        M.unissued returns (run.still there).image.symm mem kindN owner sync T.host (by
          rw [eq, named]
          exact sync.valid.2.2.2.2.2.2.2.1.flying _ live.1 (.inl (by change kind a.kind = _; rw [call]; rfl)))
      obtain ⟨rfl, F⟩ := T.answers R real.whole named differs (Nat.le_of_lt (by rw [M.counter]; exact Nat.lt_succ_self _))
        ⟨rfl, rfl, rfl, rfl⟩ cursor
      rw [is]
      refine ⟨s', R.row, F, ?_, R.aside.2.2.2.2.2.2.1.trans T.timers⟩
      cases ready : out.schedule_ready with
      | false => rw [ready] at sends; exact sends.2
      | true => rw [ready] at sends; exact sends
  have packets1 : x1.packets = shown.packets := by
    cases due : out.drain_timer_ns with
    | none => rw [due] at drain; rw [drain.1]
    | some t =>
      rw [due] at drain
      obtain ⟨_, _, _, eq, _⟩ := emit_took F.whole own drain
      exact eq.1.symm
  refine receiving (SPRAY := false) (mark := none) (ends := some .Delivered) listed returns run owned sync wf live mem owner rfl role ran F
    (fun _ _ => by simp only [packets, packets1]) sends target (own ▸ here)
    (by rw [row']; exact ⟨hears.1, hears.2, hears.3, hears.4, hears.5, hears.6⟩) (hops := none)
    (by rw [row']; rfl) (fun q is => by rw [row']; exact ⟨(made q is).1, (made q is).2, (made q is).3, (made q is).4, (made q is).5⟩)
    fitting (by simp) rfl (.still (by rw [row']; rfl) rfl) fun rows batch wires rings renewed minted sound echo' records plan => ?_
  obtain ⟨last, rows', G, batch', wires', rings', packets', timers', hosts', switches'⟩ := drained own F batch wires drain
  have drains : (image.packetIdentity out.drain_token.val).kind = .rocePacingTimer := by
    rw [token]
    exact tokens there T.host r (by
      simp only [receiversOf, has, Option.map_some, Option.getD_some]; exact List.mem_of_getElem? at')
  refine answering (SPRAY := false) (later := []) (reply := given'.map (·.1)) (echoes := false) (rows := rows ++ rows')
    (req := none) (timer := none) owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran G rfl
    batch' wires' (fun row inside => ?_) renewed trivial (by rw [timers', timers]; simp) (fun silent _ => data_effect other silent)
    minted (fun _ _ h => by cases h) sound echo' (fun m declared p => ?_) ?_ (ends := some .Delivered)
    (logged := ⟨e, stored, (wrote.trans joins).frame rfl (drain.silent F.whole)⟩)
    (now := fun o mem is => (List.mem_append.mp mem).elim (fun mem => wakes_due o mem is) fun mem => drainOps_due o mem is)
  · rcases List.mem_append.mp inside with one | two
    · exact ⟨(rings row one).1, (rings row one).2.1, .inl (rings row one).2.2⟩
    · obtain ⟨at2, plain, kind', payload⟩ := rings' row two
      exact ⟨at2, plain, .inr (.inl ⟨kind', .inl (payload ▸ drains)⟩)⟩
  · have host1 : (states x1.hosts)[n.state_slot.val]? = some s' := by
      rw [F.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.host).1]
    rw [held_host host1 hosts' switches' fun _ _ => rfl]
    exact records m declared p
  · intro R N l new
    have shape' : erase s' = { erase t with
        swift_receivers := some { receivers := rs.receivers.set position r' }, received_packets := total
        next_payload_seq := next, sourced_packets := sourced } := by rw [row']; rfl
    refine includes ⟨e.descriptor, header, rs, position, r, r', count, t.in_service, out, total, next, sourced, wake,
      (brought run there live.1 call stored).1, data, has, found, at', nodes, rfl, receive, ?_, rfl⟩
    have wake' : s'.tx_ready_pending = wake := by rw [row']
    have := congrArg (fun p : Plan Kept => { p with ops := wakes a given' ++ drainOps a.target out.drain_token out.drain_timer_ns }) plan
    rw [shape', wake'] at this
    exact this

end

end DispatchProof.HostArm
