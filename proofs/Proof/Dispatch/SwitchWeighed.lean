import Proof.Dispatch.SwitchMeter

/-! # `decide_arrival` at a PFC port

`Weighed` says what one successful call does to the state: the monitor and the policy decide,
the packet joins the queue and the class order, or the port counts a drop. The order and the byte counter belong to the selected queue. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady

/-- **What `decide_arrival` does at a PFC port.** Queue `q` with the PFC state `p` becomes
    `q'` with `p'`, by way of `mid`, before WFQ stamps the packet. The packet has the flow `f`
    and the class `lane`. -/
structure Weighed (via : Option spray.DecodedPath) (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (packet : image.PacketDescriptor)
    (slot : Nat) (index : Usize) (s s' : image.SwitchState) (q mid q' : image.SwitchQueueState) (p p' : image.PfcQueueState)
    (f : image.FlowDescriptor) (lane : Usize) (o : scalar.pfc.egress.Admission) (place : scalar.queue.Place)
    (rate b b' count : U64) (v v' : alloc.vec.Vec U64) : Prop where
  flow : HostArm.flowOf x.image packet.flow = some f
  placed : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate))
  bytes : x.switch_queue_bytes.val[slot]? = some v
  byte : v.val[index.val]? = some b
  bytes' : y.switch_queue_bytes.val = x.switch_queue_bytes.val.set slot v'
  byte' : v'.val = v.val.set index.val b'
  states : y.switch_states.val = x.switch_states.val.set slot s'
  frame : ∃ states bytes orders, y = { x with switch_states := states, switch_queue_bytes := bytes, switch_pfc_orders := orders }
  order : orderAt y.switch_pfc_orders slot index.val =
    if o.kept = true then queued (orderAt x.switch_pfc_orders slot index.val) lane else orderAt x.switch_pfc_orders slot index.val
  orders : ∀ i j, ¬(i = slot ∧ j = index.val) →
    orderAt y.switch_pfc_orders i j = orderAt x.switch_pfc_orders i j
  queues : s'.queues.val = s.queues.val.set index.val q'
  counted : U64.checked_add s.arrived_packets 1#u64 = some s'.arrived_packets
  state : ∃ queues arrived dropped, s' =
    { s with queues := queues, arrived_packets := arrived, dropped_packets := dropped }
  waiting : ∃ queue pending, mid = { q with queue := queue, tx_ready_pending := pending, pfc := withPfc q.pfc p' }
  size : count.val = q.queue.contents.length
  short : q.queue.contents.length ≤ Usize.max
  classed : laneIn f packet.kind = some lane
  gauged : gauge p parent packet lane (enteredOver x.image via node.id q.egress_link f packet.kind)
    (QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent (UScalar.cast .U64 index))
    (UScalar.cast .U64 index) =
      some (o.choice, o.update, p')
  kept : o.kept = stays o.choice
  mark : o.mark = marks o.choice
  arrived : if o.kept = true then
      let wakes := q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending && openAt p.paused_by_controller lane.val
      U64.checked_add b packet.size_bytes = some b' ∧ Takes (orderAt x.switch_pfc_orders slot index.val) lane ∧
        s'.dropped_packets = s.dropped_packets ∧
        mid.queue.contents = QueueRole.placed place q.queue.contents parent.payload ∧
        o.token = (if wakes = true then some parent.payload else none) ∧
        mid.tx_ready_pending = (q.tx_ready_pending || wakes)
    else b' = b ∧ U64.checked_add s.dropped_packets 1#u64 = some s'.dropped_packets ∧ o.token = none ∧
      mid.tx_ready_pending = q.tx_ready_pending ∧ mid.queue = q.queue
  ranks : if o.kept then scalar.switch.rank mid packet parent.key.time_ns rate node.id = ok (.Ok (), q') else q' = mid

theorem weighed_at {HPCC SPRAY TRIM : Bool} {via : Option spray.DecodedPath} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {slot index : Usize} {s : image.SwitchState} {q : image.SwitchQueueState}
    {p : image.PfcQueueState} {o : scalar.pfc.egress.Admission} (read : x.switch_states.val[slot.val]? = some s)
    (selected : s.queues.val[index.val]? = some q) (which : pfcOf q.pfc = some p) (known : Telemetric HPCC q.pfc)
    (adm : QueueRole.Admitted q.drop_mark) (whole : trimOf q.pfc = none)
    (ways : ∀ v, HostArm.decodes SPRAY x packet = ok v → ∀ f, HostArm.flowOf x.image packet.flow = some f →
      enteredOver x.image v node.id q.egress_link f packet.kind =
        enteredOver x.image via node.id q.egress_link f packet.kind)
    (run : scalar.switch.TransitionState.decide_arrival HPCC SPRAY TRIM x node parent packet slot index = ok (.Ok o, y)) :
    ∃ s' mid q' p' f lane place rate b b' count v v',
      Weighed via x y node parent packet slot.val index s s' q mid q' p p' f lane o place rate b b' count v v' := by
  unfold scalar.switch.TransitionState.decide_arrival at run
  obtain ⟨s0, readState, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readState))
  obtain ⟨q0, readQueue, run⟩ := bound run
  obtain rfl : q = q0 := Option.some.inj (selected.symm.trans (looked readQueue))
  obtain ⟨id, cast, run⟩ := bound run
  have id0 : id = UScalar.cast .U64 index := (same cast).symm
  obtain ⟨r, placeRun, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨place, rate⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨r, flowRun, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨flow, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨_, look, run⟩ := bound run
  rw [pfc_read known, which] at look
  cases same look
  simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at run
  obtain ⟨r, enter, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨incoming, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨⟨s1, putState⟩, readState, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain rfl : s = s1 := Option.some.inj (read.symm.trans atState)
  obtain ⟨_, more, run⟩ := bound run
  cases same more
  obtain ⟨r, count', run⟩ := bound run
  cases counted : U64.checked_add s.arrived_packets 1#u64 with
  | none => rw [counted] at count'; cases same count'; stopped run
  | some arrived =>
  rw [counted] at count'
  cases same count'
  kept run
  obtain ⟨⟨q1, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : q = q1 := Option.some.inj (selected.symm.trans atQueue)
  obtain ⟨⟨v, putBytes⟩, readBytes, run⟩ := bound run
  obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
  obtain ⟨⟨b, putByte⟩, readByte, run⟩ := bound run
  obtain ⟨atByte, writeByte⟩ := taken readByte
  -- A port with PFC does not trim, so the call has the same steps with and without the flag.
  cases TRIM
  case' true =>
    simp only [ite_true] at run
    obtain ⟨_, look, run⟩ := bound run
    cases same ((trim_read q).symm.trans look)
    simp only [whole, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
  case' false => simp only [Bool.false_eq_true, ite_false] at run
  all_goals
  obtain ⟨⟨_, putPfc⟩, look, run⟩ := bound run
  obtain ⟨rfl, wrote⟩ := pfc_lent known which look
  obtain ⟨⟨ports, putPorts⟩, open', run⟩ := bound run
  obtain ⟨⟨old, putOrder⟩, entry, run⟩ := bound run
  obtain ⟨ordered, put⟩ := lent_at entry
  subst ordered
  subst id0
  obtain ⟨⟨r, b1, pending, drops, left⟩, arrive, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨admission, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨count, lane, size, short, lanes, gauged, keeps, marked, arrived'⟩ := arrival_metered adm open' arrive
  obtain ⟨_, taken', came⟩ := entered enter
  rw [← came, ways _ taken' _ (HostArm.flow_found flowRun)] at gauged
  cases hold : admission.kept with
  | true =>
    simp only [hold, ite_true] at run arrived'
    obtain ⟨charge, orders, takes, dropped, contents, token, pends⟩ := arrived'
    obtain ⟨here, others⟩ := put b1.order (by rw [orders]; simp [queued])
    obtain ⟨⟨r, q'⟩, rank, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    cases same run
    exact ⟨_, { q with queue := left, tx_ready_pending := pending, pfc := withPfc q.pfc _ }, q',
      { p with ingresses := putPorts b1.ingresses },
      flow, lane, place, rate, b, b1.bytes, count, v, putByte b1.bytes,
      { flow := HostArm.flow_found flowRun, placed := placeRun, bytes := atBytes, byte := atByte
        bytes' := writeBytes _, byte' := writeByte _, states := writeState _
        frame := ⟨_, _, _, rfl⟩, order := by rw [hold, ite_eq_left rfl]; exact here.trans orders, orders := others
        queues := writeQueue _, counted := counted, state := ⟨_, _, _, rfl⟩
        waiting := ⟨_, _, rfl⟩, size := size, short := short, classed := lanes, gauged := gauged, kept := keeps, mark := marked
        arrived := by rw [hold, ite_eq_left rfl]; exact ⟨charge, takes, dropped, contents, token, pends⟩
        ranks := by rw [hold, ite_eq_left rfl, ← wrote]; exact rank }⟩
  | false =>
    simp only [hold, Bool.false_eq_true, ite_false] at run arrived'
    obtain ⟨charge, orders, dropped, token, pends, contents⟩ := arrived'
    obtain ⟨here, others⟩ := put b1.order (by rw [orders])
    cases same run
    exact ⟨_, { q with queue := left, tx_ready_pending := pending, pfc := withPfc q.pfc _ }, _,
      { p with ingresses := putPorts b1.ingresses },
      flow, lane, place, rate, b, b1.bytes, count, v, putByte b1.bytes,
      { flow := HostArm.flow_found flowRun, placed := placeRun, bytes := atBytes, byte := atByte
        bytes' := writeBytes _, byte' := writeByte _, states := writeState _
        frame := ⟨_, _, _, rfl⟩, order := by rw [hold, ite_eq_right (by simp)]; exact here.trans orders, orders := others
        queues := writeQueue _, counted := counted, state := ⟨_, _, _, rfl⟩
        waiting := ⟨_, _, rfl⟩, size := size, short := short, classed := lanes, gauged := gauged, kept := keeps, mark := marked
        arrived := by rw [hold, ite_eq_right (by simp)]; exact ⟨charge, dropped, token, pends, contents⟩
        ranks := by rw [hold, ite_eq_right (by simp), ← wrote] }⟩

/-- The rank changes the scheduler and the queue only. -/
theorem rank_rest {mid q' : image.SwitchQueueState} {packet : image.PacketDescriptor} {now rate : U64}
    {node : event.NodeId} (ranks : scalar.switch.rank mid packet now rate node = ok (.Ok (), q')) :
    ∃ scheduler queue, q' = { mid with scheduler := scheduler, queue := queue } := by
  unfold scalar.switch.rank at ranks
  cases kind : mid.scheduler with
  | WeightedFairQueue wfq =>
    simp only [kind] at ranks
    obtain ⟨⟨r, out, left⟩, stamps, ranks⟩ := bound ranks
    replace ranks := passed ranks
    rcases ranks with ⟨_, rfl, ranks⟩ | ⟨_, rfl, ranks⟩
    · cases same ranks; exact ⟨_, _, rfl⟩
    · failed ranks
  | Fifo | StaticPriority _ | DeficitRoundRobin _ | WeightedRoundRobin _ =>
    simp only [kind] at ranks
    cases same ranks; exact ⟨_, _, rfl⟩

/-- The rank of a packet does not look at the link control. -/
theorem rank_control {mid q' : image.SwitchQueueState} {packet : image.PacketDescriptor} {now rate : U64}
    {node : event.NodeId} (c : Option image.SwitchLinkControl)
    (run : scalar.switch.rank mid packet now rate node = ok (.Ok (), q')) :
    scalar.switch.rank { mid with pfc := c } packet now rate node = ok (.Ok (), { q' with pfc := c }) := by
  unfold scalar.switch.rank at run ⊢
  cases kind : mid.scheduler with
  | WeightedFairQueue wfq =>
    simp only [kind] at run ⊢
    obtain ⟨⟨r, out, left⟩, stamps, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    · cases same run
      rw [stamps]
      simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
    · failed run
  | Fifo | StaticPriority _ | DeficitRoundRobin _ | WeightedRoundRobin _ =>
    simp only [kind] at run ⊢
    cases same run; simp only [kind]

end DispatchProof.SwitchArrive
