import Proof.Dispatch.MeteredWrite

/-! # Dropping a packet at the selected PFC port -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf linkOf flowOf)
open scoped HostArm
open ControlFrame (frameOf)

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
  {good : Kept → Prop} {HPCC SPRAY TRIM : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

set_option maxHeartbeats 800000 in
/-- The port drops the packet. -/
theorem metered_dropped_at
    (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    {slot index : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (read : x.switch_states.val[slot.val]? = some s)
    (portRead : s.queues.val[index.val]? = some q)
    (F : FacingAt HPCC fix x a slot.val index.val s q e)
    (port : Metered HPCC image x.image (localPort fix.sent x slot.val index.val s))
    (suited : Admitting image TRIM a.target.val (localPort fix.sent x slot.val index.val s))
    (goes : (factsOf e.descriptor).travels)
    {w z2 z3 : Rust} {s' : RustTime.image.SwitchState} {mid q' : RustTime.image.SwitchQueueState} {p p' : RustTime.image.PfcQueueState}
    {f : RustTime.image.FlowDescriptor} {lane : Usize} {o : scalar.pfc.egress.Admission} {place : scalar.queue.Place}
    {rate b b' count : U64} {v v' : alloc.vec.Vec U64} (which : pfcOf q.pfc = some p)
    (T : Weighed (HostArm.pathsOf fix.chosen e.descriptor.id) x w node a e.descriptor slot.val index s s' q mid q' p p' f lane o place rate b b' count v v')
    {full : Bool} {w1 : Rust}
    (crossed : scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink w o.update.2 = ok (full, w1))
    (traced : Traced w1 z2) (record : scalar.switch.TransitionState.record_admission TRIM z2 node.id a e.descriptor o = ok (.Ok (), z3))
    (hold : o.kept = false) {z4 : Rust}
    (drop : scalar.switch.TransitionState.drop_arrival HPCC SPRAY TRIM z3 slot index e.descriptor = ok (.Ok (), z4))
    (run : scalar.switch.TransitionState.publish_switch_children z4 slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out)) :
    ∃ N l seq, TouchedAt image course fits fix.sent (Metered HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a
        (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s)
        N index.val (portRow fix.sent slot.val q) e l seq before out ∧
      (meteredArrivalAt index.val (s.queues.val.map erase) (HostArm.pathsOf fix.chosen)
        (localPort fix.sent x slot.val index.val s) q.tx_ready_pending (q.in_service.map (·.val)).isNone
        (seenIn x ((waitingPackets q).map (·.val))) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted]
  have queues : (localPort fix.sent x slot.val index.val s).queues = [erase q] := (atPort_read portRead).1
  obtain ⟨netR, arrivedR, droppedR, localBytes, oldBytes, byteR, amount⟩ :=
    local_counters (bits := fix.sent) (x := x) portRead T.bytes T.byte
  have orderR : (localPort fix.sent x slot.val index.val s).order = orderAt x.switch_pfc_orders slot.val index.val := by
    rw [localPort, atPort_eq portRead]
  have mix : SwitchArm.Compatible q.pfc := (compatible_unrecorded _).mp (F.lines.controls _ queues)
  obtain ⟨_, departs, _⟩ := suited _ queues
  obtain ⟨_, ⟨p0, which0⟩, _, fifo⟩ := port.1 _ queues
  have control : pfcOf (erase q).pfc = some p := (pfcOf_unrecorded _).trans which
  -- A port with PFC does not trim, so its high FIFO is empty.
  have bareHigh : high q.pfc = [] := high_pause mix which
  have flat : waitingPackets q = q.queue.contents := by rw [waitingPackets, bareHigh]; rfl
  have queueR : (portRow fix.sent slot.val q).queue = q.queue.contents.map (·.val) := by
    simp only [portRow, flat]
  have seenQ : ∀ {kept : Kept} (l : List Seen), SwitchArm.headers kept = 0 → behind kept l = l := fun l none' => by
    rw [behind, none']; rfl
  have headersR : SwitchArm.headers (localPort fix.sent x slot.val index.val s) = 0 := by
    rw [headers_erase queues, bareHigh]; rfl
  have named : Named x (q.queue.contents.map (·.val)) := by simpa only [flat] using F.named
  have order' : InOrder (localPort fix.sent x slot.val index.val s)
      (seenIn x (q.queue.contents.map (·.val))) := by
    have := F.lines.order; rwa [seenQ _ headersR, flat] at this
  have clock := F.clock
  rw [flat] at clock
  -- The state so far, and the records.
  have order1 := T.order
  have orders1 := T.orders
  obtain ⟨states, bytes, orders, rfl⟩ := T.frame
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
  have same' : decidesAt index.val (localPort fix.sent x slot.val index.val s) (erase q) b
      (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a =
      QueueRole.decision q.drop_mark q.queue_capacity_packets count b e.descriptor x.image.seed a (UScalar.cast .U64 index) := by
    rw [seenIn_length, List.length_map, ← T.size]
    unfold decidesAt QueueRole.decision
    rw [netR, slot_back]; rfl
  have gauged := T.gauged
  rw [owner, ← same', port_tag] at gauged
  obtain ⟨alike, plans, agrees⟩ := gauge_keeps gauged
  have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
  rcases upd : o.update with ⟨plan, crossing⟩
  rw [upd] at crossed run gauged plans
  have low : o.choice ≠ some .Trim := fun is => by
    have := agrees _ is
    cases d : decidesAt index.val (localPort fix.sent x slot.val index.val s) (erase q) b
      (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a with
    | none => rw [d] at this; cases this
    | some act => rw [d] at this; cases act <;> cases this
  replace record := admission_decided low record
  have log2 := (recorded_row crossed).trans traced
  clear crossed traced
  obtain ⟨⟨_, _, _, _, _, _, rfl⟩, still⟩ := log2
  obtain ⟨ps, log3, inv, table, lengths⟩ := decided (by exact real.store) record
  replace lengths : saved ps = saved x.packets := lengths
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log3
  have fits' : slot.val < x.switch_states.val.length := (List.getElem?_eq_some_iff.mp read).1
  have read' : states.val[slot.val]? = some s' := by rw [statesT]; exact List.getElem?_set_self fits'
  obtain ⟨queue1, arrived1, dropped1, shape⟩ := T.state
  have physical : s'.physical_switch = s.physical_switch := by rw [shape]
  have departed : s'.departed_packets = s.departed_packets := by rw [shape]
  have cursor : s'.next_origin_seq = s.next_origin_seq := by rw [shape]
  have fitsB : slot.val < x.switch_queue_bytes.val.length := (List.getElem?_eq_some_iff.mp T.bytes).1
  have bytesN : bytes.val[slot.val]? = some v' := by rw [bytesT]; exact List.getElem?_set_self fitsB
  have bytesO : ∀ i, i ≠ slot.val → bytes.val[i]? = x.switch_queue_bytes.val[i]? := fun i ne => by
    rw [bytesT]; exact List.getElem?_set_ne (Ne.symm ne)
  obtain ⟨queue0, pending0, shapeM⟩ := T.waiting
  have lined := F.lines.classes _ p queues control
  rw [flat, orderR, netR] at lined
  have flowT : flowOf x.image e.descriptor.flow = some f := T.flow
  have arrived := T.arrived
  have ranks := T.ranks
  simp only [hold, Bool.false_eq_true, ite_false] at arrived ranks order1
  obtain ⟨rfl, drops, token, pends, contents⟩ := arrived
  subst ranks
  have silent : plan = none := by
    cases plan with
    | none => rfl
    | some g =>
      have staysE : stays o.choice = false := T.kept.symm.trans hold
      rcases (plans g rfl).1 with is | is <;> rw [is] at staysE <;> cases staysE
  subst silent
  rw [token] at run
  have size : s'.queues.val.length = s.queues.val.length := by simp [T.queues]
  have positive : 0 < s'.queues.val.length :=
    size.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp portRead).1
  have head : s'.queues.val[0]? = some s'.queues.val[0] := List.getElem?_eq_getElem positive
  obtain ⟨removed, states3, queues3, ps', sp, rfl, wrote3, one3, same3, others3, inv', step, keeps, lengths'⟩ :=
    drop_head (by exact inv) (by exact read') head
      (fun hp => ⟨size.trans (F.solo hp), (SwitchArm.lone (F.solo hp) portRead).1⟩) drop
  have edit : HeadEdit s' queues3 e.descriptor.id.val := ⟨_, _, head, one3, same3, others3⟩
  replace wrote3 : states3.val = states.val.set slot.val { s' with queues := queues3 } := wrote3
  have read3 : states3.val[slot.val]? = some { s' with queues := queues3 } := by
    rw [wrote3]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp read').1
  obtain ⟨last, states2, emit, yEq, wrote⟩ := published_wake (by exact read3) run
  replace emit : scalar.pfc.egress.Suffix.emit (.Wake none) a s'.next_origin_seq before = ok (.Ok (), last, out) := emit
  have busyQ : q'.in_service = q.in_service := by rw [shapeM]
  have pfcQ : q'.pfc = withPfc q.pfc p' := by rw [shapeM]
  have policyQ : q'.drop_mark = q.drop_mark := by rw [shapeM]
  have egressQ : q'.egress_link = q.egress_link := by rw [shapeM]
  have schedQ : q'.scheduler = q.scheduler := by rw [shapeM]
  have recordsQ : recordsOf q'.pfc = recordsOf q.pfc := by rw [pfcQ]; exact (withPfc_int which p').2
  have optionsQ : optionsOf q'.pfc = optionsOf q.pfc := by rw [pfcQ]; exact optionsOf_withPfc which p'
  have flat' : waitingPackets q' = q'.queue.contents := by rw [waitingPackets, pfcQ, high_withPfc which, bareHigh]; rfl
  have tuned : tuningOf q' = tuningOf q := tuningOf_withPfc which p' policyQ pfcQ
  have isSomeQ : q'.pfc.isSome = q.pfc.isSome := by
    rw [pfcQ]; rcases k : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | (rw [k] at which; cases which)
  have statesY : y.switch_states.val =
      x.switch_states.val.set slot.val { s' with queues := queues3, next_origin_seq := last } := by
    rw [yEq]; change states2.val = _; rw [wrote]; change states3.val.set _ _ = _
    rw [wrote3, List.set_set, statesT, List.set_set]
  have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
  have ordersY : y.switch_pfc_orders = orders := by rw [yEq]
  have bit : o.mark = false := by
    have staysE : stays o.choice = false := T.kept.symm.trans hold
    rw [T.mark]
    cases h : o.choice with
    | none => rfl
    | some c => cases c <;> rw [h] at staysE <;> first | rfl | cases staysE
  rw [bit] at table
  have unmarked : StoreProof.specOf StoreProof.storeView ps = packets x := table.trans (marking_false _ _)
  have named' : e.descriptor.id.val = a.payload.val := congrArg UScalar.val F.before.id
  have M := moved_ports_at (bits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
    (by rw [ordersY]; exact fun i ne j => orders1 i j (fun h => ne h.1))
    (edit.links.trans (same_links portRead T.queues egressQ)) real.single
    (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
    (by rw [yEq]) (drop_paths keeps rfl rfl (by rw [yEq]) (by rw [yEq]) (by rw [yEq]) unmarked)
    ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
  obtain ⟨recordsN, optionsN⟩ := side_same portRead T.queues recordsQ optionsQ
  have heldY (n : NodeDescriptor) (k : Nat) : HostArm.held y n k = HostArm.held x n k ∨
      HostArm.At n .switch slot.val ∧ k = e.descriptor.id.val := by
    refine or_iff_not_imp_right.mpr fun away => ?_
    refine HostArm.held_switch read statesY (by rw [yEq]) (fun sw at' => ?_) (fun sw at' => ?_)
    · exact (congrArg SideRecords.hops (edit.others k (fun eq => away ⟨⟨sw, at'⟩, eq⟩))).trans
        (congrArg (recordIn · k) recordsN)
    · exact (congrArg SideRecords.sack (edit.others k (fun eq => away ⟨⟨sw, at'⟩, eq⟩))).trans
        (congrArg (replyIn · k) optionsN)
  have contentsN : waitingPackets q' = waitingPackets q := by rw [flat', flat, contents]
  let u := { s' with next_origin_seq := last }
  have sameQueue : (row fix.sent bytes orders x.image slot.val u).queue =
      (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue := by
    simp only [Row.queue, row, u, T.queues, List.map_set]
    have at' := port_read (bits := fix.sent) (slot := slot.val) (net := x.image)
      (orders := orders) (bytes := bytes) portRead
    have same : portRow fix.sent slot.val q' = portRow fix.sent slot.val q := by
      simp only [portRow, busyQ, contentsN, pends]
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at'
    simp only [row] at eq
    rw [same, ← eq, List.set_getElem_self]
  have new := M.new
  rw [bytesY, ordersY] at new
  have rowN := HeadEdit.row_eq (bits := fix.sent) (slot := slot.val) (net := x.image)
    (orders := orders) (bytes := bytes)
    (s := u) (qs := queues3) (id := e.descriptor.id.val) ⟨_, _, head, one3, same3, others3⟩
    (by rw [named', sameQueue]; exact fun mem => F.before.absent (List.mem_append_left _ mem))
  have shown : row fix.sent bytes orders x.image slot.val { s' with queues := queues3, next_origin_seq := last } =
      row fix.sent bytes orders x.image slot.val u := rowN
  rw [shown] at new
  have table' : packets y = StoreProof.specOf StoreProof.storeView ps' := by rw [yEq]
  have step' : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y) := by
    rw [table', ← F.before.id, ← marking_false (packets x) a.payload.val]
    rw [← F.before.id] at table
    rw [← F.before.id]
    exact (congrArg (StoreSpec.drop · e.descriptor.id.val false) table.symm).trans step
  obtain ⟨batch, count'⟩ := wake_batch F.before.phase (by simp [empty]) (by simp) emit
  rw [cursor] at batch count'
  have vEq : v' = v := alloc.vec.Vec.ext _ _ (by
    rw [T.byte']
    obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp T.byte
    rw [← eq, List.set_getElem_self])
  let rest1 : Kept := { (localPort fix.sent x slot.val index.val s) with
    queues := [erase q'], arrived := s'.arrived_packets, dropped := s'.dropped_packets }
  have headersN : SwitchArm.headers rest1 = 0 := by
    rw [headers_erase (kept := rest1) (q := q') rfl, pfcQ, high_withPfc which, bareHigh]; rfl
  have picked : atPort (row fix.sent bytes orders x.image slot.val u) index.val = rest1 := by
    have order1 : orderAt orders slot.val index.val = orderAt x.switch_pfc_orders slot.val index.val := order1
    rw [order_put (orders := x.switch_pfc_orders) (next_port (u := u) portRead T.queues) order1,
      dropped_port (u := u) (bytes := x.switch_queue_bytes) (bytes' := bytes) portRead T.queues physical (by rw [bytesN, vEq, T.bytes]) recordsQ optionsN contentsN,
      ← orderR]
  have installed := row_replace_at (orders := x.switch_pfc_orders) (bytes := x.switch_queue_bytes) portRead (u := u) T.queues physical optionsN
    (fun j ne => orders1 slot.val j (fun h => ne h.2.symm))
    (.inl (by rw [bytesN, vEq, T.bytes])) picked
  refine ⟨_, {
      rest := rest1, wake := q.tx_ready_pending, place := none, seen := none, mark := false, rows := [] }, s.next_origin_seq,
    { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
      whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => (congrArg UScalar.val F.before.id : e.descriptor.id.val = _) ▸ heldY n p
      store := by rw [yEq]; exact inv'
      start := rfl
      ports := landing_ports (bytes := x.switch_queue_bytes) (u := u) (q' := q') T.queues busyQ pends (by rw [contentsN]; rfl)
      departed := congrArg UScalar.val departed
      cursor := by change last.val = _; rw [count']; rfl
      bounded := ⟨last, rfl⟩, rest := installed, picked := picked, batch := ⟨last, batch⟩
      within := fun j eq => (by cases eq)
      marking := fun is => (by cases is)
      cutting := fun short => absurd rfl short
      saves := fun short => absurd rfl short
      lengths := fun p _ stays => by
        have := lengths' p (by rw [yEq] at stays; exact stays)
        rw [yEq]
        exact this.trans (congrFun lengths p)
      names := fun c mem => (by cases mem)
      waits := fun is => (by cases is)
      joins := fun is => (by cases is)
      ends := fun _ => ⟨_, step', rfl⟩
      other := fun p ne _ => drop_other step' ne
      sends := fun c mem => (by cases mem)
      alone := fun c mem => (by cases mem)
      good := port.after queues rfl which pfcQ policyQ egressQ (fun is => ⟨is, fun k => schedQ.trans k⟩) alike
      clock := ?_
      behind := fun wfq is => F.behind wfq ((wfqOf_one queues).mpr (schedQ ▸ (wfqOf_one (kept := rest1) (q := q') rfl).mp is))
      lines := ⟨fun r control' eq is => ?_, ?_, fun r eq => ?_⟩
      noted := noted goes rfl record still (by rw [yEq]; rfl) (by rw [hold]; rfl) bit
      wires := by
        simp only [HostArm.wiresOf, rest1, queues, List.map_cons, List.map_nil, tuningOf_erase, tuned]
        simp only [erase, egressQ, unrecorded_isSome, isSomeQ] }, ?_⟩
  · simp only [Landing.queue, Landing.waiting, portRow, flat]
    have which : ∀ wfq, wfqOf rest1 = some wfq →
        wfqOf (localPort fix.sent x slot.val index.val s) = some wfq :=
      fun wfq is => (wfqOf_one queues).mpr (schedQ ▸ (wfqOf_one (kept := rest1) (q := q') rfl).mp is)
    exact ⟨clock.named, fun w is => clock.valid w (which w is), fun w is => clock.tagged w (which w is),
      fun w is => clock.counted w (which w is)⟩
  · simp only [Landing.waiting, queueR]
    have : last.val = s.next_origin_seq.val := by simpa using count'
    simp only [rest1, netR, orderR]
    change Lined x.image (orderAt x.switch_pfc_orders slot.val index.val) last.val _
    rw [this]; exact lined
  · simp only [Landing.waiting]
    rw [seenQ _ headersN]
    have := F.lines.order
    rw [seenQ _ headersR] at this
    exact this.leave (.refl _) (.of (by simp [rest1, queues, erase, schedQ]) _)
  · obtain rfl := List.singleton_inj.mp eq
    rw [show (erase q').pfc = unrecorded q'.pfc from rfl, compatible_unrecorded, pfcQ]
    exact compatible_withPfc mix which p'
  · have queueE : { erase q with pfc := withPfc (erase q).pfc p' } = erase q' := by
      rw [shapeM]; simp only [erase, unrecorded_withPfc]
    have staysE : stays o.choice = false := T.kept.symm.trans hold
    rw [show q.egress_link = (erase q).egress_link from rfl] at gauged
    simp only [meteredArrivalAt, flat, queues, byteR, control, amount, arrivedR, T.counted,
      netR, flowT, T.classed, gauged, staysE, Bool.false_eq_true, ite_false,
      droppedR, drops, Option.map_some, queueE, rest1, Landing.bring]

end DispatchProof.SwitchArrive
