import Proof.Dispatch.SwitchMetered

/-! # The shipped arrival at a PFC port does what `meteredArrival` says -/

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

set_option maxHeartbeats 3200000 in
/-- The packet joins the queue, and the port may send a pause frame. -/
theorem metered_kept
    (controls : Controls image x.image course fits) (classes : Classed x.image)
    (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (port : Metered HPCC image x.image R.rest)
    (home : Homed x.image a.target R.rest) (suited : Suited image TRIM a.target.val R.rest)
    (goes : (factsOf e.descriptor).travels)
    {slot zero : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (first : zero.val = 0) (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    {w z2 z3 : Rust} {s' : RustTime.image.SwitchState} {mid q' : RustTime.image.SwitchQueueState} {p p' : RustTime.image.PfcQueueState}
    {f : RustTime.image.FlowDescriptor} {lane : Usize} {o : scalar.pfc.egress.Admission} {place : scalar.queue.Place}
    {rate b b' count : U64} {v v' : alloc.vec.Vec U64} (which : pfcOf q.pfc = some p)
    (T : Weighed (HostArm.pathsOf fix.chosen e.descriptor.id) x w node a e.descriptor slot.val s s' q mid q' p p' f lane o place rate b b' count v v')
    {full : Bool} {w1 : Rust}
    (crossed : scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink w o.update.2 = ok (full, w1))
    (traced : Traced w1 z2) (record : scalar.switch.TransitionState.record_admission TRIM z2 node.id a e.descriptor o = ok (.Ok (), z3))
    (hold : o.kept = true)
    (run : scalar.switch.TransitionState.publish_switch_children z3 slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (Metered HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (meteredArrival (HostArm.pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted] at F member ⊢
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans F.old)
  have busyR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).busy =
      q.in_service.map (·.val) := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have wakeR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).wake =
      q.tx_ready_pending := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have mix : SwitchArm.Compatible q.pfc := (compatible_unrecorded _).mp (F.lines.controls _ queues)
  obtain ⟨_, departs, _⟩ := suited _ queues
  obtain ⟨_, ⟨p0, which0⟩, _, fifo⟩ := port.1 _ queues
  have control : pfcOf (erase q).pfc = some p := (pfcOf_unrecorded _).trans which
  -- A port with PFC does not trim, so its high FIFO is empty.
  have bareHigh : high q.pfc = [] := high_pause mix which
  have flat : waitingPackets q = q.queue.contents := by rw [waitingPackets, bareHigh]; rfl
  have queueR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue =
      q.queue.contents.map (·.val) := by rw [← flat]; simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have seenQ : ∀ {kept : Kept} (l : List Seen), SwitchArm.headers kept = 0 → behind kept l = l := fun l none' => by
    rw [behind, none']; rfl
  have headersR : SwitchArm.headers (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest = 0 := by
    rw [headers_erase queues, bareHigh]; rfl
  have named : Named x (q.queue.contents.map (·.val)) := queueR ▸ named_left F.named
  have order' : InOrder (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest
      (seenIn x (q.queue.contents.map (·.val))) := by
    have := F.lines.order; rwa [seenQ _ headersR, queueR] at this
  have clock := F.clock
  rw [Row.wire, Row.committed_one _ (switch_layout real ordinary F.old), queueR, busyR] at clock
  -- The state so far, and the records.
  have order1 := T.order
  have orders1 := T.orders
  obtain ⟨states, bytes, orders, rfl⟩ := T.frame
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
  have same' : decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
      (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a =
      QueueRole.decision q.drop_mark q.queue_capacity_packets count b e.descriptor x.image.seed a 0#u64 := by
    rw [seenIn_length, List.length_map, ← T.size]; rfl
  have gauged := T.gauged
  rw [owner, ← same'] at gauged
  obtain ⟨alike, plans, agrees⟩ := gauge_keeps gauged
  have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
  rcases upd : o.update with ⟨plan, crossing⟩
  rw [upd] at crossed run gauged plans
  have low : o.choice ≠ some .Trim := fun is => by
    have := agrees _ is
    cases d : decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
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
  have byteR : (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.bytes =
      some v := T.bytes
  have orderR : (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.order =
      orderAt x.switch_pfc_orders slot.val := rfl
  obtain ⟨queue0, pending0, shapeM⟩ := T.waiting
  have lined := F.lines.classes _ p queues control
  rw [queueR] at lined
  have flowT : flowOf x.image e.descriptor.flow = some f := T.flow
  have arrived := T.arrived
  have ranks := T.ranks
  simp only [hold, ite_true] at arrived ranks order1
  obtain ⟨charge, takes, drops, contents, token, pends⟩ := arrived
  rw [token] at run
  have P := published (by exact read') (by exact inv) run
  obtain ⟨mid1, cursor1, last, states2, ps2, batch1, emit, free, yEq, inv2, tableY, lengths2, wrote⟩ := P
  -- The rank and the place, with the old link control.
  have ranks0 := rank_control q.pfc ranks
  obtain ⟨i, places, within, waits, ⟨scheduler, queue, shapeQ⟩, clocks, after⟩ :=
    place_joins (mid := { mid with pfc := q.pfc }) (q' := { q' with pfc := q.pfc }) real.store queues named order' f
    (fun wfq kind => by
      have which : wfqOf (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest =
          some wfq := by simp only [wfqOf, queues, erase, kind]
      refine ⟨clock.valid wfq which, fun id mem => ?_⟩
      have ids := descriptors_seen named
      obtain ⟨d, inside, eq⟩ : ∃ d ∈ descriptors (seenIn x (q.queue.contents.map (·.val))), d.id.val = id.val := by
        have : id.val ∈ (descriptors (seenIn x (q.queue.contents.map (·.val)))).map (fun d => d.id.val) := by
          rw [ids]; exact List.mem_map_of_mem mem
        exact List.mem_map.mp this
      rw [← eq]
      exact clock.tagged wfq which d (by
        simp only [descriptors, List.filterMap_append]; exact List.mem_append_left _ inside))
    T.short T.placed ⟨queue0, pending0, by rw [shapeM]⟩ (by rw [show ({ mid with pfc := q.pfc } : RustTime.image.SwitchQueueState).queue = mid.queue from rfl, contents, F.id]) ranks0
  have waits : q'.queue.contents = q.queue.contents.insertIdx i e.descriptor.id := waits
  have fields : q'.in_service = mid.in_service ∧ q'.drop_mark = mid.drop_mark ∧ q'.pfc = mid.pfc ∧
      q'.tx_ready_pending = mid.tx_ready_pending ∧ q'.egress_link = mid.egress_link := by
    obtain ⟨scheduler, queue, shape⟩ := rank_rest ranks
    rw [shape]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨busyQ, policyQ, pfcQ, wakeQ, egressQ⟩ := fields
  replace busyQ : q'.in_service = q.in_service := by rw [busyQ, shapeM]
  replace policyQ : q'.drop_mark = q.drop_mark := by rw [policyQ, shapeM]
  replace pfcQ : q'.pfc = withPfc q.pfc p' := by rw [pfcQ, shapeM]
  replace egressQ : q'.egress_link = q.egress_link := by rw [egressQ, shapeM]
  have recordsQ : recordsOf q'.pfc = recordsOf q.pfc := by rw [pfcQ]; exact (withPfc_int which p').2
  have optionsQ : optionsOf q'.pfc = optionsOf q.pfc := by rw [pfcQ]; exact optionsOf_withPfc which p'
  have flat' : waitingPackets q' = q'.queue.contents := by rw [waitingPackets, pfcQ, high_withPfc which, bareHigh]; rfl
  have tuned : tuningOf q' = tuningOf q := tuningOf_withPfc which p' policyQ pfcQ
  have isSomeQ : q'.pfc.isSome = q.pfc.isSome := by
    rw [pfcQ]; rcases k : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | (rw [k] at which; cases which)
  -- The frame.
  have frameE : frameOf x.image plan a s'.next_origin_seq = frameOf x.image plan a s.next_origin_seq := by rw [cursor]
  change Batch a s'.next_origin_seq before ((frameOf x.image plan a s'.next_origin_seq).map (·.1)).toList cursor1 mid1 at batch1
  change ∀ g ∈ frameOf x.image plan a s'.next_origin_seq, _ at free
  change packets y = ControlFrame.joined a (StoreProof.specOf StoreProof.storeView ps)
    (frameOf x.image plan a s'.next_origin_seq) at tableY
  rw [frameE, cursor] at batch1
  rw [frameE] at free tableY
  rw [table] at tableY
  have allowed : ∀ g d, frameOf x.image plan a s.next_origin_seq = some (g, d) →
      Allowed image course fits ⟨a.target.val, .switch, slot.val⟩ a s.next_origin_seq g d := fun g d sent =>
    pauses_allowed controls port.2 queues control member rfl home (fun q is => (plans q is).2) sent
  have free' : ∀ g d, frameOf x.image plan a s.next_origin_seq = some (g, d) → packets x g.event.payload.val = none := by
    intro g d sent
    have := free (g, d) sent
    exact marking_free ((congrFun table _).symm.trans this)
  generalize frameDef : frameOf x.image plan a s.next_origin_seq = frame at batch1 free tableY allowed free'
  obtain ⟨_, count1, sent1⟩ := batch_result batch1
  have few : mid1.val.length ≤ 1 := by
    rw [sent1, empty]; cases frame <;> simp
  have next : beyond frame s.next_origin_seq = some cursor1 := by
    cases frame with
    | none => exact congrArg some (UScalar.eq_of_val_eq (by simpa using count1.symm))
    | some g => exact added (by simpa using count1)
  let w := q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending && openAt p.paused_by_controller lane.val
  obtain ⟨batch2, count2⟩ := wake_batch F.phase few (by intro p; split <;> simp +contextual [eq_comm]) emit
  have tokens : (if (q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending &&
      openAt p.paused_by_controller lane.val) = true then some a.payload else none).isSome = w := by
    simp only [w]; split <;> simp_all
  rw [tokens] at batch2 count2
  have batch := batch_append batch1 batch2
  have statesY : y.switch_states.val = x.switch_states.val.set slot.val { s' with next_origin_seq := last } := by
    rw [yEq]; change states2.val = _; rw [wrote]; change states.val.set _ _ = _; rw [statesT, List.set_set]
  have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
  have ordersY : y.switch_pfc_orders = orders := by rw [yEq]
  have netY : y.image = x.image := by rw [yEq]
  have M := moved_of (sentBits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
    (by rw [ordersY]; exact orders1) (by rw [T.queues]; rfl) real.single ordinary (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
    (by rw [yEq]) (.of (by rw [yEq]) (by rw [yEq])) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
  have heldY : ∀ m k, HostArm.held y m k = HostArm.held x m k := fun m k =>
    HostArm.held_switch read statesY (by rw [yEq])
      (fun _ _ => by simp only [T.queues, lone, List.head?_cons, Option.bind_some, recordsQ])
      (fun _ _ => by simp only [T.queues, lone, List.head?_cons, Option.bind_some, optionsQ])
  have contentsN : q'.queue.contents.map (·.val) = (q.queue.contents.map (·.val)).insertIdx i a.payload.val := by
    rw [waits, List.map_insertIdx, F.id]
  have rowN := row_after (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (bytes' := bytes)
    (orders := x.switch_pfc_orders) (orders' := orders) (net := x.image) (slot := slot.val)
    (t := { s' with next_origin_seq := last }) (control := q'.pfc) lone T.queues rfl busyQ physical departed
  obtain ⟨recordsN, optionsN⟩ := records_join (i := i) (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
    (net := x.image) read lone F.record (by rw [flat, List.length_map]; exact within) recordsQ optionsQ
  rw [flat, ← contentsN] at recordsN optionsN
  rw [flat', recordsN, optionsN] at rowN
  have new := M.new
  rw [bytesY, ordersY, netY, rowN] at new
  have order1 : orderAt orders slot.val = queued (orderAt x.switch_pfc_orders slot.val) lane := order1
  have vEq : v.set 0#usize b' = v' := alloc.vec.Vec.ext _ _ (by simp [T.byte'])
  have bitE := fun (is : marks o.choice = true) => marks_data (marked_by is agrees)
  have own : ∀ g d, frame = some (g, d) → g.event.payload.val ≠ a.payload.val := by
    intro g d sent eq
    have := free' g d sent
    rw [eq, F.stored] at this; cases this
  have atA : packets y a.payload.val = some { e with descriptor :=
      { e.descriptor with ecn_marked := e.descriptor.ecn_marked || marks o.choice } } := by
    rw [tableY, ← T.mark]
    cases frame with
    | none => simp [ControlFrame.joined, marking, F.stored]
    | some g =>
      have ne := own g.1 g.2 rfl
      simp [ControlFrame.joined, StoreSpec.Map.put, marking, F.stored, Ne.symm ne]
  let rest1 : Kept := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
    queues := [erase q'], arrived := s'.arrived_packets, bytes := some v'
    order := queued (orderAt x.switch_pfc_orders slot.val) lane
    records := brought (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.records
      a.payload.val (fix.carried a.payload.val a.target.val).1
    options := brought (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.options
      a.payload.val (fix.carried a.payload.val a.target.val).2 }
  have headersN : SwitchArm.headers rest1 = 0 := by
    rw [headers_erase (kept := rest1) (q := q') rfl, pfcQ, high_withPfc which, bareHigh]; rfl
  have length : i ≤ (q.queue.contents.map (·.val)).length := by rw [List.length_map]; exact within
  have ends : (orderAt x.switch_pfc_orders slot.val).isSome = true →
      i = (seenIn x (q.queue.contents.map (·.val))).length ∧ q'.scheduler = .Fifo := by
    intro is
    have kind : q.scheduler = .Fifo := fifo is
    have kind' : (erase q).scheduler = .Fifo := kind
    simp only [joined, kind', Option.some.injEq, Prod.mk.injEq] at places
    have := congrArg RustTime.image.SwitchQueueState.scheduler places.2
    exact ⟨places.1.symm, this.symm.trans kind⟩
  have cursorE : last.val = s.next_origin_seq.val +
      ((frame.map (·.1)).toList ++ if w then [Host.wake a cursor1] else []).length := by
    rw [List.length_append, ← Nat.add_assoc, ← count1, count2]
    congr 1; split <;> simp_all
  refine ⟨_, {
      rest := rest1, wake := q.tx_ready_pending || w, place := some i
      seen := some (e.sourceTime, { e.descriptor with ecn_marked := false })
      mark := marks o.choice
      rows := (frame.map (·.1)).toList ++ if w then [Host.wake a cursor1] else [] }, s.next_origin_seq,
    { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
      whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => .inl (heldY n p)
      store := by rw [yEq]; exact inv2
      start := rfl
      row := ?_, batch := ⟨last, batch⟩
      within := fun j eq => by cases eq; rw [queueR]; exact length
      marking := fun is => ⟨rfl, (bitE is).1, rfl, by
        rw [departs, show atDeparture (erase q).drop_mark = none from (bitE is).2]; rfl⟩
      cutting := fun short => absurd rfl short
      waits := fun _ => goes
      joins := fun _ => ⟨_, rfl, atA, rfl⟩
      saves := fun short => absurd rfl short
      lengths := fun p _ _ => by rw [yEq]; exact (congrFun lengths2 p).trans (congrFun lengths p)
      names := fun c mem woke => ?_
      ends := fun no => (by cases no)
      other := fun p ne away => ?_
      sends := fun c mem => ?_
      alone := fun c mem d mem' came came' => ?_
      good := ?_
      clock := ?_
      behind := fun wfq which => ?_
      lines := ⟨fun r control eq which => ?_, ?_, fun r eq => ?_⟩
      noted := noted goes rfl record still (by rw [yEq]; rfl) (by rw [hold]; rfl) T.mark
      wires := by
        simp only [HostArm.wiresOf, rest1, queues, List.map_cons, List.map_nil, tuningOf_erase, tuned]
        simp only [erase, egressQ, unrecorded_isSome, isSomeQ] }, ?_⟩
  · rw [tableY]
    cases frame with
    | none => simp [ControlFrame.joined, marking, ne]
    | some g =>
      have ne' : g.1.event.payload.val ≠ p := away g.1 (by simp) (.inl (by
        change EventProof.kind g.1.event.kind = _; rw [(allowed g.1 g.2 rfl).kind]; rfl))
      simp [ControlFrame.joined, StoreSpec.Map.put, marking, ne, Ne.symm ne']
  · rcases List.mem_append.mp mem with ahead | behind'
    · right
      cases frame with
      | none => simp at ahead
      | some g =>
        obtain rfl : c = g.1 := by simpa using ahead
        have ok := allowed g.1 g.2 rfl
        have eq : g.1.event.payload.val = g.2.id.val := congrArg _ ok.packet
        refine ⟨g.2, ok, eq ▸ free' g.1 g.2 rfl, ?_⟩
        rw [tableY]
        simp [ControlFrame.joined, StoreSpec.Map.put, eq]
    · left
      split at behind'
      · obtain rfl := List.mem_singleton.mp behind'; exact ⟨rfl, rfl, rfl, rfl⟩
      · cases behind'
  · rcases List.mem_append.mp mem with ahead | behind'
    · cases frame with
      | none => simp at ahead
      | some g =>
        obtain rfl : c = g.1 := by simpa using ahead
        have one := (allowed g.1 g.2 rfl).kind
        exact absurd (one.symm.trans woke.kind) nofun
    · split at behind'
      · obtain rfl := List.mem_singleton.mp behind'
        rw [queueR]
        exact .inl ((List.mem_insertIdx length).mpr (.inl rfl))
      · cases behind'
  · have joins' : ∀ c ∈ (frame.map (·.1)).toList ++ (if w then [Host.wake a cursor1] else []), Arrives c.wire →
        c ∈ (frame.map (·.1)).toList := by
      intro c mem came
      rcases List.mem_append.mp mem with ahead | behind'
      · exact ahead
      · split at behind'
        · obtain rfl := List.mem_singleton.mp behind'; rcases came with k | k <;> cases k
        · cases behind'
    have one := joins' c mem came
    have two := joins' d mem' came'
    cases frame with
    | none => simp at one
    | some g => simp at one two; rw [one, two]
  · rw [pends] at wakeQ
    simp only [Landing.queue, queueR, contentsN, wakeQ, bytesN, drops, rest1, order1]
    rw [cursorE]
    rfl
  · refine port.after queues rfl which pfcQ policyQ egressQ (fun is => ?_) alike
    have is : (orderAt x.switch_pfc_orders slot.val).isSome = true := by
      simpa [rest1, queued] using is
    exact ⟨is, fun _ => (ends is).2⟩
  · have absent := F.absent
    rw [Row.wire, Row.committed_one _ (switch_layout real ordinary F.old), queueR, busyR] at absent
    have := clock_join (kept' := rest1) (i := i) (stamp := e.sourceTime)
      (d := { e.descriptor with ecn_marked := false }) (packet := e.descriptor) (now := a.key.time_ns) clock
      (seenIn_length _ _) length (by rw [F.id]; exact absent) rfl rfl (by
        rcases clocks with no | ⟨wfq, out, k, k', S⟩
        · refine .inl ?_
          cases which : wfqOf _ with
          | none => rfl
          | some wfq => exact absurd ((wfqOf_one (kept := rest1) (q := q') rfl).mp which) (no wfq)
        · exact .inr ⟨wfq, out, (wfqOf_one queues).mpr k, (wfqOf_one (kept := rest1) (q := q') rfl).mpr k', S⟩)
    rw [F.id] at this
    simp only [Row.wire, Landing.waiting, queueR, busyR, contentsN]
    exact this
  · have k := (wfqOf_one (kept := rest1) (q := q') rfl).mp which
    rcases clocks with no | ⟨_, out, _, k', S⟩
    · exact absurd k (no wfq)
    · have k' : q'.scheduler = .WeightedFairQueue out := k'
      cases k.symm.trans k'; rw [S.time]
  · simp only [Landing.waiting, queueR]
    refine lined_join lined classes flowT T.classed takes rfl rfl rfl (by rw [seenIn_length]; exact length)
      (fun is => (ends is).1) ?_
    change s.next_origin_seq.val ≤ last.val
    rw [cursorE]; exact Nat.le_add_right _ _
  · simp only [Landing.waiting, queueR]
    rw [seenQ _ headersN]
    exact after _ _ _ _ rfl rfl rfl rfl
  · obtain rfl := List.singleton_inj.mp eq
    rw [show (erase q').pfc = unrecorded q'.pfc from rfl, compatible_unrecorded, pfcQ]
    exact compatible_withPfc mix which p'
  · rw [owner] at places
    have queueE : { erase { q' with pfc := q.pfc } with pfc := withPfc (erase q).pfc p' } = erase q' := by
      simp only [erase, pfcQ, unrecorded_withPfc]
    have staysE : stays o.choice = true := T.kept.symm.trans hold
    have gauged' : gauge p a e.descriptor lane (enteredOver x.image (HostArm.pathsOf fix.chosen e.descriptor.id) a.target (erase q).egress_link f e.descriptor.kind)
        (decides (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
          (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a) = some (o.choice, (plan, crossing), p') := gauged
    simp only [meteredArrival, queueR, busyR, wakeR, queues, byteR, control, T.byte,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.arrived =
        s.arrived_packets from rfl, T.counted,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.net = x.image from rfl,
      flowT, T.classed, gauged', staysE, ite_true, places, charge, frameDef, next, vEq, quietB, queueE]
    rfl

set_option maxHeartbeats 800000 in
/-- The port drops the packet. -/
theorem metered_dropped
    (controls : Controls image x.image course fits) (classes : Classed x.image)
    (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (port : Metered HPCC image x.image R.rest)
    (home : Homed x.image a.target R.rest) (suited : Suited image TRIM a.target.val R.rest)
    (goes : (factsOf e.descriptor).travels)
    {slot zero : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (first : zero.val = 0) (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    {w z2 z3 : Rust} {s' : RustTime.image.SwitchState} {mid q' : RustTime.image.SwitchQueueState} {p p' : RustTime.image.PfcQueueState}
    {f : RustTime.image.FlowDescriptor} {lane : Usize} {o : scalar.pfc.egress.Admission} {place : scalar.queue.Place}
    {rate b b' count : U64} {v v' : alloc.vec.Vec U64} (which : pfcOf q.pfc = some p)
    (T : Weighed (HostArm.pathsOf fix.chosen e.descriptor.id) x w node a e.descriptor slot.val s s' q mid q' p p' f lane o place rate b b' count v v')
    {full : Bool} {w1 : Rust}
    (crossed : scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink w o.update.2 = ok (full, w1))
    (traced : Traced w1 z2) (record : scalar.switch.TransitionState.record_admission TRIM z2 node.id a e.descriptor o = ok (.Ok (), z3))
    (hold : o.kept = false) {z4 : Rust}
    (drop : scalar.switch.TransitionState.drop_arrival HPCC SPRAY TRIM z3 slot zero e.descriptor = ok (.Ok (), z4))
    (run : scalar.switch.TransitionState.publish_switch_children z4 slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (Metered HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (meteredArrival (HostArm.pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted] at F member ⊢
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans F.old)
  have busyR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).busy =
      q.in_service.map (·.val) := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have wakeR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).wake =
      q.tx_ready_pending := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have mix : SwitchArm.Compatible q.pfc := (compatible_unrecorded _).mp (F.lines.controls _ queues)
  obtain ⟨_, departs, _⟩ := suited _ queues
  obtain ⟨_, ⟨p0, which0⟩, _, fifo⟩ := port.1 _ queues
  have control : pfcOf (erase q).pfc = some p := (pfcOf_unrecorded _).trans which
  -- A port with PFC does not trim, so its high FIFO is empty.
  have bareHigh : high q.pfc = [] := high_pause mix which
  have flat : waitingPackets q = q.queue.contents := by rw [waitingPackets, bareHigh]; rfl
  have queueR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue =
      q.queue.contents.map (·.val) := by rw [← flat]; simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have seenQ : ∀ {kept : Kept} (l : List Seen), SwitchArm.headers kept = 0 → behind kept l = l := fun l none' => by
    rw [behind, none']; rfl
  have headersR : SwitchArm.headers (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest = 0 := by
    rw [headers_erase queues, bareHigh]; rfl
  have named : Named x (q.queue.contents.map (·.val)) := queueR ▸ named_left F.named
  have order' : InOrder (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest
      (seenIn x (q.queue.contents.map (·.val))) := by
    have := F.lines.order; rwa [seenQ _ headersR, queueR] at this
  have clock := F.clock
  rw [Row.wire, Row.committed_one _ (switch_layout real ordinary F.old), queueR, busyR] at clock
  -- The state so far, and the records.
  have order1 := T.order
  have orders1 := T.orders
  obtain ⟨states, bytes, orders, rfl⟩ := T.frame
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
  have same' : decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
      (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a =
      QueueRole.decision q.drop_mark q.queue_capacity_packets count b e.descriptor x.image.seed a 0#u64 := by
    rw [seenIn_length, List.length_map, ← T.size]; rfl
  have gauged := T.gauged
  rw [owner, ← same'] at gauged
  obtain ⟨alike, plans, agrees⟩ := gauge_keeps gauged
  have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
  rcases upd : o.update with ⟨plan, crossing⟩
  rw [upd] at crossed run gauged plans
  have low : o.choice ≠ some .Trim := fun is => by
    have := agrees _ is
    cases d : decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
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
  have byteR : (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.bytes =
      some v := T.bytes
  have orderR : (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.order =
      orderAt x.switch_pfc_orders slot.val := rfl
  obtain ⟨queue0, pending0, shapeM⟩ := T.waiting
  have lined := F.lines.classes _ p queues control
  rw [queueR] at lined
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
  obtain ⟨linked, states3, queues3, ps', sp, rfl, wrote3, one3, same3, others3, inv', step, keeps, lengths'⟩ :=
    drop_emptied (by exact inv) (by exact read') T.queues first drop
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
  have netY : y.image = x.image := by rw [yEq]
  have bit : o.mark = false := by
    have staysE : stays o.choice = false := T.kept.symm.trans hold
    rw [T.mark]
    cases h : o.choice with
    | none => rfl
    | some c => cases c <;> rw [h] at staysE <;> first | rfl | cases staysE
  rw [bit] at table
  have unmarked : StoreProof.specOf StoreProof.storeView ps = packets x := table.trans (marking_false _ _)
  have M := moved_of (sentBits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
    (by rw [ordersY]; exact orders1) (by change queues3.val.length = 1; rw [one3]; rfl) real.single ordinary (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
    (by rw [yEq]) (drop_paths keeps rfl rfl (by rw [yEq]) (by rw [yEq]) (by rw [yEq]) unmarked) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
  have sidesQ : ∀ k, sides q'.pfc k = sides q.pfc k := fun k => by simp only [sides, recordsQ, optionsQ]
  replace others3 := fun k ne => (others3 k ne).trans (sidesQ k)
  have heldY := held_drop (node := ⟨a.target.val, .switch, slot.val⟩) rfl rfl read lone statesY (by rw [yEq]) one3 others3
  have rowN := row_after (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (bytes' := bytes)
    (orders := x.switch_pfc_orders) (orders' := orders) (net := x.image) (slot := slot.val)
    (t := { s' with queues := queues3, next_origin_seq := last }) (control := linked) lone one3 same3 busyQ physical departed
  obtain ⟨recordsN, optionsN⟩ := records_drop (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
    (net := x.image) (slot := slot.val) lone
    (by rw [flat, F.id, ← queueR]; exact fun mem => F.absent (List.mem_append_left _ mem)) others3
  have contentsN : q'.queue.contents = q.queue.contents := congrArg _ contents
  rw [flat] at recordsN optionsN
  rw [flat', contentsN, recordsN, optionsN] at rowN
  have new := M.new
  rw [bytesY, ordersY, netY, rowN] at new
  have order1 : orderAt orders slot.val = orderAt x.switch_pfc_orders slot.val := order1
  have table' : packets y = StoreProof.specOf StoreProof.storeView ps' := by rw [yEq]
  have step' : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y) := by
    rw [table', ← F.id, ← marking_false (packets x) a.payload.val]
    rw [← F.id] at table
    rw [← F.id]
    exact (congrArg (StoreSpec.drop · e.descriptor.id.val false) table.symm).trans step
  obtain ⟨batch, count'⟩ := wake_batch F.phase (by simp [empty]) (by simp) emit
  rw [cursor] at batch count'
  have vEq : v' = v := alloc.vec.Vec.ext _ _ (by
    rw [T.byte']
    obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp T.byte
    rw [← eq, List.set_getElem_self])
  let rest1 : Kept := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
    queues := [erase q'], arrived := s'.arrived_packets, dropped := s'.dropped_packets }
  have headersN : SwitchArm.headers rest1 = 0 := by
    rw [headers_erase (kept := rest1) (q := q') rfl, pfcQ, high_withPfc which, bareHigh]; rfl
  refine ⟨_, {
      rest := rest1, wake := q.tx_ready_pending, place := none, seen := none, mark := false, rows := [] }, s.next_origin_seq,
    { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
      whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => (congrArg UScalar.val F.id : e.descriptor.id.val = _) ▸ heldY n p
      store := by rw [yEq]; exact inv'
      start := rfl
      row := ?_, batch := ⟨last, batch⟩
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
  · simp only [Landing.queue, queueR, pends, bytesN, vEq, List.length_nil, Nat.add_zero, rest1, order1]
    rw [count']
    rw [byteR]
    rfl
  · simp only [Row.wire, Landing.waiting, queueR, busyR, contents]
    have which : ∀ wfq, wfqOf rest1 = some wfq →
        wfqOf (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest = some wfq :=
      fun wfq is => (wfqOf_one queues).mpr (schedQ ▸ (wfqOf_one (kept := rest1) (q := q') rfl).mp is)
    exact ⟨clock.named, fun w is => clock.valid w (which w is), fun w is => clock.tagged w (which w is),
      fun w is => clock.counted w (which w is)⟩
  · simp only [Landing.waiting, queueR]
    have : last.val = s.next_origin_seq.val := by simpa using count'
    change Lined x.image (orderAt x.switch_pfc_orders slot.val) last.val _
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
    have gauged' : gauge p a e.descriptor lane (enteredOver x.image (HostArm.pathsOf fix.chosen e.descriptor.id) a.target (erase q).egress_link f e.descriptor.kind)
        (decides (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b'
          (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a) = some (o.choice, (none, crossing), p') := gauged
    simp only [meteredArrival, queueR, busyR, wakeR, queues, byteR, control, T.byte,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.arrived =
        s.arrived_packets from rfl, T.counted,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.net = x.image from rfl,
      flowT, T.classed, gauged', staysE, Bool.false_eq_true, ite_false,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.dropped =
        s.dropped_packets from rfl, drops, Option.map_some, queueE, rest1, Landing.bring]

/-- **An arrival at a PFC port does what `meteredArrival` says**, with the pause frame that it
    sends: at FIFO, strict priority, WFQ, DRR and WRR, with tail drop and with the ECN ramp. -/
theorem metered_touched (controls : Controls image x.image course fits) (classes : Classed x.image)
    (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (port : Metered HPCC image x.image R.rest)
    (home : Homed x.image a.target R.rest) (suited : Suited image TRIM a.target.val R.rest)
    (goes : (factsOf e.descriptor).travels)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a e.descriptor before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (Metered HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (meteredArrival (HostArm.pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  obtain ⟨slot, zero, s, q, slotted, first, read, lone, credit, look, _, steps⟩ := arrival_steps real.whole (real.one ordinary) run
  have old := F.old
  rw [← slotted] at old
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans old)
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have mix : SwitchArm.Compatible q.pfc := (compatible_unrecorded _).mp (F.lines.controls _ queues)
  obtain ⟨adm, ⟨p, which⟩, known, _⟩ := port.1 _ queues
  have adm : QueueRole.Admitted q.drop_mark := adm
  replace which : pfcOf q.pfc = some p := (pfcOf_unrecorded _).symm.trans which
  replace known : Telemetric HPCC q.pfc := telemetric_unrecorded.mp known
  have plain : trimOf q.pfc = none := by
    cases k : trimOf q.pfc with
    | none => rfl
    | some port =>
      rcases c : q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> rw [c] at k mix which <;> try cases k
      · cases which
      · exact absurd ((mix nofun).1.symm.trans which) nofun
  rw [credit_read known, watched_free which] at look
  obtain ⟨o, w, full, w1, z2, z3, decide', crossed, traced, record, goesOn, ends'⟩ := steps (same look).symm
  obtain ⟨s', mid, q', p', f, lane, place, rate, b, b', count, v, v', T⟩ := weighed_at read lone first which known adm plain (F.ways goes) decide'
  cases hold : o.kept with
  | true =>
    exact metered_kept controls classes real ordinary empty owner member F port home suited goes slotted first read lone which T crossed traced record hold
      (goesOn hold)
  | false =>
    obtain ⟨z4, drop, run⟩ := ends' hold
    exact metered_dropped controls classes real ordinary empty owner member F port home suited goes slotted first read lone which T crossed traced record hold
      drop run

end DispatchProof.SwitchArrive
