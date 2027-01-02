import Proof.Dispatch.MeteredWrite

/-! # Admission at the selected PFC port -/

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
theorem metered_kept_at
    (controls : Controls image x.image course fits) (classes : Classed x.image)
    (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    {slot index : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (read : x.switch_states.val[slot.val]? = some s)
    (portRead : s.queues.val[index.val]? = some q)
    (F : FacingAt HPCC fix x a slot.val index.val s q e)
    (port : Metered HPCC image x.image (localPort fix.sent x slot.val index.val s))
    (home : Homed x.image a.target (localPort fix.sent x slot.val index.val s))
    (suited : Admitting image TRIM a.target.val (localPort fix.sent x slot.val index.val s))
    (goes : (factsOf e.descriptor).travels)
    {w z2 z3 : Rust} {s' : RustTime.image.SwitchState} {mid q' : RustTime.image.SwitchQueueState} {p p' : RustTime.image.PfcQueueState}
    {f : RustTime.image.FlowDescriptor} {lane : Usize} {o : scalar.pfc.egress.Admission} {place : scalar.queue.Place}
    {rate b b' count : U64} {v v' : alloc.vec.Vec U64} (which : pfcOf q.pfc = some p)
    (T : Weighed (HostArm.pathsOf fix.chosen e.descriptor.id) x w node a e.descriptor slot.val index s s' q mid q' p p' f lane o place rate b b' count v v')
    {full : Bool} {w1 : Rust}
    (crossed : scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink w o.update.2 = ok (full, w1))
    (traced : Traced w1 z2) (record : scalar.switch.TransitionState.record_admission TRIM z2 node.id a e.descriptor o = ok (.Ok (), z3))
    (hold : o.kept = true)
    (run : scalar.switch.TransitionState.publish_switch_children z3 slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out)) :
    ∃ N l seq, TouchedAt image course fits fix.sent (Metered HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a
        (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s)
        N index.val (portRow fix.sent slot.val q) e l seq before out ∧
      (meteredArrivalAt index.val (s.queues.val.map erase) (HostArm.pathsOf fix.chosen)
        (localPort fix.sent x slot.val index.val s) q.tx_ready_pending (q.in_service.map (·.val)).isNone
        (seenIn x ((waitingPackets q).map (·.val))) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted] at member ⊢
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
  simp only [hold, ite_true] at arrived ranks order1
  obtain ⟨charge, takes, drops, contents, token, pends⟩ := arrived
  rw [token] at run
  -- The rank and the place, with the old link control.
  have ranks0 := rank_control q.pfc ranks
  obtain ⟨i, places, within, waits, ⟨scheduler, queue, shapeQ⟩, clocks, after⟩ :=
    place_joins (mid := { mid with pfc := q.pfc }) (q' := { q' with pfc := q.pfc }) real.store queues named order' f
    (fun wfq kind => by
      have which : wfqOf (localPort fix.sent x slot.val index.val s) =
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
    T.short T.placed ⟨queue0, pending0, by rw [shapeM]⟩ (by rw [show ({ mid with pfc := q.pfc } : RustTime.image.SwitchQueueState).queue = mid.queue from rfl, contents, F.before.id]) ranks0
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
  -- The frame, if another port does not already speak for this link.
  obtain ⟨P, sent⟩ := published_selected (by exact read') (by exact inv) run
  rw [publish_kept T.queues pfcQ] at P sent
  obtain ⟨mid1, cursor1, last, states2, ps2, batch1, emit, free, yEq, inv2, tableY, lengths2, wrote⟩ := P
  let selected := meteredPlan (s.queues.val.map erase) index.val (erase q) p' plan
  have frameE : frameOf x.image selected a s'.next_origin_seq = frameOf x.image selected a s.next_origin_seq := by rw [cursor]
  change Batch a s'.next_origin_seq before ((frameOf x.image selected a s'.next_origin_seq).map (·.1)).toList cursor1 mid1 at batch1
  change ∀ g ∈ frameOf x.image selected a s'.next_origin_seq, _ at free
  change packets y = ControlFrame.joined a (StoreProof.specOf StoreProof.storeView ps)
    (frameOf x.image selected a s'.next_origin_seq) at tableY
  rw [frameE, cursor] at batch1
  change (frameOf x.image selected a s'.next_origin_seq).isSome = selected.isSome at sent
  rw [frameE] at free tableY sent
  rw [table] at tableY
  have allowed : ∀ g d, frameOf x.image selected a s.next_origin_seq = some (g, d) →
      Allowed image course fits ⟨a.target.val, .switch, slot.val⟩ a s.next_origin_seq g d := fun g d sent =>
    pauses_allowed controls port.2 queues control member rfl home (fun q is => (plans q (kept_plan is)).2) sent
  have free' : ∀ g d, frameOf x.image selected a s.next_origin_seq = some (g, d) → packets x g.event.payload.val = none := by
    intro g d sent
    have := free (g, d) sent
    exact marking_free ((congrFun table _).symm.trans this)
  generalize frameDef : frameOf x.image selected a s.next_origin_seq = frame at batch1 free tableY allowed free' sent
  obtain ⟨_, count1, sent1⟩ := batch_result batch1
  have few : mid1.val.length ≤ 1 := by
    rw [sent1, empty]; cases frame <;> simp
  have next : beyond selected frame s.next_origin_seq = some cursor1 := by
    unfold beyond
    rw [ite_eq_left sent]
    cases frame with
    | none => exact congrArg some (UScalar.eq_of_val_eq (by simpa using count1.symm))
    | some g => exact added (by simpa using count1)
  let w := q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending && openAt p.paused_by_controller lane.val
  obtain ⟨batch2, count2⟩ := wake_batch F.before.phase few (by intro p; split <;> simp +contextual [eq_comm]) emit
  have tokens : (if (q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending &&
      openAt p.paused_by_controller lane.val) = true then some a.payload else none).isSome = w := by
    simp only [w]; split <;> simp_all
  rw [tokens] at batch2 count2
  have batch := batch_append batch1 batch2
  have statesY : y.switch_states.val = x.switch_states.val.set slot.val { s' with next_origin_seq := last } := by
    rw [yEq]; change states2.val = _; rw [wrote]; change states.val.set _ _ = _; rw [statesT, List.set_set]
  have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
  have ordersY : y.switch_pfc_orders = orders := by rw [yEq]
  have M := moved_ports_at (bits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
    (by rw [ordersY]; exact fun i ne j => orders1 i j (fun h => ne h.1))
    (same_links portRead T.queues egressQ) real.single (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
    (by rw [yEq]) (.of (by rw [yEq]) (by rw [yEq])) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
  obtain ⟨recordsN, optionsN⟩ := side_same portRead T.queues recordsQ optionsQ
  have heldY : ∀ m k, HostArm.held y m k = HostArm.held x m k := fun m k =>
    HostArm.held_switch read statesY (by rw [yEq])
      (fun _ _ => congrArg (recordIn · k) recordsN) (fun _ _ => congrArg (replyIn · k) optionsN)
  have contentsN : q'.queue.contents.map (·.val) = (q.queue.contents.map (·.val)).insertIdx i a.payload.val := by
    rw [waits, List.map_insertIdx, F.before.id]
  have new := M.new
  rw [bytesY, ordersY] at new
  have order1 : orderAt orders slot.val index.val = queued (orderAt x.switch_pfc_orders slot.val index.val) lane := order1
  have bitE := fun (is : marks o.choice = true) => marks_at (marked_by is agrees)
  have own : ∀ g d, frame = some (g, d) → g.event.payload.val ≠ a.payload.val := by
    intro g d sent eq
    have := free' g d sent
    rw [eq, F.before.stored] at this; cases this
  have atA : packets y a.payload.val = some { e with descriptor :=
      { e.descriptor with ecn_marked := e.descriptor.ecn_marked || marks o.choice } } := by
    rw [tableY, ← T.mark]
    cases frame with
    | none => simp [ControlFrame.joined, marking, F.before.stored]
    | some g =>
      have ne := own g.1 g.2 rfl
      simp [ControlFrame.joined, StoreSpec.Map.put, marking, F.before.stored, Ne.symm ne]
  let rest1 : Kept := { (localPort fix.sent x slot.val index.val s) with
    queues := [erase q'], arrived := s'.arrived_packets, bytes := some (localBytes.set 0#usize b')
    order := queued (orderAt x.switch_pfc_orders slot.val index.val) lane
    records := brought (localPort fix.sent x slot.val index.val s).records
      a.payload.val (fix.carried a.payload.val a.target.val).1
    options := brought (localPort fix.sent x slot.val index.val s).options
      a.payload.val (fix.carried a.payload.val a.target.val).2 }
  have headersN : SwitchArm.headers rest1 = 0 := by
    rw [headers_erase (kept := rest1) (q := q') rfl, pfcQ, high_withPfc which, bareHigh]; rfl
  have length : i ≤ (q.queue.contents.map (·.val)).length := by rw [List.length_map]; exact within
  have ends : (orderAt x.switch_pfc_orders slot.val index.val).isSome = true →
      i = (seenIn x (q.queue.contents.map (·.val))).length ∧ q'.scheduler = .Fifo := by
    intro is
    have kind : q.scheduler = .Fifo := fifo (by rw [orderR]; exact is)
    have kind' : (erase q).scheduler = .Fifo := kind
    simp only [joined, kind', Option.some.injEq, Prod.mk.injEq] at places
    have := congrArg RustTime.image.SwitchQueueState.scheduler places.2
    exact ⟨places.1.symm, this.symm.trans kind⟩
  have cursorE : last.val = s.next_origin_seq.val +
      ((frame.map (·.1)).toList ++ if w then [Host.wake a cursor1] else []).length := by
    rw [List.length_append, ← Nat.add_assoc, ← count1, count2]
    congr 1; split <;> simp_all
  let u := { s' with next_origin_seq := last }
  have contents' : (waitingPackets q').map (·.val) =
      ((waitingPackets q).map (·.val)).insertIdx i a.payload.val := by rw [flat', flat]; exact contentsN
  have picked : atPort (row fix.sent bytes orders x.image slot.val u) index.val = rest1 := by
    have byte : counter u index.val bytes.val[slot.val]? = some (localBytes.set 0#usize b') := by
      rw [bytesN]
      exact counter_update portRead (by simp [u, T.queues]) T.byte T.byte' oldBytes
    rw [order_put (orders := x.switch_pfc_orders) (next_port (u := u) portRead T.queues) order1,
      joined_port (u := u) (bytes := x.switch_queue_bytes) (a := a) portRead T.queues physical drops byte recordsQ optionsN
        (by rw [flat]; exact length) contents' F.record]
  have installed := row_replace_at (orders := x.switch_pfc_orders) (bytes := x.switch_queue_bytes) portRead (u := u) T.queues physical optionsN
    (fun j ne => orders1 slot.val j (fun h => ne h.2.symm))
    (.inr ⟨_, _, _, _, T.bytes, bytesN, T.byte, T.byte'⟩) picked
  rw [pends] at wakeQ
  refine ⟨_, {
      rest := rest1, wake := q.tx_ready_pending || w, place := some i
      seen := some (e.sourceTime, { e.descriptor with ecn_marked := false })
      mark := marks o.choice
      rows := (frame.map (·.1)).toList ++ if w then [Host.wake a cursor1] else [] }, s.next_origin_seq,
    { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
      whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => .inl (heldY n p)
      store := by rw [yEq]; exact inv2
      start := rfl
      ports := landing_ports (bytes := x.switch_queue_bytes) (u := u) (q' := q') T.queues busyQ wakeQ contents'
      departed := congrArg UScalar.val departed
      cursor := cursorE, bounded := ⟨last, rfl⟩, rest := installed, picked := picked
      batch := ⟨last, batch⟩
      within := fun j eq => by cases eq; rw [queueR]; exact length
      marking := fun is => ⟨rfl, (bitE is).1, rfl, departs (bitE is).2⟩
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
  · refine port.after queues rfl which pfcQ policyQ egressQ (fun is => ?_) alike
    have is : (orderAt x.switch_pfc_orders slot.val index.val).isSome = true := by
      simpa [rest1, queued] using is
    exact ⟨by rw [orderR]; exact is, fun _ => (ends is).2⟩
  · have absent := F.absent
    rw [flat] at absent
    have := clock_join (kept' := rest1) (i := i) (stamp := e.sourceTime)
      (d := { e.descriptor with ecn_marked := false }) (packet := e.descriptor) (now := a.key.time_ns) clock
      (seenIn_length _ _) length (by rw [F.before.id]; exact absent) rfl rfl (by
        rcases clocks with no | ⟨wfq, out, k, k', S⟩
        · refine .inl ?_
          cases which : wfqOf _ with
          | none => rfl
          | some wfq => exact absurd ((wfqOf_one (kept := rest1) (q := q') rfl).mp which) (no wfq)
        · exact .inr ⟨wfq, out, (wfqOf_one queues).mpr k, (wfqOf_one (kept := rest1) (q := q') rfl).mpr k', S⟩)
    rw [F.before.id] at this
    simp only [Landing.queue, Landing.waiting, portRow, flat]
    exact this
  · have k := (wfqOf_one (kept := rest1) (q := q') rfl).mp which
    rcases clocks with no | ⟨_, out, _, k', S⟩
    · exact absurd k (no wfq)
    · have k' : q'.scheduler = .WeightedFairQueue out := k'
      cases k.symm.trans k'; rw [S.time]
  · simp only [Landing.waiting, queueR, rest1, netR]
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
    unfold selected at frameDef next
    simp only [meteredArrivalAt, flat, queues, byteR, control, amount, arrivedR, T.counted, netR,
      flowT, T.classed, show (erase q).egress_link = q.egress_link from rfl, gauged, staysE, ite_true, places, charge,
      frameDef, next, quietB, queueE, orderR, rest1]
    rfl

end DispatchProof.SwitchArrive
