import Proof.Dispatch.SwitchRaise

/-! # An arrival at a switch port without link control

`bare_touched` proves that the shipped call does what `arrival` says, at all five disciplines. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf)
open scoped HostArm

/-! ## The effect -/

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
  {HPCC SPRAY TRIM : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

/-- **The data queue takes the packet, or the port drops it**, as `arrival` says. -/
theorem taken_touched (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    {slot index : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (read : x.switch_states.val[slot.val]? = some s)
    (portRead : s.queues.val[index.val]? = some q)
    (F : FacingAt HPCC fix x a slot.val index.val s q e)
    (bare : Bare (localPort fix.sent x slot.val index.val s)) (steady : Steady HPCC (localPort fix.sent x slot.val index.val s))
    (suited : Admitting image TRIM a.target.val (localPort fix.sent x slot.val index.val s)) (goes : (factsOf e.descriptor).travels)
    {w z z' : Rust} {s' : RustTime.image.SwitchState} {mid q' : RustTime.image.SwitchQueueState} {act : QueueSpec.Action}
    {o : scalar.pfc.egress.Admission} {place : scalar.queue.Place} {rate b b' count : U64} {v v' : alloc.vec.Vec U64}
    (T : Taken x w node a e.descriptor slot.val index s s' q mid q' act o place rate b b' count v v')
    (traced : Traced w z) (record : scalar.switch.TransitionState.record_admission TRIM z node.id a e.descriptor o = ok (.Ok (), z'))
    (stays : o.kept = true → scalar.switch.TransitionState.publish_switch_children z' slot a o.update.1 (.Wake o.token) before =
      ok (.Ok (), y, out))
    (goes' : o.kept = false → ∃ z4, scalar.switch.TransitionState.drop_arrival HPCC SPRAY TRIM z' slot index e.descriptor = ok (.Ok (), z4) ∧
      scalar.switch.TransitionState.publish_switch_children z4 slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out)) :
    ∃ N l seq, TouchedAt image course fits fix.sent (fun kept => Bare kept ∧ Steady HPCC kept) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a
        (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s)
        N index.val (portRow fix.sent slot.val q) e l seq before out ∧
      (arrivalAt index.val (localPort fix.sent x slot.val index.val s) q.tx_ready_pending (q.in_service.map (·.val)).isNone
        (seenIn x ((waitingPackets q).map (·.val))) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted]
  have queues : (localPort fix.sent x slot.val index.val s).queues = [erase q] := (atPort_read portRead).1
  obtain ⟨netR, arrivedR, droppedR, localBytes, oldBytes, byteR, amount⟩ :=
    local_counters (bits := fix.sent) (x := x) portRead T.bytes T.byte
  obtain ⟨noPfc, noCredit, noOrder⟩ := bare _ queues
  have noPfc : pfcOf q.pfc = none := by rw [← pfcOf_unrecorded]; exact noPfc
  obtain ⟨_, departs, _⟩ := suited _ queues
  have mix := F.lines.controls _ queues
  have named' : e.descriptor.id.val = a.payload.val := congrArg UScalar.val F.before.id
  let h := (high q.pfc).length
  have headersR : SwitchArm.headers (localPort fix.sent x slot.val index.val s) = h :=
    headers_erase queues
  have fifo : h ≤ (seenIn x ((waitingPackets q).map (·.val))).length := by
    rw [seenIn_length, List.length_map, waitingPackets, List.length_append]; exact Nat.le_add_right _ _
  have named : Named x (q.queue.contents.map (·.val)) := by
    have := F.named
    rw [waitingPackets, List.map_append] at this
    unfold Named seenIn at this ⊢
    rw [List.map_append, List.map_append, List.map_append] at this
    exact (List.append_inj this (by simp)).2
  have order' : InOrder (localPort fix.sent x slot.val index.val s)
      (seenIn x (q.queue.contents.map (·.val))) := by
    have := F.lines.order; rwa [behind_seen queues] at this
  have clock := F.clock
  have gates := gate_erase T.gates
  rw [← decides_shipped (x := x) queues netR index T.size] at gates
  have found : gate x.image (erase q)
    (decidesAt index.val (localPort fix.sent x slot.val index.val s) (erase q) b
      (behind (localPort fix.sent x slot.val index.val s)
        (seenIn x ((waitingPackets q).map (·.val)))).length e.descriptor a) e.descriptor = some (.low act) := gates
  -- The state so far, and the records.
  have packetsW := T.same
  have admission := T.arrived
  have choice : o.choice = some (QueueProof.answer act) ∧ o.update = (none, none) := by
    simp only [QueueRole.Arrived] at admission
    split at admission
    · obtain ⟨_, _, eq⟩ := admission; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq; rw [eq.1]; exact ⟨rfl, rfl⟩
    · split at admission
      · obtain ⟨_, _, eq⟩ := admission; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq; rw [eq.1]; exact ⟨rfl, rfl⟩
      · simp at admission
  obtain ⟨choice, quiet⟩ := choice
  rw [quiet] at stays goes'
  have record := admission_decided (by rw [choice]; cases act <;> simp [QueueProof.answer]) record
  obtain ⟨states, bytes, ps0, rfl⟩ := T.frame
  obtain rfl : ps0 = x.packets := packetsW
  obtain ⟨log1, still⟩ := traced
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log1
  obtain ⟨ps, log2, inv, table, lengths⟩ := decided (by exact real.store) record
  replace lengths : saved ps = saved x.packets := lengths
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log2
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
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
  have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
  obtain ⟨queue0, pending0, shapeM⟩ := T.waiting
  cases hold : QueueSpec.kept act with
  | true =>
    simp only [QueueRole.Arrived, hold, ite_true, Prod.mk.injEq, core.result.Result.Ok.injEq] at admission
    obtain ⟨charged, value, rfl, rfl, pends, drops, contents⟩ := admission
    replace stays := stays rfl
    have ranks := T.ranks
    simp only [ite_true] at ranks
    obtain ⟨last, states2, emit, yEq, wrote⟩ := published_wake (by exact read') stays
    obtain ⟨flow⟩ := T.flow
    obtain ⟨i, places, within, waits, ⟨scheduler, queue, shapeQ⟩, clocks, after⟩ := place_joins real.store queues named order' flow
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
          rw [waitingPackets, List.map_append, seenIn_append]
          simp only [descriptors, List.filterMap_append]
          exact List.mem_append_left _ (List.mem_append_right _ inside)))
      T.short T.placed T.waiting (by rw [contents, F.before.id]) ranks
    have busyQ : q'.in_service = q.in_service := by rw [shapeQ, shapeM]
    have pfcQ : q'.pfc = q.pfc := by rw [shapeQ, shapeM]
    have policyQ : q'.drop_mark = q.drop_mark := by rw [shapeQ, shapeM]
    have wakeQ : q'.tx_ready_pending = mid.tx_ready_pending := by rw [shapeQ]
    have statesY : y.switch_states.val = x.switch_states.val.set slot.val { s' with next_origin_seq := last } := by
      rw [yEq]; change states2.val = _; rw [wrote]; change states.val.set _ _ = _; rw [statesT, List.set_set]
    have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
    have link : q'.egress_link = q.egress_link := by rw [shapeQ, shapeM]
    have M := moved_ports (bits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
      (by rw [yEq]) (same_links portRead T.queues link) real.single (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
      (by rw [yEq]) (.of (by rw [yEq]) (by rw [yEq])) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
    obtain ⟨recordsN, optionsN⟩ := side_same portRead T.queues (congrArg recordsOf pfcQ) (congrArg optionsOf pfcQ)
    have heldY : ∀ m k, HostArm.held y m k = HostArm.held x m k := fun m k =>
      HostArm.held_switch read statesY (by rw [yEq])
        (fun _ _ => congrArg (recordIn · k) recordsN) (fun _ _ => congrArg (replyIn · k) optionsN)
    have length : h + i ≤ ((waitingPackets q).map (·.val)).length := by
      rw [List.length_map, waitingPackets, List.length_append]; exact Nat.add_le_add_left within _
    have contentsN : (waitingPackets q').map (·.val) = ((waitingPackets q).map (·.val)).insertIdx (h + i) a.payload.val := by
      rw [← named', ← List.map_insertIdx, waitingPackets, pfcQ, waits, waitingPackets, insert_behind]
    have new := M.new
    rw [bytesY] at new
    have tableY : packets y = marking (packets x) a.payload.val (decide (act = .mark)) := by rw [yEq]; exact table
    obtain ⟨batch, count'⟩ := wake_batch F.before.phase (by simp [empty]) (by intro p is; split at is <;> cases is; rfl) emit
    have token : (if (q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending) = true then some a.payload
        else none).isSome = rouses q := by unfold rouses; split <;> simp_all
    rw [token, cursor] at batch count'
    let rest1 : Kept := { (localPort fix.sent x slot.val index.val s) with
      queues := [erase q'], arrived := s'.arrived_packets, bytes := some (localBytes.set 0#usize b')
      records := brought (localPort fix.sent x slot.val index.val s).records
        a.payload.val (fix.carried a.payload.val a.target.val).1
      options := brought (localPort fix.sent x slot.val index.val s).options
        a.payload.val (fix.carried a.payload.val a.target.val).2 }
    have headersN : SwitchArm.headers rest1 = h := by
      rw [headers_erase (kept := rest1) (q := q') rfl, pfcQ]
    let l : Landing Kept := {
      rest := rest1, wake := q.tx_ready_pending || rouses q, place := some (h + i)
      seen := some (e.sourceTime, { e.descriptor with ecn_marked := false }), mark := decide (act = .mark)
      rows := if rouses q then [Host.wake a s.next_origin_seq] else [] }
    let u := { s' with next_origin_seq := last }
    have picked : atPort (row fix.sent bytes x.switch_pfc_orders x.image slot.val u) index.val = rest1 := by
      have byte : counter u index.val bytes.val[slot.val]? = some (localBytes.set 0#usize b') := by
        rw [bytesN]
        exact counter_update portRead (by simp [u, T.queues]) T.byte T.byte' oldBytes
      exact joined_port (a := a) portRead T.queues physical drops byte (congrArg recordsOf pfcQ) optionsN
        length contentsN F.record
    have installed := row_replace portRead (u := u) T.queues physical optionsN T.bytes bytesN T.byte T.byte' picked
    rw [pends] at wakeQ
    refine ⟨_, l, s.next_origin_seq,
      { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
        whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => .inl (heldY n p)
        store := by rw [yEq]; exact inv
        start := rfl
        ports := landing_ports (q' := q') T.queues busyQ wakeQ contentsN
        departed := congrArg UScalar.val departed
        cursor := by
          change last.val = _
          rw [count']
          simp only [l]
          cases rouses q <;> rfl
        bounded := ⟨last, rfl⟩, rest := installed, picked := picked
        batch := ⟨last, batch⟩
        within := fun j eq => by cases eq; exact length
        marking := fun is => by
          obtain rfl : act = .mark := of_decide_eq_true is
          obtain ⟨data, off⟩ := marks_at (gate_mark found)
          exact ⟨rfl, data, rfl, departs off⟩
        cutting := fun short => absurd rfl short
        waits := fun _ => goes
        joins := fun _ => ⟨_, rfl, by rw [tableY]; simp [marking, F.before.stored, l], rfl⟩
        saves := fun short => absurd rfl short
        lengths := fun p _ _ => by rw [yEq]; exact congrFun lengths p
        ends := fun no => (by cases no)
        other := fun p ne _ => by rw [tableY]; simp [marking, ne]
        sends := fun c mem => .inl (by
          change c ∈ (if rouses q then _ else _) at mem
          split at mem
          · obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl, rfl, rfl⟩
          · cases mem)
        names := fun c mem _ => .inl (by
          change c ∈ (if rouses q then _ else _) at mem
          split at mem
          · obtain rfl := List.mem_singleton.mp mem
            exact (List.mem_insertIdx length).mpr (.inl rfl)
          · cases mem)
        alone := fun c mem d _ came => by
          change c ∈ (if rouses q then _ else _) at mem
          split at mem
          · obtain rfl := List.mem_singleton.mp mem; rcases came with k | k <;> cases k
          · cases mem
        good := bare_after (kept' := rest1) queues rfl (by rw [pfcQ]) (by rw [pfcQ]) (by rw [pfcQ]) (by rw [pfcQ]; exact id) policyQ
          (fun wfq kind => by
            rcases clocks with no | ⟨wfq', _, k, _⟩
            · exact absurd kind (no wfq)
            · exact ⟨wfq', k⟩) rfl ⟨bare, steady⟩
        clock := ?_
        behind := fun wfq which => ?_
        lines := ⟨fun r ctl eq which => ?_, ?_, fun r eq => ?_⟩
        noted := noted goes rfl record still (by rw [yEq]; rfl) rfl rfl
        wires := ?_ }, ?_⟩
    · simp only [HostArm.wiresOf, l, rest1, queues, List.map_cons, List.map_nil, tuningOf_erase]
      simp only [tuningOf, erase, shapeQ, shapeM]
    · have absent := F.absent
      have := clock_join (kept' := rest1) (i := h + i) (stamp := e.sourceTime)
        (d := { e.descriptor with ecn_marked := false }) (packet := e.descriptor) (now := a.key.time_ns) clock
        (seenIn_length _ _) length (by rw [F.before.id]; exact absent) rfl rfl (by
          rcases clocks with no | ⟨wfq, out, k, k', S⟩
          · refine .inl ?_
            cases which : wfqOf _ with
            | none => rfl
            | some wfq => exact absurd ((wfqOf_one (kept := rest1) (q := q') rfl).mp which) (no wfq)
          · exact .inr ⟨wfq, out, (wfqOf_one queues).mpr k, (wfqOf_one (kept := rest1) (q := q') rfl).mpr k', S⟩)
      rw [F.before.id] at this
      simp only [Landing.waiting, Landing.queue, portRow, l]
      exact this
    · have k := (wfqOf_one (kept := rest1) (q := q') rfl).mp which
      rcases clocks with no | ⟨_, out, _, k', S⟩
      · exact absurd k (no wfq)
      · cases k.symm.trans k'; rw [S.time]
    · obtain rfl := List.singleton_inj.mp eq
      have free : pfcOf (unrecorded q'.pfc) = none := by rw [pfcOf_unrecorded, pfcQ]; exact noPfc
      exact absurd (free.symm.trans which) (by simp)
    · change InOrder rest1 (behind rest1 ((seenIn x ((waitingPackets q).map (·.val))).insertIdx (h + i) _))
      rw [behind, headersN, drop_insert_low _ _ _ _ fifo]
      have := behind_seen (x := x) queues
      rw [behind, headersR] at this
      rw [this]
      exact after _ _ _ _ rfl rfl rfl rfl
    · obtain rfl := List.singleton_inj.mp eq
      rw [show (erase q').pfc = (erase q).pfc by simp only [erase, pfcQ]]
      exact mix
    · have charge : U64.checked_add b e.descriptor.size_bytes = some b' := added value
      rw [owner, ← behind_seen (x := x) queues] at places
      simp only [arrivalAt, queues, byteR, amount, netR,
        arrivedR, T.counted, found, hold, ite_true]
      simp only [places, charge, quietB, headersR, l, rest1, netR]
      rfl
  | false =>
    simp only [QueueRole.Arrived, hold, Bool.false_eq_true, ite_false] at admission
    split at admission
    swap
    · simp at admission
    obtain ⟨counted, value, eq⟩ := admission
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, pends, drops, contents⟩ := eq
    have ranks := T.ranks
    simp only [Bool.false_eq_true, ite_false] at ranks
    subst ranks
    obtain ⟨z4, drop, run⟩ := goes' rfl
    have size : s'.queues.val.length = s.queues.val.length := by simp [T.queues]
    have positive : 0 < s'.queues.val.length :=
      size.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp portRead).1
    have head : s'.queues.val[0]? = some s'.queues.val[0] := List.getElem?_eq_getElem positive
    obtain ⟨control, states3, queues3, ps', sp, rfl, wrote3, one3, same3, others3, inv', step, keeps, lengths'⟩ :=
      drop_head (by exact inv) (by exact read') head
        (fun hp => ⟨size.trans (F.solo hp), (SwitchArm.lone (F.solo hp) portRead).1⟩) drop
    have edit : HeadEdit s' queues3 e.descriptor.id.val := ⟨_, _, head, one3, same3, others3⟩
    replace wrote3 : states3.val = states.val.set slot.val { s' with queues := queues3 } := wrote3
    have read3 : states3.val[slot.val]? = some { s' with queues := queues3 } := by
      rw [wrote3]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp read').1
    obtain ⟨last, states2, emit, yEq, wrote⟩ := published_wake (by exact read3) run
    replace emit : scalar.pfc.egress.Suffix.emit (.Wake none) a s'.next_origin_seq before = ok (.Ok (), last, out) := emit
    have busyQ : q'.in_service = q.in_service := by rw [shapeM]
    have pfcQ : q'.pfc = q.pfc := by rw [shapeM]
    have policyQ : q'.drop_mark = q.drop_mark := by rw [shapeM]
    have schedQ : q'.scheduler = q.scheduler := by rw [shapeM]
    have statesY : y.switch_states.val =
        x.switch_states.val.set slot.val { s' with queues := queues3, next_origin_seq := last } := by
      rw [yEq]; change states2.val = _; rw [wrote]; change states3.val.set _ _ = _
      rw [wrote3, List.set_set, statesT, List.set_set]
    have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
    have unmarked : StoreProof.specOf StoreProof.storeView ps = packets x := table.trans (marking_false _ _)
    have link : q'.egress_link = q.egress_link := by rw [shapeM]
    have M := moved_ports (bits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
      (by rw [yEq]) (edit.links.trans (same_links portRead T.queues link)) real.single
      (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
      (by rw [yEq]) (drop_paths keeps rfl rfl (by rw [yEq]) (by rw [yEq]) (by rw [yEq]) unmarked)
      ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
    obtain ⟨recordsN, optionsN⟩ := side_same portRead T.queues (congrArg recordsOf pfcQ) (congrArg optionsOf pfcQ)
    have heldY (n : NodeDescriptor) (k : Nat) : HostArm.held y n k = HostArm.held x n k ∨
        HostArm.At n .switch slot.val ∧ k = e.descriptor.id.val := by
      refine or_iff_not_imp_right.mpr fun away => ?_
      refine HostArm.held_switch read statesY (by rw [yEq]) (fun sw at' => ?_) (fun sw at' => ?_)
      · exact (congrArg SideRecords.hops (edit.others k (fun eq => away ⟨⟨sw, at'⟩, eq⟩))).trans
          (congrArg (recordIn · k) recordsN)
      · exact (congrArg SideRecords.sack (edit.others k (fun eq => away ⟨⟨sw, at'⟩, eq⟩))).trans
          (congrArg (replyIn · k) optionsN)
    have contentsN : waitingPackets q' = waitingPackets q := by simp only [waitingPackets, pfcQ, contents]
    let u := { s' with next_origin_seq := last }
    have sameQueue : (row fix.sent bytes x.switch_pfc_orders x.image slot.val u).queue =
        (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue := by
      simp only [Row.queue, row, u, T.queues, List.map_set]
      have at' := port_read (bits := fix.sent) (slot := slot.val) (net := x.image)
        (orders := x.switch_pfc_orders) (bytes := bytes) portRead
      have same : portRow fix.sent slot.val q' = portRow fix.sent slot.val q := by
        simp only [portRow, busyQ, contentsN, pends]
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at'
      simp only [row] at eq
      rw [same, ← eq, List.set_getElem_self]
    have new := M.new
    rw [bytesY] at new
    have rowN := HeadEdit.row_eq (bits := fix.sent) (slot := slot.val) (net := x.image)
      (orders := x.switch_pfc_orders) (bytes := bytes)
      (s := u) (qs := queues3) (id := e.descriptor.id.val) ⟨_, _, head, one3, same3, others3⟩
      (by rw [named', sameQueue]; exact fun mem => F.before.absent (List.mem_append_left _ mem))
    have shown : row fix.sent bytes x.switch_pfc_orders x.image slot.val { s' with queues := queues3, next_origin_seq := last } =
        row fix.sent bytes x.switch_pfc_orders x.image slot.val u := rowN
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
    have erased : erase q' = erase q := by rw [shapeM]; rfl
    have one := bare_after (HPCC := HPCC) (kept' := rest1) queues rfl (by rw [pfcQ]) (by rw [pfcQ]) (by rw [pfcQ]) (by rw [pfcQ]; exact id) policyQ
      (fun wfq kind => ⟨wfq, schedQ ▸ kind⟩) rfl ⟨bare, steady⟩
    have queues1 : rest1.queues = (localPort fix.sent x slot.val index.val s).queues := by
      rw [queues]; simp only [rest1, erased]
    let l : Landing Kept := { rest := rest1, wake := q.tx_ready_pending, place := none, seen := none, mark := false, rows := [] }
    have picked : atPort (row fix.sent bytes x.switch_pfc_orders x.image slot.val u) index.val = rest1 :=
      dropped_port portRead T.queues physical (by rw [bytesN, vEq, T.bytes]) (congrArg recordsOf pfcQ) optionsN contentsN
    have installed := row_replace portRead (u := u) T.queues physical optionsN T.bytes bytesN T.byte T.byte' picked
    refine ⟨_, l, s.next_origin_seq,
      { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
        whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => named' ▸ heldY n p
        store := by rw [yEq]; exact inv'
        start := rfl
        ports := landing_ports (q' := q') T.queues busyQ pends (by rw [contentsN]; rfl)
        departed := congrArg UScalar.val departed
        cursor := by change last.val = _; rw [count']; rfl
        bounded := ⟨last, rfl⟩, rest := installed, picked := picked
        batch := ⟨last, batch⟩
        within := fun j eq => (by cases eq)
        marking := fun is => (by cases is)
        cutting := fun short => absurd rfl short
        waits := fun is => (by cases is)
        joins := fun is => (by cases is)
        saves := fun short => absurd rfl short
        lengths := fun p _ stays => by
          have := lengths' p (by rw [yEq] at stays; exact stays)
          rw [yEq]
          exact this.trans (congrFun lengths p)
        ends := fun _ => ⟨_, step', rfl⟩
        other := fun p ne _ => drop_other step' ne
        sends := fun c mem => (by cases mem)
        names := fun c mem => (by cases mem)
        alone := fun c mem => (by cases mem)
        good := one
        clock := ?_
        behind := fun wfq which => F.behind wfq (by rwa [wfqOf, queues1] at which)
        lines := ⟨fun r ctl eq which => (by
          obtain ⟨free, _⟩ := one.1 _ eq
          rw [free] at which; cases which), ?_, fun r eq => F.lines.controls r (queues1 ▸ eq)⟩
        noted := noted goes rfl record still (by rw [yEq]; rfl) rfl rfl
        wires := by rw [queues1] }, ?_⟩
    · have which : ∀ wfq, wfqOf rest1 = some wfq →
          wfqOf (localPort fix.sent x slot.val index.val s) = some wfq :=
        fun wfq is => by rwa [wfqOf, queues1] at is
      simp only [Landing.waiting, Landing.queue, portRow, l]
      exact ⟨clock.named, fun w is => clock.valid w (which w is), fun w is => clock.tagged w (which w is),
        fun w is => clock.counted w (which w is)⟩
    · have same : SwitchArm.headers rest1 =
          SwitchArm.headers (localPort fix.sent x slot.val index.val s) := by
        simp only [SwitchArm.headers, queues1]
      change InOrder rest1 (behind rest1 _)
      rw [behind_same same]
      exact F.lines.order.leave (.refl _) (.of (by rw [queues1]) _)
    · have count1 : U64.checked_add s.dropped_packets 1#u64 = some s'.dropped_packets := by
        rw [drops]; exact added value
      simp only [arrivalAt, queues, byteR, amount, netR,
        arrivedR, T.counted, found, hold, Bool.false_eq_true, ite_false,
        droppedR, count1, Option.map_some, rest1, erased, Landing.bring, l]


/-- **A port without link control admits according to its own discipline.**
    The slot is the one returned by the actual lookup, whether it used
    a unique queue or followed the packet's current egress link. -/
theorem bare_touched {good : Kept → Prop} (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    (input : AtQueue x.image fix x a node.state_slot.val R e)
    (all : PerPort good a.key.time_ns.val ((hostStorage fix.sent).table x) R)
    (solo : HPCC = true → R.ports.length = 1)
    (knows : ∀ k, good k → ∀ v, k.queues = [v] → Telemetric HPCC v.pfc)
    (plain : ∀ slot j, scalar.TransitionState.switch_port x node a.payload = ok (.Ok (slot, j)) →
      ∀ p, R.ports[j.val]? = some p → Bare (atPort R j.val) ∧ Steady HPCC (atPort R j.val))
    (tuned : ∀ i p, R.ports[i]? = some p → Admitting image TRIM a.target.val (atPort R i))
    (goes : (factsOf e.descriptor).travels)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a e.descriptor before = ok (.Ok (), y, out)) :
    ∃ slot index p N l seq, scalar.TransitionState.switch_port x node a.payload = ok (.Ok (slot, index)) ∧
      R.ports[index.val]? = some p ∧
      TouchedAt image course fits fix.sent (fun k => Bare k ∧ Steady HPCC k) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N index.val p e l seq before out ∧
      (arrivalAt index.val (atPort R index.val) p.wake p.busy.isNone (seenIn x p.queue)
        (some (e.sourceTime, e.descriptor)) a seq).map (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  obtain ⟨slot, index, s, q, slotted, selected, read, portRead, credit, look, _, steps⟩ := arrival_steps_at real.whole run
  rw [← slotted] at input
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans input.old)
  have F := focused (HPCC := HPCC) input all read portRead (fun hp => by simpa only [row, List.length_map] using solo hp)
    knows
  obtain ⟨bare, steady⟩ := plain _ _ selected _ (port_read portRead)
  have suited := tuned _ _ (port_read portRead)
  have queues : (localPort fix.sent x slot.val index.val s).queues = [erase q] := (atPort_read portRead).1
  suffices result : ∃ N l seq, TouchedAt image course fits fix.sent (fun k => Bare k ∧ Steady HPCC k) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a
        (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s)
        N index.val (portRow fix.sent slot.val q) e l seq before out ∧
      (arrivalAt index.val (localPort fix.sent x slot.val index.val s) q.tx_ready_pending (q.in_service.map (·.val)).isNone
        (seenIn x ((waitingPackets q).map (·.val))) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l by
    obtain ⟨N, l, seq, T, does⟩ := result
    exact ⟨slot, index, _, N, l, seq, selected, port_read portRead, T, does⟩
  obtain ⟨noPfc, noCredit, noOrder⟩ := bare _ queues
  obtain ⟨adm, _, unstamped⟩ := steady _ queues
  obtain ⟨plain, _, _⟩ := suited _ queues
  replace noPfc : pfcOf q.pfc = none := by rw [← pfcOf_unrecorded]; exact noPfc
  replace noCredit : creditOf q.pfc = none := by rw [← creditOf_unrecorded]; exact noCredit
  have trims' : trimOf (erase q).pfc = (trimOf q.pfc).map highView := trimOf_unrecorded _
  have named : Named x (q.queue.contents.map (·.val)) := by
    have := F.named
    rw [waitingPackets, List.map_append] at this
    unfold Named seenIn at this ⊢
    rw [List.map_append, List.map_append, List.map_append] at this
    exact (List.append_inj this (by simp)).2
  have order' : InOrder (localPort fix.sent x slot.val index.val s)
      (seenIn x (q.queue.contents.map (·.val))) := by
    have := F.lines.order; rwa [behind_seen queues] at this
  obtain ⟨o, w, full, w1, z, z', decide', row', traced, record, stays, goes'⟩ :=
    steps (same (look.symm.trans (credit_none HPCC noCredit)))
  have whole : ∀ r back, packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
      scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets e.descriptor.id = ok (some r, back) → r.descriptor = e.descriptor := by
    intro r back got
    obtain ⟨_, get, _⟩ := StoreProof.packet_store_ops.get_mut x.packets e.descriptor.id real.store
    obtain ⟨entry, _⟩ := Prod.mk.inj (same (got.symm.trans get))
    have stored := F.before.stored
    rw [← F.before.id] at stored
    simp only [packets, StoreProof.specOf, ← entry, Option.map_some, Option.some.injEq] at stored
    rw [← stored]; rfl
  have quiet : ∀ {full : Bool}, scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink w none = ok (full, w1) →
      Traced w z := fun row' => by rw [← unrecorded_row row']; exact traced
  rcases taken_at read portRead noPfc adm
    (fun off => by have := (plain off).2; rw [trims'] at this; exact Option.map_eq_none_iff.mp this)
    (fun is => unstamped (by rw [trims']; simpa using is)) whole (place_fits real.store queues named order') decide' with
    ⟨s', mid, q', act, place, rate, b, b', count, v, v', T⟩ | ⟨s', q', port, port', cut, place, rate, b, count, v, v', T⟩
  · have upd : o.update = (none, none) := by
      have admission := T.arrived
      simp only [QueueRole.Arrived] at admission
      split at admission
      · obtain ⟨_, _, eq⟩ := admission; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq; rw [eq.1]
      · split at admission
        · obtain ⟨_, _, eq⟩ := admission; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq; rw [eq.1]
        · simp at admission
    rw [upd] at row'
    exact taken_touched real empty owner slotted read portRead F bare steady suited goes T (quiet row') record stays goes'
  · have upd := T.answer
    rw [upd] at row'
    exact raised_touched real empty slotted read portRead F bare steady suited goes T (quiet row') record (stays (by rw [upd]))

end DispatchProof.SwitchArrive
