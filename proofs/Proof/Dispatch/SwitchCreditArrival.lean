import Proof.Dispatch.SwitchFunded

/-! # The shipped arrival at a port with credits does what `creditedArrival` says -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf linkOf flowOf)
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
  {good : Kept → Prop} {HPCC SPRAY TRIM : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

set_option maxHeartbeats 1600000 in
/-- The packet joins the queue, and the port may wake. -/
theorem credited_kept
    (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (owner : node.id = a.target)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (port : Funded HPCC image x.image R.rest)
    (suited : Suited image TRIM a.target.val R.rest) (goes : (factsOf e.descriptor).travels)
    {slot zero : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (first : zero.val = 0) (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    {w z2 z3 : Rust} {s' : RustTime.image.SwitchState} {j : RustTime.image.SwitchQueueState} {c c' : RustTime.image.CreditQueueState}
    {f : RustTime.image.FlowDescriptor} {act : QueueSpec.Action} {ad : scalar.credit.Admission} {place : scalar.queue.Place}
    {rate b b' count : U64} {v v' : alloc.vec.Vec U64} {pending : Bool} (which : creditOf q.pfc = some c)
    (T : Lent (HostArm.pathsOf fix.chosen e.descriptor.id) x w node a e.descriptor slot.val s s' q j c c' f act ad place rate b b' count v v' pending)
    (log1 : Traced w z2) (record : scalar.record.decided sink z2 node.id a e.descriptor ad.kept ad.mark = ok (.Ok (), z3))
    (hold : QueueSpec.kept act = true) {bit : Bool}
    (run : (match ad.wake with
      | scalar.credit.Wake.None => ok (core.result.Result.Ok ad.mark, z3, before)
      | scalar.credit.Wake.Direct => do
        let (ss, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice RustTime.image.SwitchState) z3.switch_states slot
        let (r2, i, children1) ← scalar.pfc.egress.Suffix.emit (scalar.pfc.egress.Suffix.Wake (some a.payload)) a
          ss.next_origin_seq before
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v8 := index_mut_back { ss with next_origin_seq := i }
          ok (core.result.Result.Ok ad.mark, { z3 with switch_states := v8 }, children1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame scalar.ExecutionError) residual
          let v8 := index_mut_back { ss with next_origin_seq := i }
          ok (r3, { z3 with switch_states := v8 }, children1)
      | scalar.credit.Wake.Select => do
        let (r2, self3, children1) ←
          scalar.switch.TransitionState.switch_credit_claim_and_emit z3 node a slot zero before
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok ad.mark, self3, children1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame scalar.ExecutionError) residual
          ok (r3, self3, children1)) = ok (.Ok bit, y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (Funded HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (creditedArrival (HostArm.pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted] at F ⊢
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans F.old)
  -- A port with credits has no high FIFO.
  have bareHigh : high q.pfc = [] := high_paid which
  have flat : waitingPackets q = q.queue.contents := no_high_credit which
  have queueR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue =
      q.queue.contents.map (·.val) := by rw [← flat]; simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have busyR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).busy =
      q.in_service.map (·.val) := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have wakeR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).wake =
      q.tx_ready_pending := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  obtain ⟨c0, which0, _, _⟩ := port.1 _ queues
  have controlQ : creditOf (erase q).pfc = some c := (creditOf_unrecorded _).trans which
  have seenQ : ∀ {kept : Kept} (l : List Seen), SwitchArm.headers kept = 0 → behind kept l = l := fun l none' => by
    rw [behind, none']; rfl
  have headersR : SwitchArm.headers (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest = 0 := by
    rw [headers_erase queues, bareHigh]; rfl
  have named : Named x (q.queue.contents.map (·.val)) := queueR ▸ named_left F.named
  have order' : InOrder (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest
      (seenIn x (q.queue.contents.map (·.val))) := by
    have := F.lines.order; rwa [seenQ _ headersR, queueR] at this
  obtain ⟨_, departs, _⟩ := suited _ queues
  have clock := F.clock
  rw [Row.wire, Row.committed_one _ (switch_layout real ordinary F.old), queueR, busyR] at clock
  -- The state so far, and the records.
  obtain ⟨states, bytes, rfl⟩ := T.frame
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
  have choice : decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
      (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a = some act := by
    rw [← T.decision, seenIn_length, List.length_map, ← T.size]; rfl
  obtain ⟨⟨_, _, _, _, _, _, rfl⟩, still⟩ := log1
  obtain ⟨ps, log2, inv, table, lengths⟩ := decided (by exact real.store) record
  replace lengths : saved ps = saved x.packets := lengths
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log2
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
  have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
  have flowT : flowOf x.image e.descriptor.flow = some f := T.flow
  have table : StoreProof.specOf StoreProof.storeView ps =
      marking (packets x) a.payload.val (decide (act = .mark)) := by rw [← T.mark]; exact table
  have arrived := T.arrived
  simp only [hold, ite_true] at arrived
  obtain ⟨charge, drops, bill, wakes, pends, queue0, contents, ranks⟩ := arrived
  -- The rank and the place.
  obtain ⟨i, places, within, waits, ⟨scheduler, queue, shapeQ⟩, clocks, after⟩ :=
    place_joins (mid := { q with queue := queue0 }) real.store queues named order' f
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
    T.short T.placed ⟨queue0, q.tx_ready_pending, rfl⟩ contents ranks
  have busyJ : j.in_service = q.in_service := by rw [shapeQ]
  have recordsJ : recordsOf (withCredit q.pfc c') = recordsOf q.pfc := (withCredit_int which c').2
  have optionsJ : optionsOf (withCredit q.pfc c') = optionsOf q.pfc := optionsOf_withCredit which c'
  have isSomeJ : (withCredit q.pfc c').isSome = q.pfc.isSome := by
    rcases k : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | (rw [k] at which; cases which)
  have policyJ : j.drop_mark = q.drop_mark := by rw [shapeQ]
  have egressJ : j.egress_link = q.egress_link := by rw [shapeQ]
  have contentsN : j.queue.contents.map (·.val) = (q.queue.contents.map (·.val)).insertIdx i a.payload.val := by
    rw [waits, List.map_insertIdx, F.id]
  have length : i ≤ (q.queue.contents.map (·.val)).length := by rw [List.length_map]; exact within
  have absent := F.absent
  rw [Row.wire, Row.committed_one _ (switch_layout real ordinary F.old), queueR, busyR] at absent
  -- The packets that wait after the decision.
  let mine : Seen := some (e.sourceTime, { e.descriptor with ecn_marked := false })
  have seen1 : ∀ z : Rust, z.packets = ps →
      seenOf z j.queue.contents = (seenIn x (q.queue.contents.map (·.val))).insertIdx i mine := by
    intro z eq
    have tableZ : packets z = marking (packets x) a.payload.val (decide (act = .mark)) := by
      rw [← table, ← eq]
    have old : ∀ p ∈ q.queue.contents.map (·.val), ((packets z p).map resident).map Resident.seen =
        ((packets x p).map resident).map Resident.seen := by
      intro p mem
      have ne : p ≠ a.payload.val := fun eq => absent (List.mem_append_left _ (eq ▸ mem))
      rw [tableZ]; simp [marking, ne]
    have new : ((packets z a.payload.val).map resident).map Resident.seen = mine := by
      rw [tableZ]; simp [marking, F.stored, resident, Resident.seen, mine]
    have all : seenOf z j.queue.contents = seenIn z (j.queue.contents.map (·.val)) := by
      simp only [seenOf, seenIn, List.map_map]; rfl
    rw [all, contentsN]
    simp only [seenIn, List.map_insertIdx, new]
    rw [List.map_congr_left old]
  have names : ∀ z : Rust, z.packets = ps → (seenOf z j.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (j.queue.contents.map (·.val)).map some := by
    intro z eq
    have n : (seenIn x (q.queue.contents.map (·.val))).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some := named
    rw [seen1 z eq, contentsN, List.map_insertIdx, List.map_insertIdx, n]
    simp only [mine, Option.map_some, F.id]
  -- The wake-up.
  let open' : Bool := q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending
  have idle : ad.wake = .Select → q.in_service = none ∧ q.tx_ready_pending = false := by
    intro is
    rw [is] at wakes
    split at wakes
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
      exact ⟨h.1.2, h.2⟩
    · cases wakes
  obtain ⟨last, states2, s2, emit, yEq, wrote, shape2, queues2, rung⟩ :=
    credit_wakes (by exact read') T.queues first (creditOf_with _ _)
      (fun is => by
        obtain ⟨one, two⟩ := idle is
        refine ⟨busyJ.trans one, ?_⟩
        change pending = false
        rw [pends, two, is]; rfl)
      (fun is => by change pending = true; rw [pends, is]; simp [direct]) (by exact inv)
      (by exact names _ rfl) run
  rw [seen1 _ rfl] at emit queues2 rung
  let next := rings ad.wake a c' j.scheduler ((seenIn x (q.queue.contents.map (·.val))).insertIdx i mine)
  change scalar.pfc.egress.Suffix.emit (.Wake next) a s'.next_origin_seq before = _ at emit
  replace queues2 : s2.queues.val =
      [{ j with pfc := withCredit q.pfc c', tx_ready_pending := q.tx_ready_pending || next.isSome }] := by
    rw [queues2]
    change [{ j with pfc := withCredit q.pfc c', tx_ready_pending := pending || next.isSome }] = _
    rw [pends]
    congr 2
    simp only [next]
    cases ad.wake <;> simp [direct, rings]
  rw [cursor] at emit
  obtain ⟨count', batch⟩ := HostArm.token_sent emit
  have statesY : y.switch_states.val = x.switch_states.val.set slot.val s2 := by
    rw [yEq]; change states2.val = _; rw [wrote]; change states.val.set _ _ = _; rw [statesT, List.set_set]
  have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
  have ordersY : y.switch_pfc_orders = x.switch_pfc_orders := by rw [yEq]
  have netY : y.image = x.image := by rw [yEq]
  have M := moved_of (sentBits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
    (fun _ _ => by rw [yEq]) (by rw [queues2]; rfl) real.single ordinary (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
    (by rw [yEq]) (.of (by rw [yEq]) (by rw [yEq])) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
  have heldY : ∀ m k, HostArm.held y m k = HostArm.held x m k := fun m k =>
    HostArm.held_switch read statesY (by rw [yEq])
      (fun _ _ => by simp only [queues2, lone, List.head?_cons, Option.bind_some, recordsJ])
      (fun _ _ => by simp only [queues2, lone, List.head?_cons, Option.bind_some, optionsJ])
  have rowN := row_after (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (bytes' := bytes)
    (orders := x.switch_pfc_orders) (orders' := x.switch_pfc_orders) (net := x.image) (slot := slot.val) (t := s2)
    (q' := { j with pfc := withCredit q.pfc c', tx_ready_pending := q.tx_ready_pending || next.isSome })
    (control := withCredit q.pfc c') lone queues2 rfl busyJ (by rw [shape2]; exact physical) (by rw [shape2]; exact departed)
  obtain ⟨recordsN, optionsN⟩ := records_join (i := i) (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
    (net := x.image) read lone F.record (by rw [flat]; exact length) recordsJ optionsJ
  have flat' : waitingPackets { j with pfc := withCredit q.pfc c', tx_ready_pending := q.tx_ready_pending || next.isSome } = j.queue.contents :=
    no_high_credit (creditOf_with _ _)
  rw [flat, ← contentsN] at recordsN optionsN
  rw [flat', recordsN, optionsN] at rowN
  have new := M.new
  rw [bytesY, ordersY, netY, rowN] at new
  have vEq : v.set 0#usize b' = v' := alloc.vec.Vec.ext _ _ (by simp [T.byte'])
  have tableY : packets y = marking (packets x) a.payload.val (decide (act = .mark)) := by rw [yEq]; exact table
  let q' : RustTime.image.SwitchQueueState :=
    { j with pfc := withCredit q.pfc c', tx_ready_pending := q.tx_ready_pending || next.isSome }
  let rest1 : Kept := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
    queues := [erase q'], arrived := s'.arrived_packets, bytes := some v'
    records := brought (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.records
      a.payload.val (fix.carried a.payload.val a.target.val).1
    options := brought (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.options
      a.payload.val (fix.carried a.payload.val a.target.val).2 }
  have headersN : SwitchArm.headers rest1 = 0 := by
    rw [headers_erase (kept := rest1) (q := q') rfl]; exact congrArg List.length (high_paid (creditOf_with q.pfc c'))
  have tuned : tuningOf q' = tuningOf q := tuningOf_withCredit which c' policyJ rfl
  refine ⟨_, {
      rest := rest1, wake := q.tx_ready_pending || next.isSome, place := some i, seen := mine
      mark := decide (act = .mark), rows := next.toList.map fun id => Host.wake { a with payload := id } s.next_origin_seq },
    s.next_origin_seq,
    { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
      whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => .inl (heldY n p)
      store := by rw [yEq]; exact inv
      start := rfl
      row := ?_, batch := ⟨last, batch⟩
      within := fun j eq => by cases eq; rw [queueR]; exact length
      marking := fun is => by
        obtain ⟨data, off⟩ := marks_data (choice.trans (congrArg some (of_decide_eq_true is)))
        exact ⟨rfl, data, rfl, by rw [departs, off]; rfl⟩
      cutting := fun short => absurd rfl short
      waits := fun _ => goes
      joins := fun _ => ⟨_, rfl, by rw [tableY]; simp [marking, F.stored], rfl⟩
      saves := fun short => absurd rfl short
      lengths := fun p _ _ => by rw [yEq]; exact congrFun lengths p
      names := fun c mem _ => ?_
      ends := fun no => (by cases no)
      other := fun p ne _ => by rw [tableY]; simp [marking, ne]
      sends := fun c mem => .inl (by
        obtain ⟨id, _, rfl⟩ := List.mem_map.mp mem; exact ⟨rfl, rfl, rfl, rfl⟩)
      alone := fun c mem d _ came => (by
        obtain ⟨id, _, rfl⟩ := List.mem_map.mp mem
        rcases came with k | k <;> cases k)
      good := port.after (q' := q') queues rfl which rfl policyJ egressJ (billed_keeps bill)
      clock := ?_
      behind := fun wfq is => ?_
      lines := ⟨fun r control eq is => (by
        obtain rfl := List.singleton_inj.mp eq
        have is : pfcOf (unrecorded (withCredit q.pfc c')) = some control := is
        rw [pfcOf_unrecorded, credit_alone (creditOf_with _ _)] at is; cases is), by
          simp only [Landing.waiting, queueR]; rw [seenQ _ headersN]; exact after _ _ _ _ rfl rfl rfl rfl, fun r eq => by
            obtain rfl := List.singleton_inj.mp eq
            exact (compatible_unrecorded _).mpr (compatible_withCredit _ _)⟩
      noted := noted goes rfl record still (by rw [yEq]; rfl) (by rw [T.kept, hold]; rfl) T.mark
      wires := by
        simp only [HostArm.wiresOf, rest1, queues, List.map_cons, List.map_nil, tuningOf_erase, tuned]
        simp only [erase, q', egressJ, unrecorded_isSome, isSomeJ] }, ?_⟩
  · -- The wake names the packet, or a packet that waits.
    obtain ⟨id, mem', rfl⟩ := List.mem_map.mp mem
    left
    simp only [Landing.queue, queueR]
    rw [← contentsN]
    rcases rung id (Option.mem_toList.mp mem') with rfl | waits'
    · rw [contentsN]; exact (List.mem_insertIdx length).mpr (.inl rfl)
    · exact List.mem_map_of_mem waits'
  · have last2 : s2.next_origin_seq = last := by rw [shape2]
    have arrived2 : s2.arrived_packets = s'.arrived_packets := by rw [shape2]
    have dropped2 : s2.dropped_packets = s.dropped_packets := by rw [shape2]; exact drops
    simp only [Landing.queue, queueR, contentsN, bytesN, rest1, last2, arrived2, dropped2, List.length_map, count', q']
    rfl
  · have := clock_join (kept' := rest1) (i := i) (stamp := e.sourceTime)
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
  · have k := (wfqOf_one (kept := rest1) (q := q') rfl).mp is
    rcases clocks with no | ⟨_, out, _, k', S⟩
    · exact absurd k (no wfq)
    · have k : j.scheduler = .WeightedFairQueue wfq := k
      cases k.symm.trans k'; rw [S.time]
  · rw [owner] at places bill
    have pfcE : withCredit (erase q).pfc c' = unrecorded (withCredit q.pfc c') := (unrecorded_withCredit _ _).symm
    have sole : decide (j.queue.contents.length = 1) =
        decide ((seenIn x (q.queue.contents.map (·.val))).length = 0) := by
      rw [waits, List.length_insertIdx_of_le_length within, seenIn_length, List.length_map]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    have cE : ({ c with ingresses := c'.ingresses } : RustTime.image.CreditQueueState) = c' := by rw [← T.credits]
    have egressE : (erase q).egress_link = q.egress_link := rfl
    have schedE : (erase j).scheduler = j.scheduler := rfl
    have wakes' : ad.wake = (if (q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending) = true
        then called c.egress e.descriptor.size_bytes (decide ((seenIn x (q.queue.contents.map (·.val))).length = 0))
        else .None) := by rw [← sole]; exact wakes
    simp only [creditedArrival, queueR, busyR, wakeR, queues, byteR, controlQ, T.byte,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.arrived =
        s.arrived_packets from rfl, T.counted,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.net = x.image from rfl,
      flowT, choice, hold, ite_true, places, charge, egressE, bill, cE, pfcE, schedE, quietB, vEq, ← wakes']
    rfl

set_option maxHeartbeats 1600000 in
/-- The port drops the packet. -/
theorem credited_dropped
    (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (owner : node.id = a.target)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (port : Funded HPCC image x.image R.rest)
    (suited : Suited image TRIM a.target.val R.rest) (goes : (factsOf e.descriptor).travels)
    {slot zero : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (first : zero.val = 0) (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    {w z2 z3 : Rust} {s' : RustTime.image.SwitchState} {j : RustTime.image.SwitchQueueState} {c c' : RustTime.image.CreditQueueState}
    {f : RustTime.image.FlowDescriptor} {act : QueueSpec.Action} {ad : scalar.credit.Admission} {place : scalar.queue.Place}
    {rate b b' count : U64} {v v' : alloc.vec.Vec U64} {pending : Bool} (which : creditOf q.pfc = some c)
    (T : Lent (HostArm.pathsOf fix.chosen e.descriptor.id) x w node a e.descriptor slot.val s s' q j c c' f act ad place rate b b' count v v' pending)
    (log1 : Traced w z2) (record : scalar.record.decided sink z2 node.id a e.descriptor ad.kept ad.mark = ok (.Ok (), z3))
    (hold : QueueSpec.kept act = false) {z4 : Rust}
    (drop : scalar.switch.TransitionState.drop_arrival HPCC SPRAY true z3 slot zero e.descriptor = ok (.Ok (), z4))
    (ended : y = z4 ∧ out = before) :
    ∃ N l seq, Touched image course fits fix.sent (Funded HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (creditedArrival (HostArm.pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted] at F ⊢
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans F.old)
  -- A port with credits has no high FIFO.
  have bareHigh : high q.pfc = [] := high_paid which
  have flat : waitingPackets q = q.queue.contents := no_high_credit which
  have queueR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue =
      q.queue.contents.map (·.val) := by rw [← flat]; simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have busyR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).busy =
      q.in_service.map (·.val) := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have wakeR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).wake =
      q.tx_ready_pending := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  obtain ⟨c0, which0, _, _⟩ := port.1 _ queues
  have controlQ : creditOf (erase q).pfc = some c := (creditOf_unrecorded _).trans which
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
  obtain ⟨states, bytes, rfl⟩ := T.frame
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
  have choice : decides (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
      (seenIn x (q.queue.contents.map (·.val))).length e.descriptor a = some act := by
    rw [← T.decision, seenIn_length, List.length_map, ← T.size]; rfl
  obtain ⟨⟨_, _, _, _, _, _, rfl⟩, still⟩ := log1
  obtain ⟨ps, log2, inv, table, lengths⟩ := decided (by exact real.store) record
  replace lengths : saved ps = saved x.packets := lengths
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log2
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
  have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
  have flowT : flowOf x.image e.descriptor.flow = some f := T.flow
  have table : StoreProof.specOf StoreProof.storeView ps =
      marking (packets x) a.payload.val (decide (act = .mark)) := by rw [← T.mark]; exact table
  have arrived := T.arrived
  simp only [hold, Bool.false_eq_true, ite_false] at arrived
  obtain ⟨rfl, drops, quiet, pends, rfl, rfl⟩ := arrived
  rename' j => q
  have queues' : s'.queues.val = [q] := by rw [T.queues, pends, withCredit_same which]
  obtain ⟨linked, states3, queues3, ps', sp, rfl, wrote3, one3, same3, others3, inv', step, keeps, lengths'⟩ :=
    drop_emptied (by exact inv) (by exact read') queues' first drop
  replace wrote3 : states3.val = states.val.set slot.val { s' with queues := queues3 } := wrote3
  obtain ⟨yEq, rfl⟩ := ended
  have bit' : decide (act = .mark) = false := by cases act <;> first | rfl | cases hold
  have statesY : y.switch_states.val = x.switch_states.val.set slot.val { s' with queues := queues3 } := by
    rw [yEq]; change states3.val = _; rw [wrote3, statesT, List.set_set]
  have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
  have ordersY : y.switch_pfc_orders = x.switch_pfc_orders := by rw [yEq]
  have netY : y.image = x.image := by rw [yEq]
  rw [bit'] at table
  have unmarked : StoreProof.specOf StoreProof.storeView ps = packets x := table.trans (marking_false _ _)
  have M := moved_of (sentBits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
    (fun _ _ => by rw [yEq]) (by change queues3.val.length = 1; rw [one3]; rfl) real.single ordinary (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
    (by rw [yEq]) (drop_paths keeps rfl rfl (by rw [yEq]) (by rw [yEq]) (by rw [yEq]) unmarked) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
  have heldY := held_drop (node := ⟨a.target.val, .switch, slot.val⟩) rfl rfl read lone statesY (by rw [yEq]) one3 others3
  have rowN := row_after (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (bytes' := bytes)
    (orders := x.switch_pfc_orders) (orders' := x.switch_pfc_orders) (net := x.image) (slot := slot.val)
    (t := { s' with queues := queues3 }) (control := linked) lone one3 same3 rfl physical departed
  obtain ⟨recordsN, optionsN⟩ := records_drop (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
    (net := x.image) (slot := slot.val) lone
    (by rw [flat, F.id, ← queueR]; exact fun mem => F.absent (List.mem_append_left _ mem)) others3
  rw [recordsN, optionsN, flat] at rowN
  have new := M.new
  rw [bytesY, ordersY, netY, rowN] at new
  have step' : StoreSpec.drop (packets x) a.payload.val false =
      .ok (StoreProof.specOf StoreProof.storeView ps') := by
    rw [← F.id, ← marking_false (packets x) a.payload.val]
    rw [← F.id] at table
    rw [← F.id]
    exact (congrArg (StoreSpec.drop · e.descriptor.id.val false) table.symm).trans step
  have vEq : v' = v := alloc.vec.Vec.ext _ _ (by
    rw [T.byte']
    obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp T.byte
    rw [← eq, List.set_getElem_self])
  let rest1 : Kept := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
    arrived := s'.arrived_packets, dropped := s'.dropped_packets }
  refine ⟨_, {
      rest := rest1, wake := q.tx_ready_pending, place := none, seen := none, mark := false, rows := [] }, s.next_origin_seq,
    { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
      whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => (congrArg UScalar.val F.id : e.descriptor.id.val = _) ▸ heldY n p
      store := by rw [yEq]; exact inv'
      start := rfl
      row := ?_, batch := ⟨s.next_origin_seq, .nil ..⟩
      within := fun j eq => (by cases eq)
      marking := fun is => (by cases is)
      cutting := fun short => absurd rfl short
      waits := fun is => (by cases is)
      saves := fun short => absurd rfl short
      lengths := fun p _ stays => by
        have := lengths' p (by rw [yEq] at stays; exact stays)
        rw [yEq]
        exact this.trans (congrFun lengths p)
      names := fun c mem => (by cases mem)
      joins := fun is => (by cases is)
      ends := fun _ => ⟨_, step', by rw [yEq]⟩
      other := fun p ne _ => by rw [yEq]; exact drop_other step' ne
      sends := fun c mem => (by cases mem)
      alone := fun c mem => (by cases mem)
      good := port
      clock := ?_
      behind := F.behind
      lines := ⟨fun r control' eq is => ?_, F.lines.order, F.lines.controls⟩
      noted := noted goes rfl record still (by rw [yEq]; rfl) (by rw [T.kept, hold]; rfl) (T.mark.trans bit')
      wires := rfl }, ?_⟩
  · simp only [Landing.queue, queueR, bytesN, vEq, List.length_nil, Nat.add_zero, rest1, cursor, queues, byteR]
    rfl
  · simp only [Row.wire, Landing.waiting, queueR, busyR]
    exact ⟨clock.named, clock.valid, clock.tagged, clock.counted⟩
  · obtain rfl := List.singleton_inj.mp (queues.symm.trans eq)
    have is : pfcOf (unrecorded q.pfc) = some control' := is
    rw [pfcOf_unrecorded] at is
    rw [watched_free is] at which; cases which
  · simp only [creditedArrival, queueR, busyR, wakeR, queues, byteR, controlQ, T.byte,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.arrived =
        s.arrived_packets from rfl, T.counted,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.net = x.image from rfl,
      flowT, choice, hold, Bool.false_eq_true, ite_false,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.dropped =
        s.dropped_packets from rfl, drops, Option.map_some, rest1, Landing.bring]

/-- **An arrival at a port with credits does what `creditedArrival` says**: at FIFO, strict
    priority, WFQ, DRR and WRR, with tail drop and with the ECN ramp. -/
theorem credited_touched (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false) (owner : node.id = a.target)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (port : Funded HPCC image x.image R.rest)
    (suited : Suited image TRIM a.target.val R.rest) (goes : (factsOf e.descriptor).travels)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a e.descriptor before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (Funded HPCC image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (creditedArrival (HostArm.pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  obtain ⟨slot, zero, s, q, slotted, first, read, lone, credit, look, steps, _⟩ := arrival_steps real.whole (real.one ordinary) run
  have old := F.old
  rw [← slotted] at old
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans old)
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone, Row.queue, Row.busy, Row.wake, portRow]
  obtain ⟨c, which, told, _⟩ := port.1 _ queues
  have adm : QueueRole.Admitted q.drop_mark := show QueueRole.Admitted (erase q).drop_mark from port.2 _ queues
  replace which : creditOf q.pfc = some c := (creditOf_unrecorded _).symm.trans which
  replace told : Telemetric HPCC q.pfc := telemetric_unrecorded.mp told
  rw [credit_read told, which] at look
  obtain ⟨bit, run⟩ := steps (by cases same look; rfl)
  unfold scalar.switch.TransitionState.switch_credit_remote_arrival at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨depth, _, run⟩ := bound run
  obtain ⟨⟨r, w⟩, decide', run⟩ := bound run
  dsimp only at run
  replace run := passed run
  rcases run with ⟨⟨action, ad⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨s', j, c', f, act, place, rate, b, b', count, v, v', pending, T⟩ := lent_at read lone first which told adm (F.ways goes) decide'
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21⟩, ramp, run⟩ :=
    bound run
  have log1 : Traced w
      (⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21⟩ : Rust) := by
    split at ramp
    · obtain ⟨z, observe, ramp⟩ := bound ramp
      have log := ramped observe
      cases same ramp
      exact log
    · cases same ramp
      exact .refl _
  obtain ⟨⟨r, z3⟩, record, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  clear ramp
  cases hold : QueueSpec.kept act with
  | true =>
    simp only [T.kept, hold, ite_true] at run
    exact credited_kept real ordinary owner F port suited goes slotted first read lone which T log1 record hold run
  | false =>
    simp only [T.kept, hold, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r, z4⟩, drop, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    have quiet : ad.wake = .None := by
      have := T.arrived
      simp only [hold, Bool.false_eq_true, ite_false] at this
      exact this.2.2.1
    rw [quiet] at run
    obtain ⟨_, ends⟩ := Prod.mk.inj (same run)
    obtain ⟨yEq, same'⟩ := Prod.mk.inj ends
    exact credited_dropped real ordinary owner F port suited goes slotted first read lone which T log1 record hold drop ⟨yEq.symm, same'.symm⟩

end DispatchProof.SwitchArrive
