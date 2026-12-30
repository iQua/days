import Proof.Dispatch.SwitchGate

/-! # An arrival that joins the high FIFO of its port

A port that trims puts feedback, headers and the packets that it cuts into this FIFO. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf)
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
  {good : Kept → Prop} {HPCC SPRAY TRIM : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

/-- **A packet that joins the high FIFO does what `arrival` says.** -/
theorem raised_touched (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    (F : Facing SPRAY x.image good fix x a node.state_slot.val R e) (bare : Bare R.rest) (steady : Steady HPCC R.rest)
    (suited : Suited image TRIM a.target.val R.rest) (goes : (factsOf e.descriptor).travels)
    {slot : Usize} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    (slotted : slot.val = node.state_slot.val) (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    {w z z' : Rust} {s' : RustTime.image.SwitchState} {q' : RustTime.image.SwitchQueueState} {port port' : trim.TrimQueueState}
    {cut : Option U64} {o : scalar.pfc.egress.Admission} {place : scalar.queue.Place} {rate b count : U64} {v v' : alloc.vec.Vec U64}
    (T : Raised x w node a e.descriptor slot.val s s' q q' port port' cut o place rate b count v v')
    (traced : Traced w z) (record : scalar.switch.TransitionState.record_admission TRIM z node.id a e.descriptor o = ok (.Ok (), z'))
    (run : scalar.switch.TransitionState.publish_switch_children z' slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (fun kept => Bare kept ∧ Steady HPCC kept) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      (arrival R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e.sourceTime, e.descriptor)) a seq).map
        (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) = some l := by
  rw [← slotted] at F ⊢
  obtain rfl : row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s = R :=
    Option.some.inj ((row_at read).symm.trans F.old)
  have queueR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).queue =
      (waitingPackets q).map (·.val) := by simp [row, lone]
  have busyR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).busy =
      q.in_service.map (·.val) := by simp [row, lone]
  have wakeR : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).wake =
      q.tx_ready_pending := by simp [row, lone]
  have queues : (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  obtain ⟨noPfc, noCredit, noOrder⟩ := bare _ queues
  obtain ⟨_, _, unstamped⟩ := steady _ queues
  obtain ⟨plain, _, cuts⟩ := suited _ queues
  have trims := T.trims
  have trims' : trimOf (erase q).pfc = some (highView port) := by simp only [erase, trimOf_unrecorded, trims, Option.map_some]
  obtain rfl : TRIM = true := by
    cases TRIM
    · rw [(plain rfl).2] at trims'; cases trims'
    · rfl
  have unstamped : ∀ wfq, q.scheduler ≠ .WeightedFairQueue wfq := unstamped (by rw [trims']; simp)
  -- The packet in the table, and its record.
  let d := reshaped x.image q.egress_link e.descriptor cut
  have facts := T.cuts
  have answer := T.answer
  obtain ⟨states, bytes, ps, rfl⟩ := T.frame
  obtain ⟨log1, still⟩ := traced
  have packetsZ : z.packets = ps := by obtain ⟨_, _, _, _, _, _, rfl⟩ := log1; rfl
  have named' : e.descriptor.id.val = a.payload.val := congrArg UScalar.val F.id
  have stored : packets x e.descriptor.id.val = some e := by rw [named']; exact F.stored
  obtain ⟨inv, table, saves, lengths, becomes, log, books⟩ : StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreProof.specOf StoreProof.storeView ps = (packets x).put a.payload.val { e with descriptor := d } ∧
      (cut ≠ none → saved ps a.payload.val =
        if e.resident.transmitters = 0 then saved x.packets a.payload.val else UScalar.cast .U32 e.descriptor.size_bytes) ∧
      (∀ p, p ≠ a.payload.val ∨ cut = none → saved ps p = saved x.packets p) ∧
      (∀ l : Landing Kept, l.mark = false → l.shortened = cut → l.Becomes image x.image e.descriptor d) ∧ Logged z z' ∧
      ∀ l : Landing Kept, l.place.isSome = true → l.mark = false → l.shortened = cut →
        Completion.Wrote (l.notes a e.descriptor) x z' := by
    rw [answer] at record
    cases cut with
    | none =>
      have record := admission_decided (by simp) record
      obtain rfl : ps = x.packets := facts
      refine ⟨real.store, ?_, fun no => absurd rfl no, fun _ _ => rfl, ?_, unmarked_logged record, ?_⟩
      · funext p
        unfold StoreSpec.Map.put
        split
        · rename_i eq; rw [eq]; exact F.stored
        · rfl
      · intro l mark whole
        simp only [Landing.Becomes, whole, mark, Bool.or_false]; rfl
      · intro l placed mark whole
        exact noted goes whole record still rfl placed.symm mark.symm
    | some size =>
      obtain ⟨least, change⟩ := facts
      have change : Cut x.image q.egress_link e.descriptor x.packets ps (.Trimmed size) := change
      obtain ⟨shape, inv, table, saves, lengths⟩ := cut_stored real.store stored rfl change
      rw [named'] at table saves lengths
      have now : packets z e.descriptor.id.val = some { e with descriptor := d } := by
        change StoreProof.specOf StoreProof.storeView z.packets _ = _
        rw [packetsZ, table, named']; simp [StoreSpec.Map.put]; rfl
      obtain ⟨books, log⟩ := admission_cut (e := { e with descriptor := d }) (packetsZ ▸ inv) rfl (by rfl) now record
      have sized : d.size_bytes = size := by
        obtain ⟨⟨_, _, _, eq⟩, _⟩ := shape
        exact congrArg RustTime.image.PacketDescriptor.size_bytes eq
      refine ⟨inv, table, fun _ => saves, fun p other => lengths p (other.resolve_right (by simp)), ?_, log, ?_⟩
      · intro l _ short
        simp only [Landing.Becomes, short]
        obtain ⟨t, setting, eq⟩ := cuts _ trims'
        exact ⟨shape, t, setting, by rw [eq]; exact least⟩
      · intro l placed mark short
        have one := books.frame still rfl
        have shapeN : l.notes a e.descriptor = [.cut e.descriptor a.key size] := by
          obtain ⟨⟨_, _, kind, _⟩, _⟩ := shape
          simp only [Landing.notes, kind, kindOf, short]
        rw [shapeN, ← sized]
        exact one
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log1
  obtain ⟨_, _, _, _, _, _, rfl⟩ := log
  rw [answer] at run
  have fits' : slot.val < x.switch_states.val.length := (List.getElem?_eq_some_iff.mp read).1
  have statesT : states.val = x.switch_states.val.set slot.val s' := T.states
  have bytesT : bytes.val = x.switch_queue_bytes.val.set slot.val v' := T.bytes'
  have read' : states.val[slot.val]? = some s' := by rw [statesT]; exact List.getElem?_set_self fits'
  obtain ⟨queue1, arrived1, dropped1, shape⟩ := T.state
  have physical : s'.physical_switch = s.physical_switch := by rw [shape]
  have departed : s'.departed_packets = s.departed_packets := by rw [shape]
  have cursor : s'.next_origin_seq = s.next_origin_seq := by rw [shape]
  have vEq : v' = v := alloc.vec.Vec.ext _ _ (by
    rw [T.byte']
    obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp T.byte
    rw [← eq, List.set_getElem_self])
  have fitsB : slot.val < x.switch_queue_bytes.val.length := (List.getElem?_eq_some_iff.mp T.bytes).1
  have bytesN : bytes.val[slot.val]? = some v := by rw [bytesT, vEq]; exact List.getElem?_set_self fitsB
  have bytesO : ∀ i, i ≠ slot.val → bytes.val[i]? = x.switch_queue_bytes.val[i]? := fun i ne => by
    rw [bytesT]; exact List.getElem?_set_ne (Ne.symm ne)
  have byteR : (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.bytes =
      some v := T.bytes
  obtain ⟨last, states2, emit, yEq, wrote⟩ := published_wake (by exact read') run
  have after := T.after
  have control : q'.pfc = withPort q.pfc port' := by rw [after]
  have busyQ : q'.in_service = q.in_service := by rw [after]
  have wakeQ : q'.tx_ready_pending = (q.tx_ready_pending || rouses q) := by rw [after]
  have schedQ : q'.scheduler = q.scheduler := by rw [after]
  have erased : erase q' = { erase q with pfc := withPort (erase q).pfc (highView port') } := by
    rw [after]; simp only [erase, unrecorded_withPort]
  let h := (high q.pfc).length
  have highQ : high q.pfc = port.high.contents := by rw [high_trim, trims]; rfl
  have high' : high q'.pfc = high q.pfc ++ [e.descriptor.id] := by
    rw [high_trim, control, trimOf_withPort trims, highQ, ← T.joins]; rfl
  have within : h ≤ ((waitingPackets q).map (·.val)).length := by
    rw [List.length_map, waitingPackets, List.length_append]; exact Nat.le_add_right _ _
  have contentsN : (waitingPackets q').map (·.val) = ((waitingPackets q).map (·.val)).insertIdx h a.payload.val := by
    have data : q'.queue = q.queue := by rw [after]
    rw [← named', ← List.map_insertIdx]
    refine congrArg _ ?_
    rw [waitingPackets, high', data, waitingPackets, insert_end, List.append_assoc]; rfl
  have statesY : y.switch_states.val = x.switch_states.val.set slot.val { s' with next_origin_seq := last } := by
    rw [yEq]; change states2.val = _; rw [wrote]; change states.val.set _ _ = _; rw [statesT, List.set_set]
  have bytesY : y.switch_queue_bytes = bytes := by rw [yEq]
  have tableY : packets y = (packets x).put a.payload.val { e with descriptor := d } := by rw [yEq]; exact table
  have M := moved_of (sentBits := fix.sent) read statesY (by rw [bytesY]; exact bytesO)
    (fun _ _ => by rw [yEq]) (by change s'.queues.val.length = 1; rw [T.queues]; rfl) real.single (by rw [yEq]) (by rw [yEq]) (by rw [yEq])
    (by rw [yEq]) (.of (by rw [yEq]) (by rw [yEq])) ⟨by rw [yEq], by rw [yEq], by rw [yEq]⟩
  obtain ⟨recordsQ, optionsQ⟩ := sides_withPort q.pfc port'
  have heldY : ∀ m k, HostArm.held y m k = HostArm.held x m k := fun m k =>
    HostArm.held_switch read statesY (by rw [yEq])
      (fun _ _ => by simp only [T.queues, lone, List.head?_cons, Option.bind_some, control, recordsQ])
      (fun _ _ => by simp only [T.queues, lone, List.head?_cons, Option.bind_some, control, optionsQ])
  have rowN := row_after (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (bytes' := bytes)
    (orders := x.switch_pfc_orders) (orders' := x.switch_pfc_orders) (net := x.image) (slot := slot.val)
    (t := { s' with next_origin_seq := last }) (control := q'.pfc) lone T.queues rfl busyQ physical departed
  obtain ⟨recordsN, optionsN⟩ := records_join (i := h) (sentBits := fix.sent) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
    (net := x.image) read lone F.record within (control ▸ recordsQ) (control ▸ optionsQ)
  rw [← contentsN] at recordsN optionsN
  rw [recordsN, optionsN] at rowN
  have ordersY : y.switch_pfc_orders = x.switch_pfc_orders := by rw [yEq]
  have netY : y.image = x.image := by rw [yEq]
  have new := M.new
  rw [bytesY, ordersY, netY, rowN] at new
  obtain ⟨batch, count'⟩ := wake_batch F.phase (by simp [empty]) (by
    intro p is
    replace is : (if rouses q = true then some a.payload else none) = some p := is
    split at is
    · exact (Option.some.inj is).symm
    · cases is) emit
  have token : (if rouses q = true then some a.payload else none).isSome = rouses q := by cases rouses q <;> rfl
  rw [token, cursor] at batch count'
  let rest1 : Kept := { (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest with
    queues := [erase q'], arrived := s'.arrived_packets, bytes := some v
    records := brought (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.records
      a.payload.val (fix.carried a.payload.val a.target.val).1
    options := brought (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.options
      a.payload.val (fix.carried a.payload.val a.target.val).2 }
  have noWfq : wfqOf rest1 = none := by
    cases which : wfqOf rest1 with
    | none => rfl
    | some wfq => exact absurd (schedQ ▸ (wfqOf_one (kept := rest1) (q := q') rfl).mp which) (unstamped wfq)
  have mix := F.lines.controls _ queues
  have headersN : SwitchArm.headers rest1 = h + 1 := by
    rw [headers_erase (kept := rest1) (q := q') rfl, high', List.length_append]; rfl
  have headersR : SwitchArm.headers (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest = h :=
    headers_erase queues
  let l : Landing Kept := {
    rest := rest1, wake := q.tx_ready_pending || rouses q, place := some h
    seen := some (e.sourceTime, { d with ecn_marked := false }), mark := false
    rows := if rouses q then [Host.wake a s.next_origin_seq] else [], shortened := cut }
  have idD : d.id = e.descriptor.id := by
    simp only [d, reshaped]; split <;> rfl
  have flowD : d.flow = e.descriptor.flow := by
    simp only [d, reshaped]; split <;> rfl
  refine ⟨_, l, s.next_origin_seq,
    { old := M.old, own := new, single := M.single, hosts := by rw [yEq], segments := by rw [yEq], timers := M.timers
      whole := M.whole, net := M.net, paths := M.paths, calm := M.calm, records := fun n p => .inl (heldY n p)
      store := by rw [yEq]; exact inv
      start := rfl
      row := ?_, batch := ⟨last, batch⟩
      within := fun j eq => by cases eq; rw [queueR]; exact within
      marking := fun is => (by cases is)
      cutting := fun _ => rfl
      waits := fun _ => goes
      joins := fun _ => ⟨d, becomes l rfl rfl, by rw [tableY]; simp [StoreSpec.Map.put], rfl⟩
      saves := fun short => by rw [yEq]; exact saves short
      lengths := fun p other _ => by rw [yEq]; exact lengths p other
      ends := fun no => (by cases no)
      other := fun p ne _ => by rw [tableY]; simp [StoreSpec.Map.put, ne]
      sends := fun c mem => .inl (by
        change c ∈ (if rouses q then _ else _) at mem
        split at mem
        · obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl, rfl, rfl⟩
        · cases mem)
      names := fun c mem _ => .inl (by
        change c ∈ (if rouses q then _ else _) at mem
        split at mem
        · obtain rfl := List.mem_singleton.mp mem
          rw [queueR]
          exact (List.mem_insertIdx within).mpr (.inl rfl)
        · cases mem)
      alone := fun c mem d _ came => by
        change c ∈ (if rouses q then _ else _) at mem
        split at mem
        · obtain rfl := List.mem_singleton.mp mem; rcases came with k | k <;> cases k
        · cases mem
      good := bare_after (kept' := rest1) queues rfl (by rw [control]; exact pfcOf_withPort _ _) (by rw [control]; exact creditOf_withPort _ _)
        (by rw [control]; exact intOf_withPort _ _) (fun _ => by rw [trims]; simp) (by rw [after])
        (fun wfq kind => ⟨wfq, schedQ ▸ kind⟩) rfl ⟨bare, steady⟩
      clock := ?_
      behind := fun wfq which => by rw [show wfqOf l.rest = none from noWfq] at which; cases which
      lines := ⟨fun r ctl eq which => ?_, ?_, fun r eq => ?_⟩
      noted := (books l rfl rfl rfl).frame rfl (by rw [yEq]; rfl)
      wires := ?_ }, ?_⟩
  · simp only [Landing.queue, queueR, contentsN, wakeQ, bytesN, T.drops, l, rest1]
    rw [count']
    congr 1
    cases rouses q <;> rfl
  · have := clock_join (kept' := rest1) (i := h) (stamp := e.sourceTime)
      (d := { d with ecn_marked := false }) (packet := e.descriptor) (now := a.key.time_ns) F.clock
      (seenIn_length _ _) (by rw [queueR]; exact within) (by rw [F.id]; exact F.absent) idD flowD (.inl noWfq)
    rw [F.id] at this
    simp only [Row.wire, Landing.waiting, contentsN, l]
    simp only [queueR] at this ⊢
    exact this
  · obtain rfl := List.singleton_inj.mp eq
    have free : pfcOf (unrecorded q'.pfc) = none := by
      rw [pfcOf_unrecorded, control, pfcOf_withPort, ← pfcOf_unrecorded]; exact noPfc
    exact absurd (free.symm.trans which) (by simp)
  · have order := F.lines.order
    rw [behind, headersR] at order
    change InOrder rest1 (behind rest1 ((seenIn x _).insertIdx h _))
    rw [behind, headersN, drop_insert_high _ _ _ (by rw [seenIn_length, queueR]; exact within)]
    exact order.leave (.refl _) (.of (by simp only [rest1, queues, List.map_cons, List.map_nil]; rw [show (erase q').scheduler = _ from schedQ]; rfl) _)
  · obtain rfl := List.singleton_inj.mp eq
    rw [show (erase q').pfc = unrecorded q'.pfc from rfl, compatible_unrecorded, control]
    exact compatible_withPort trims port' (compatible_unrecorded _ |>.mp mix)
  · have tuned := tuningOf_withPort (q' := q') trims T.config (by rw [after]) control
    simp only [HostArm.wiresOf, l, rest1, queues, List.map_cons, List.map_nil, tuningOf_erase, tuned]
    simp only [erase, unrecorded_isSome, control]
    rw [show q'.egress_link = q.egress_link by rw [after]]
    congr 2
    have : (withPort q.pfc port').isSome = q.pfc.isSome := by rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    rw [this]
  · have gates := gate_erase T.gates
    rw [← decides_shipped queues T.size] at gates
    have quietB : (q.in_service.map (·.val)).isNone = q.in_service.isNone := by cases q.in_service <;> rfl
    have found : gate (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.net (erase q)
      (decides (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest (erase q) b
        (behind (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest
          (seenIn x ((waitingPackets q).map (·.val)))).length e.descriptor a) e.descriptor = some (.high (highView port') cut) := gates
    simp only [arrival, queueR, busyR, wakeR, queues, byteR, T.byte,
      show (SwitchArm.row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot.val s).rest.arrived =
        s.arrived_packets from rfl, T.counted, found, headersR, quietB, ← erased]
    rfl

end DispatchProof.SwitchArrive
