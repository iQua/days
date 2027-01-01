import Proof.Dispatch.SwitchTook
import Proof.Dispatch.CreditChoice
import Proof.RoundRobin.Drain

/-! # `switch_tx_ready` at a round-robin port

DRR and WRR choose among all the packets of the queue, so the packet that
leaves may stand behind others. `round_took` proves the effect of the call at a
port without PFC or credits. HPCC may be on or off. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

abbrev Kind := model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q)

/-! ## The specification -/

/-- The service that the discipline grants next, over all waiting packets. -/
def turn (kept : Kept) (seen : List Seen) : Option RoundSpec.Service :=
  match kept.queues with
  | [q] =>
    match roundOf q.scheduler with
    | none => none
    | some state =>
      match RoundSpec.choose state ((descriptors seen).map RoundProof.packet)
          ((descriptors seen).map RoundProof.packet) with
      | .ok service => service
      | .error _ => none
  | _ => none

open Classical in
/-- The scheduler that holds the round-robin state `state`. There is at most one. -/
noncomputable def installed (kind : Kind) (state : RoundSpec.State) : Kind :=
  if h : ∃ k, roundOf k = some state then h.choose else kind

/-- **A round-robin port.** The packet that the specification selects leaves,
    and the scheduler goes on from the specification's next state. -/
noncomputable def rounds : Policy where
  pick kept queue seen := (turn kept seen).map fun service => queue.idxOf service.selected.id
  start kept seen i _ :=
    match kept.queues, turn kept seen with
    | [q], some service =>
      { leaving kept seen i with queues := [{ q with scheduler := installed q.scheduler service.after }] }
    | _, _ => leaving kept seen i

/-- A round-robin discipline, and no PFC or credits. A port without PFC has no class order. -/
def Turning (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → pfcOf q.pfc = none ∧ creditOf q.pfc = none ∧ servesHead q = false ∧
    kept.order = none

theorem values_injective {a b : alloc.vec.Vec U64} (same : RoundProof.values a = RoundProof.values b) :
    a = b :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) same)

theorem round_injective {k k' : Kind} {state : RoundSpec.State} (left : roundOf k = some state)
    (right : roundOf k' = some state) : k = k' := by
  have both := left.trans right.symm
  cases k <;> cases k' <;>
    simp only [roundOf, reduceCtorEq, Option.some.injEq, RoundProof.drrState, RoundProof.wrrState,
      RoundProof.profile, RoundSpec.State.mk.injEq, false_and] at left right both
  all_goals
    obtain ⟨_, one, two, three⟩ := both
    rename_i s t
    cases s; cases t
    cases values_injective one
    cases values_injective three
    cases UScalar.eq_of_val_eq two
    rfl

theorem installed_eq {k k' : Kind} {state : RoundSpec.State} (after : roundOf k' = some state) :
    installed k state = k' := by
  unfold installed
  split
  · rename_i some'; exact round_injective some'.choose_spec after
  · rename_i none'; exact absurd ⟨k', after⟩ none'

/-! ## The candidates -/

theorem resident_read {x : Rust} {i : event.PayloadId} {d : image.PacketDescriptor} (here : Stands x i d) :
    scalar.resident_packet x.packets i = ok (.Ok d) := by
  obtain ⟨_, r, get, eq⟩ := here
  unfold scalar.resident_packet
  rw [show packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
    scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets i = ok (some r) from get, ← eq]
  simp [core.option.Option.map, core.option.Option.ok_or,
    scalar.resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once]

/-- The entry of a queued packet holds its descriptor. -/
theorem stands_entry {x : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    {i : event.PayloadId} {d : image.PacketDescriptor} (here : Stands x i d)
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x i.val = some e) : e.descriptor = d := by
  obtain ⟨_, r, get, eq⟩ := here
  have read := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
    StoreProof.reads x.packets inv i
  simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, Option.map_eq_some_iff] at stored
  obtain ⟨r', found, rfl⟩ := stored
  rw [found] at read
  obtain rfl := Option.some.inj (same (get.symm.trans read))
  exact eq

abbrev readPacket :=
  scalar.switch.unpaused_packets.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultPacketDescriptorExecutionError
abbrev readClass :=
  scalar.switch.unpaused_packets.closure_1.Insts.CoreOpsFunctionFnPairFlowIdPacketKindResultUsizeExecutionError

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {a : α} (run : alloc.vec.Vec.push v a = ok w) :
    w.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

/-- Without PFC every waiting packet competes, at its own position. -/
theorem competing {x : Rust} {left right : Slice event.PayloadId} {ds : List image.PacketDescriptor}
    (all : List.Forall₂ (Stands x) (left.val ++ right.val) ds)
    {slots : alloc.vec.Vec (Usize × Usize)} {found : alloc.vec.Vec image.PacketDescriptor}
    {e : scalar.pfc.order.Eligible} (i : Usize) (within : i.val ≤ ds.length)
    (places : slots.val.map (·.1.val) = List.range i.val)
    (run : scalar.pfc.order.candidates_loop setOps readPacket readClass none x.packets () left right
      slots found i = ok (.Ok e)) :
    e.packets.val = found.val ++ ds.drop i.val ∧ e.slots.val.map (·.1.val) = List.range ds.length := by
  have size := all.length_eq
  rw [scalar.pfc.order.candidates_loop.eq_def] at run
  dsimp only at run
  obtain ⟨total, add, run⟩ := bound run
  have sum : total.val = left.val.length + right.val.length := by
    have := UScalar.add_equiv (Slice.len left) (Slice.len right)
    rw [add] at this
    simpa using this.2.1
  split at run
  · rename_i more
    have inside : i.val < (left.val ++ right.val).length := by
      rw [List.length_append, ← sum]; exact more
    rw [PfcControl.Switch.at_refines _ _ _ i inside, bind_ok] at run
    have here := (List.forall₂_iff_get.mp all).2 i.val inside (size ▸ inside)
    simp only [List.get_eq_getElem] at here
    obtain ⟨r, read, run⟩ := bound run
    have read : scalar.resident_packet x.packets _ = ok r := read
    cases same (read.symm.trans (resident_read here))
    kept run
    obtain ⟨c, class', run⟩ := bound run
    cases same class'
    kept run
    obtain ⟨b, opens, run⟩ := bound run
    have opens : b = true := by simpa [scalar.pfc.order.open] using opens.symm
    subst opens
    simp only [ite_true] at run
    obtain ⟨⟨slots', found'⟩, both, run⟩ := bound run
    obtain ⟨s', one, both⟩ := bound both
    obtain ⟨f', two, both⟩ := bound both
    cases same both
    obtain ⟨j, step, run⟩ := bound run
    have moved : j.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [step] at this
      simpa using this.2.1
    obtain ⟨rest, slots''⟩ := competing all j (by rw [moved, ← size]; exact inside)
      (by rw [pushed one, List.map_append, places, moved, List.range_succ]; rfl) run
    refine ⟨?_, slots''⟩
    rw [rest, pushed two, moved, List.append_assoc]
    congr 1
    exact (List.drop_eq_getElem_cons (size ▸ inside)).symm
  · rename_i less
    cases same run
    have done : ds.length ≤ i.val := by
      rw [← size, List.length_append, ← sum]
      exact Nat.le_of_not_lt less
    have at' : i.val = ds.length := Nat.le_antisymm within done
    exact ⟨by rw [List.drop_eq_nil_of_le done, List.append_nil], by rw [places, at']⟩
termination_by (left.val ++ right.val).length - i.val
decreasing_by omega

/-! ## The commit -/

/-- A start at a port without PFC removes the packet and charges its bytes. -/
theorem opened {Fair T : Type} {K : Type} {lanes : scalar.pfc.order.Lane K}
    {find : core.ops.function.Fn T event.PayloadId (Option event.FlowId)}
    {parent : event.Event} {id : U64} {sel : scalar.PfcSelection} {b b' : scalar.pfc.egress.Buffer K}
    {queue left : Library.Ids} {busy busy' : Option event.PayloadId} {payload : event.PayloadId} {update}
    (unmonitored : b.ingresses.val = []) (unordered : b.order = none)
    (run : scalar.pfc.egress.start lanes Library.queueOps
      (scalar.round_robin.serve.closure.Insts.CoreOpsFunctionFnOncePairShared5QPayloadIdResultTupleExecutionError
        Fair lanes Library.queueOps find) parent id sel b queue busy () =
      ok (.Ok (payload, update), b', left, busy')) :
    queue.contents[sel.position.val]? = some payload ∧
      left.contents = queue.contents.eraseIdx sel.position.val ∧ busy' = some payload ∧
      update = (none, none) ∧ b'.order = none ∧
      U64.checked_sub b.bytes sel.packet.size_bytes = some b'.bytes := by
  unfold scalar.pfc.egress.start at run
  obtain ⟨⟨o, q1⟩, take, run⟩ := bound run
  simp only [
    alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.remove,
    alloc.collections.vec_deque.VecDeque.remove] at take
  cases at' : queue.contents[sel.position.val]? with
  | none =>
    simp only [at'] at take
    cases same take
    obtain ⟨_, no, run⟩ := bound run
    cases same no
    stopped run
  | some first =>
  simp only [at'] at take
  cases same take
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  obtain ⟨⟨o1, back⟩, watch, run⟩ := bound run
  have watch : o1 = none := by
    unfold scalar.pfc.egress.monitor at watch
    obtain ⟨place, locate, watch⟩ := bound watch
    have none' : place = none := by
      cases link : sel.incoming_link with
      | none => rw [link] at locate; exact (same locate).symm
      | some l =>
        rw [link] at locate
        have locate : scalar.pfc.egress.locate b.ingresses l = ok place := locate
        unfold scalar.pfc.egress.locate at locate
        rw [scalar.pfc.egress.locate_loop.eq_def] at locate
        have zero : ¬(0#usize < Slice.len b.ingresses) := by
          simp [UScalar.lt_equiv, unmonitored]
        simp only [zero, ite_false] at locate
        exact (same locate).symm
    subst none'
    cases same watch; rfl
  subst watch
  obtain ⟨t, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, yes, run⟩ := bound run
  cases same yes
  kept run
  simp only [lift, bind_ok] at run
  cases less : U64.checked_sub b.bytes sel.packet.size_bytes with
  | none => rw [less] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some n =>
  rw [less] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  rw [unordered] at run
  cases same run
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `entry_mut` at a port without a class order lends nothing and changes nothing. -/
theorem unlisted {orders : Option scalar.PfcClassOrders} {slot queue : Usize} {o back}
    (absent : orderAt orders slot.val queue.val = none)
    (run : scalar.PfcClassOrders.entry_mut orders slot queue = ok (o, back)) :
    o = none ∧ back none = orders := by
  unfold scalar.PfcClassOrders.entry_mut at run
  cases orders with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some map =>
    dsimp only at run
    obtain ⟨⟨o', back'⟩, get, run⟩ := bound run
    cases same run
    unfold alloc.collections.btree.map.BTreeMap.get_mut at get
    obtain ⟨found, split, get⟩ := bound get
    have none' : found = none := by
      have look : (map.entries.find? fun e => e.1.1.val = slot.val ∧ e.1.2.val = queue.val) = none := by
        simpa [orderAt] using absent
      clear get
      revert found
      generalize map.entries = es at look
      induction es with
      | nil => intro found split; exact (same split).symm
      | cons e es ih =>
        intro found split
        obtain ⟨⟨a, b⟩, v⟩ := e
        have all := List.find?_eq_none.mp look
        have here := all _ (List.mem_cons_self ..)
        have rest := List.find?_eq_none.mpr fun e inside => all e (List.mem_cons_of_mem _ inside)
        have step : (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp (slot, queue) (a, b) =
            ok ((compare slot.val a.val).then (compare queue.val b.val)) := by
          simp only [Pair.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp, bind_ok]
          cases compare slot.val a.val <;> rfl
        rw [Entries.split, show (core.borrow.Borrow.Blanket (Usize × Usize)).borrow (a, b) =
          ok (a, b) from rfl, bind_ok, step, bind_ok] at split
        have no : (compare slot.val a.val).then (compare queue.val b.val) ≠ .eq := by
          intro eq
          rw [Ordering.then_eq_eq, Nat.compare_eq_eq, Nat.compare_eq_eq] at eq
          exact here (by simp only [decide_eq_true_eq]; exact ⟨eq.1.symm, eq.2.symm⟩)
        cases order : (compare slot.val a.val).then (compare queue.val b.val) with
        | eq => exact absurd order no
        | lt =>
          rw [order] at split
          obtain ⟨f, deeper, split⟩ := bound split
          obtain rfl := ih rest f deeper
          exact (same split).symm
        | gt =>
          rw [order] at split
          obtain ⟨f, deeper, split⟩ := bound split
          obtain rfl := ih rest f deeper
          exact (same split).symm
    subst none'
    cases same get
    exact ⟨rfl, rfl⟩

/-- The flow of a waiting packet, as the drain asks for it. -/
theorem flows_read {HPCC SPRAY : Bool} {x : Rust} {ids : List event.PayloadId}
    {ds : List image.PacketDescriptor} (all : List.Forall₂ (Stands x) ids ds) :
    RoundProof.Reads (scalar.switch.TransitionState.serve_round_robin.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId
      HPCC SPRAY) x.packets (ds.map RoundProof.packet) := by
  intro p mem id eq
  obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  obtain ⟨named, r, get, desc⟩ := (List.forall₂_iff_get.mp all).2 i (all.length_eq ▸ fits) fits
  simp only [List.get_eq_getElem] at named get desc
  have own : id = ids[i]'(all.length_eq ▸ fits) := by
    rw [← named]; exact UScalar.eq_of_val_eq eq
  refine ⟨r.descriptor.flow, ?_, by rw [desc]; rfl⟩
  change scalar.switch.TransitionState.serve_round_robin.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call
    (HPCC := HPCC) (SPRAY := SPRAY) x.packets id = _
  unfold scalar.switch.TransitionState.serve_round_robin.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call
  rw [own, show packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
    scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets _ = ok (some r) from get, bind_ok]
  simp [core.option.Option.map,
    scalar.switch.TransitionState.serve_round_robin.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ResidentPacketFlowId.call_once]

/-- A successful commit: the packet leaves, its bytes are charged, and the
    drain finishes the scheduler's step. -/
theorem committed_round {Fair T : Type} {find : core.ops.function.Fn T event.PayloadId (Option event.FlowId)}
    {ctx : T} {parent : event.Event} {id : U64} {kind after : model.SchedulerKind Fair}
    {eligible : scalar.pfc.order.Eligible} {choice : scalar.round_robin.Choice} {incoming}
    {b b' : scalar.pfc.egress.Buffer Ring} {queue left : Library.Ids} {busy' : Option event.PayloadId}
    {service : scalar.round_robin.Service} (unmonitored : b.ingresses.val = []) (unordered : b.order = none)
    (run : scalar.round_robin.serve ringOps Library.queueOps find parent id kind eligible choice incoming b
      queue none ctx = ok (.Ok service, after, b', left, busy')) :
    ∃ place c d, eligible.slots.val[choice.rank.val]? = some (place, c) ∧
      eligible.packets.val[choice.rank.val]? = some d ∧
      queue.contents[place.val]? = some service.payload ∧
      left.contents = queue.contents.eraseIdx place.val ∧ busy' = some service.payload ∧
      service.packet = d ∧ service.update = (none, none) ∧ b'.order = none ∧
      U64.checked_sub b.bytes d.size_bytes = some b'.bytes ∧
      scalar.round_robin.drain Library.queueOps find kind left ctx = ok after := by
  unfold scalar.round_robin.serve at run
  obtain ⟨sel, win, run⟩ := bound run
  unfold scalar.pfc.order.Eligible.winner at win
  obtain ⟨⟨place, c⟩, slot, win⟩ := bound win
  obtain ⟨d, packet, win⟩ := bound win
  cases same win
  obtain ⟨⟨started, b1, q1, busy1⟩, start, run⟩ := bound run
  dsimp only at run
  cases started with
  | Err e =>
    obtain ⟨_, _, run⟩ := bound run
    stopped run
  | Ok val =>
  obtain ⟨payload, update⟩ := val
  obtain ⟨at', gone, rfl, rfl, order, less⟩ := opened unmonitored unordered start
  simp only [core.option.Option.is_some] at run
  obtain ⟨final, drain, run⟩ := bound run
  kept run
  obtain ⟨row, _, run⟩ := bound run
  cases same run
  exact ⟨place, c, d, looked slot, looked packet, at', gone, rfl, rfl, rfl, order, less, drain⟩

/-! ## The whole call -/

theorem served_round {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {s : image.SwitchState} {q : image.SwitchQueueState}
    {served : Option scalar.switch.ServedPacket}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q)
    (low : high q.pfc = []) (noPfc : pfcOf q.pfc = none) (fair : servesHead q = false)
    (unordered : orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val = none)
    (unique : (q.queue.contents.map (·.val)).Nodup)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (run : scalar.switch.TransitionState.serve_round_robin HPCC SPRAY x node parent port =
      ok (.Ok served, y)) :
    let packets := (descriptors (seenOf x q.queue.contents)).map RoundProof.packet
    ∃ state, roundOf q.scheduler = some state ∧ q.in_service = none ∧
      ((served = none ∧ RoundSpec.choose state packets packets = .ok none) ∨
        ∃ service, RoundSpec.choose state packets packets = .ok (some service)) ∧
      ∀ service, RoundSpec.choose state packets packets = .ok service →
        ServingAt port.queue_slot.val SPRAY x y port.state_slot.val s q port.egress_link
          (service.map fun v => (q.queue.contents.map (·.val)).idxOf v.selected.id)
          (fun _ u q' => u = (none, none) ∧ y.switch_pfc_orders = x.switch_pfc_orders ∧ ∃ v, service = some v ∧ roundOf q'.scheduler = some v.after ∧
            q' = { q with queue := q'.queue, in_service := q'.in_service, tx_ready_pending := false
                          scheduler := q'.scheduler }) served := by
  intro waiting
  obtain ⟨ds, all, seen⟩ := standing store named
  have waits : waiting = ds.map RoundProof.packet := by
    change (descriptors _).map _ = _
    rw [seen, erased]
  obtain ⟨which, shares, counts, turn, kindEq⟩ : ∃ which shares counts turn,
      q.scheduler = RoundProof.wrap _ which shares counts turn := by
    unfold servesHead at fair
    cases kind : q.scheduler with
    | DeficitRoundRobin t => exact ⟨.drr, _, _, _, rfl⟩
    | WeightedRoundRobin t => exact ⟨.wrr, _, _, _, rfl⟩
    | _ => simp [kind] at fair
  have profiled : ∀ (a b : alloc.vec.Vec U64) (c : U64),
      roundOf (RoundProof.wrap _ which a b c) = some (RoundProof.profile which a b c) := by
    intro a b c; cases which <;> rfl
  refine ⟨_, by rw [kindEq]; exact profiled _ _ _, ?_⟩
  unfold scalar.switch.TransitionState.serve_round_robin at run
  obtain ⟨⟨r, x1⟩, gather, run⟩ := bound run
  unfold scalar.switch.TransitionState.eligible_packets at gather
  obtain ⟨s0, readS, gather⟩ := bound gather
  obtain ⟨q0, readQ, gather⟩ := bound gather
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    exact Option.some.inj (found.symm.trans (looked readQ))
  have noPfc : image.SwitchLinkControl.pfc_in HPCC q.pfc = ok none := by
    cases h : q.pfc with
    | none => rfl
    | some c => cases c <;> simp_all [pfcOf, image.SwitchLinkControl.pfc_in, core.option.Option.as_deref]
  simp only [noPfc, bind_ok] at gather
  obtain ⟨r', offer, gather⟩ := bound gather
  cases same gather
  replace run := passed run
  rcases run with ⟨eligible, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  -- The candidates are the queue.
  unfold scalar.switch.unpaused_packets scalar.pfc.order.candidates at offer
  obtain ⟨⟨l, r⟩, cut, offer⟩ := bound offer
  have ⟨ring, fits⟩ : l.val ++ r.val = q.queue.contents ∧ q.queue.contents.length ≤ Usize.max := by
    have cut : alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (l, r) := cut
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · rename_i fits
      cases same cut; exact ⟨by simp [Slice.from_val], fits⟩
    · simp at cut
  obtain ⟨offered, slots⟩ := competing (ring ▸ all) 0#usize (Nat.zero_le _) rfl offer
  replace offered : eligible.packets.val = ds := by simpa using offered
  dsimp only at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
  obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain rfl : q = q0 := Option.some.inj (found.symm.trans atQueue)
  have fresh : ∀ z, (putQueue z).val = s.queues.val.set port.queue_slot.val z := writeQueue
  obtain ⟨⟨r, wake⟩, claim, run⟩ := bound run
  unfold scalar.pfc.egress.claim at claim
  cases free : q.in_service with
  | some id =>
    simp only [free, core.option.Option.is_some, Option.isSome_some, ite_true] at claim
    cases same claim
    stopped run
  | none =>
  refine ⟨rfl, ?_⟩
  simp only [free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at claim
  cases same claim
  kept run
  obtain ⟨⟨r, kind⟩, choose, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok choice =>
  kept run
  unfold scalar.round_robin.choose at choose
  obtain ⟨_, _, choose⟩ := bound choose
  obtain ⟨⟨r, kind'⟩, select, choose⟩ := bound choose
  cases r with
  | Err e => stopped choose
  | Ok out =>
  obtain ⟨cf, again, choose⟩ := bound choose
  cases same again
  have view : eligible.packets.deref.val = ds := by
    rw [← offered]; unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
  rw [kindEq] at select
  by_cases empty : ds = []
  · rw [RoundProof.select_idle _ _ _ (by rw [view]; exact empty)] at select
    cases same select
    cases same choose
    cases same run
    have idle : RoundSpec.choose (RoundProof.profile which shares counts turn) waiting waiting =
        .ok none := by rw [waits, empty]; rfl
    refine ⟨.inl ⟨rfl, idle⟩, ?_⟩
    intro service eq
    obtain rfl := Except.ok.inj (idle.symm.trans eq)
    exact ⟨rfl, _, _, by rw [fresh, kindEq, free], rfl, rfl, writeState _⟩
  obtain ⟨rank, steps, d, counts', turn', rfl, rfl, at', drains, spec⟩ :=
    RoundProof.scheduler_select_position_left (by rw [view]; exact empty) select
  cases same choose
  dsimp only at run
  have chosen := spec waiting
  rw [view, ← waits] at chosen
  refine ⟨.inr ⟨_, chosen⟩, ?_⟩
  intro service eq
  obtain rfl := Except.ok.inj (chosen.symm.trans eq)
  rw [view] at at'
  obtain ⟨d', index, run⟩ := bound run
  have index := looked index
  rw [offered, at'] at index
  obtain rfl := Option.some.inj index
  obtain ⟨r, step, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok step' =>
  kept run
  obtain ⟨⟨s1, putState'⟩, readState', run⟩ := bound run
  obtain ⟨⟨q1, putQueue'⟩, readQueue', run⟩ := bound run
  obtain ⟨atState', writeState'⟩ := taken readState'
  obtain ⟨atQueue', writeQueue'⟩ := taken readQueue'
  have inRange := (List.getElem?_eq_some_iff.mp read).1
  rw [writeState, List.getElem?_set_self inRange] at atState'
  obtain rfl := Option.some.inj atState'
  dsimp only at atQueue' writeQueue'
  rw [fresh, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at atQueue'
  obtain rfl := Option.some.inj atQueue'
  have fresh' : ∀ z, (putQueue' z).val = s.queues.val.set port.queue_slot.val z := by
    intro z; rw [writeQueue', fresh, List.set_set]
  obtain ⟨i, _, run⟩ := bound run
  obtain ⟨⟨ports, putPorts⟩, lend, run⟩ := bound run
  obtain ⟨⟨order, putOrder⟩, entry, run⟩ := bound run
  obtain ⟨rfl, keepOrder⟩ := unlisted unordered entry
  have ⟨portless, control⟩ : ports.val = [] ∧ ∀ p, (putPorts p).1 = q.pfc := by
    have off : image.SwitchLinkControl.pfc_in_mut HPCC q.pfc = ok (none, fun _ => q.pfc) := by
      revert noPfc
      cases HPCC <;> rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;> intro noPfc <;> first
        | rfl
        | cases same noPfc
        | (simp [image.SwitchLinkControl.pfc_in, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref] at noPfc)
    unfold scalar.switch.ingresses_mut at lend
    simp only [off, bind_ok, lift] at lend
    cases same lend
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨⟨v, putBytes⟩, readBytes, run⟩ := bound run
  obtain ⟨⟨b, putByte⟩, readByte, run⟩ := bound run
  obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
  obtain ⟨atByte, writeByte⟩ := taken readByte
  obtain ⟨⟨r, kind2, buffer, left, busy⟩, commit, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err e => stopped run
  | Ok done =>
  kept run
  rw [free] at commit
  obtain ⟨place, c, d', slot, packet, waits', gone, rfl, kept, update, order', less, drain⟩ :=
    committed_round (b := ⟨ports, none, b⟩) portless rfl commit
  rw [offered, at'] at packet
  obtain rfl := Option.some.inj packet
  -- The rank among the candidates is the position in the queue.
  have ranked : place.val = rank.val := by
    have := congrArg (·[rank.val]?) slots
    simp only [List.getElem?_map, slot, Option.map_some] at this
    have inside := (List.getElem?_eq_some_iff.mp at').1
    rw [List.getElem?_range inside] at this
    exact Option.some.inj this
  rw [ranked] at waits' gone
  have stands : Stands x done.payload d := by
    obtain ⟨fits', atD⟩ := List.getElem?_eq_some_iff.mp at'
    obtain ⟨fitsQ, atQ⟩ := List.getElem?_eq_some_iff.mp waits'
    have := (List.forall₂_iff_get.mp all).2 rank.val fitsQ fits'
    simp only [List.get_eq_getElem, atD, atQ] at this
    exact this
  have idsEq : (ds.map RoundProof.packet).map LeanGuard.Days.Semantics.Packet.id =
      q.queue.contents.map (·.val) := by
    rw [List.map_map]
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map, List.getElem?_map]
    by_cases inside : k < ds.length
    · have := (List.forall₂_iff_get.mp all).2 k (all.length_eq ▸ inside) inside
      simp only [List.get_eq_getElem] at this
      rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (all.length_eq ▸ inside)]
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
      rw [← this.1]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [all.length_eq]; omega)]; rfl
  obtain ⟨counts2, drain', after⟩ := RoundProof.drain_refines _ which shares counts' turn' (rest := left) drains
    (flows_read (HPCC := HPCC) (SPRAY := SPRAY) all)
    (by rw [idsEq]; exact unique)
    (i := rank.val) (by rw [List.getElem?_map, at']; rfl)
    (Library.deque left (by rw [gone]; exact (List.length_eraseIdx_le _ _).trans fits)) (by
      change left.contents.map _ = _
      rw [gone, ← List.eraseIdx_map, ← idsEq, List.eraseIdx_map])
  cases same (drain'.symm.trans drain)
  obtain ⟨⟨r, x2⟩, start, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok packet' =>
  kept run
  cases same run
  obtain ⟨e, stored, _, named', ⟨ps, rfl⟩, inv, table⟩ := HostArm.begun (by exact store) start
  have desc := stands_entry store stands stored
  have lengths := HostArm.begun_saved (by exact store) start
  have stays : ∀ {k busy}, waitingPackets { q with queue := left, in_service := busy, tx_ready_pending := false, scheduler := k } =
      left.contents := waits_low low
  refine ⟨rank.val, { q with
    queue := left, in_service := some done.payload, tx_ready_pending := false
    scheduler := RoundProof.wrap _ which shares counts2 turn' },
    done.payload, e, ?_, ⟨update, by rw [order', keepOrder], _, rfl, ?_, rfl⟩, kept.trans desc.symm, ?_⟩
  · obtain ⟨fits', atQ⟩ := List.getElem?_eq_some_iff.mp waits'
    have mapped : (q.queue.contents.map (·.val))[rank.val]'(by simpa using fits') = d.id.val := by
      rw [List.getElem_map, atQ, stands.1]
    change some (List.idxOf d.id.val _) = _
    rw [← mapped, List.Nodup.idxOf_getElem unique]
  · rw [profiled, after, waits]
  · exact { at' := by rw [waits_low low]; exact waits'
            fits := by scalar_tac
            left := by rw [stays, waits_low low]; exact gone
            busy := rfl, wake := rfl, records := rfl, options := rfl, mark := rfl, tuned := rfl, gauge := rfl
            states := by
              refine ⟨_, ?_, ?_, (writeState' _).trans (by rw [writeState, List.set_set])⟩
              · rw [fresh', control]
              · rfl
            bytes := .inl ⟨low, v, b, buffer.bytes, putByte buffer.bytes, atBytes, atByte,
              by rw [desc]; exact less, writeByte _, writeBytes _⟩
            frame := ⟨_, _, ps, _, _, rfl⟩
            orders := fun _ _ => by rw [order', keepOrder]
            stored := stored, named := by rw [desc]; exact stands.1
            store := inv, lengths := lengths, table := table
            step := fun t l link aim => by rw [desc]; exact step_found step link aim }

/-- **The effect at a round-robin port** without PFC or credits. -/
theorem round_took {SPRAY TRIM : Bool} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (low : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → headers r.rest = 0)
    (turning : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      Turning r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue) (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM rounds x y node parent before out node.state_slot.val R N := by
  refine serve_took real ordinary switch fitted single (fun r here q queues => by
    simpa only [erase, creditOf_unrecorded] using (turning r here _ queues).2.1) ?_ ahead run
  intro port s q served y at' lone home zero _ held run
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  have here : ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) := by
    rw [← home]; exact row_at at'
  have empty : high q.pfc = [] := by
    have := low _ here
    simpa only [headers, queues, high_erase, List.length_eq_zero_iff] using this
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone, Row.queue, portRow, waits_low empty]
  obtain ⟨unique, named⟩ := held
  obtain ⟨noPfc, _, fair, unordered⟩ := turning _ here (erase q) queues
  have seenEq : seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      seenOf x q.queue.contents := by rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  have serves : scalar.scheduler_serves_head q.scheduler = ok false := by
    change servesHead (erase q) = false at fair
    have : (erase q).scheduler = q.scheduler := rfl
    simp only [servesHead, this] at fair
    cases h : q.scheduler <;> simp_all [scalar.scheduler_serves_head]
  rcases serve_split at' (q := q) (by rw [lone, zero]; rfl) (fun _ => empty) run with ⟨_, run⟩ | ⟨_, _, _, more, _⟩
  swap
  · rw [empty] at more; cases more
  simp only [serves, bind_ok, Bool.false_eq_true, ite_false] at run
  obtain ⟨state, round, free, answer, effect⟩ := served_round real.store at' (q := q) (by rw [lone, zero]; rfl) empty
    ((pfcOf_unrecorded _).symm.trans noPfc) fair (by rw [zero]; exact unordered) (queueR ▸ unique)
    (by rw [← seenEq, ← queueR]; exact named) run
  have turned : ∀ service, RoundSpec.choose state
        ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet)
        ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet) = .ok service →
      turn (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
        (seenOf x q.queue.contents) = service := by
    intro service chosen
    have round' : roundOf (erase q).scheduler = some state := round
    simp only [turn, queues, round', chosen]
  refine ⟨free, ?_⟩
  obtain ⟨service, chosen⟩ : ∃ service, RoundSpec.choose state
      ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet)
      ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet) = .ok service := by
    rcases answer with ⟨_, idle⟩ | ⟨v, some'⟩
    · exact ⟨_, idle⟩
    · exact ⟨_, some'⟩
  have effect := effect service chosen
  rw [zero] at effect
  rw [seenEq]
  have picks : rounds.pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue
      (seenOf x q.queue.contents) =
      service.map fun v => (q.queue.contents.map (·.val)).idxOf v.selected.id := by
    simp only [rounds, turned service chosen, queueR]
  rw [picks]
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, hit, ⟨plan, order, w, rfl, after, shape⟩, packet, F⟩ := effect
    refine ⟨i, q', payload, e, hit, ⟨?_, fun _ => by rw [plan]; rfl, trivial⟩, packet, F⟩
    have bytes := leaving_bytes F empty (kept := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest)
      (seen := seenOf x q.queue.contents) rfl (seenEq ▸ seen_first F lone)
    simp only [rounds, queues, turned _ chosen, ← bytes]
    have next : installed (erase q).scheduler w.after = q'.scheduler := installed_eq after
    rw [next, order, shape]; rfl

end DispatchProof.SwitchReady
