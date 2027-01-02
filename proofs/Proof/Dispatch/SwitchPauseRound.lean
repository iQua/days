import Proof.Dispatch.SwitchPauseArm

/-! # `switch_tx_ready` at every port without credits

A PFC port with DRR or WRR serves the packet that `RoundSpec.choose` selects
among the packets whose class is not paused. DRR keeps the balance of a class
whose waiting packets are all paused. `controlled_took` covers all five disciplines,
with and without PFC and HPCC. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf flowOf Paths Known Wired Listed pathsOf decodes)
open scoped HostArm
open PfcControl PfcControl.Switch
open ControlFrame (frameOf)

abbrev readOpen :=
  scalar.switch.TransitionState.eligible_packets.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultPacketDescriptorExecutionError
abbrev classOpen :=
  scalar.switch.TransitionState.eligible_packets.closure_1.Insts.CoreOpsFunctionFnPairFlowIdPacketKindResultUsizeExecutionError

/-! ## The candidates -/

/-- Whether the class of a queued packet is not paused. -/
def clear (sets : Paused) (p : image.FlowDescriptor × image.PacketDescriptor) : Bool :=
  openAt sets (Admission.packetClass p.1 p.2.kind)

/-- The packets that compete, with their positions. -/
def rivals (sets : Paused) (xs : List (image.FlowDescriptor × image.PacketDescriptor)) :=
  xs.zipIdx.filter fun x => clear sets x.1

/-- An entry stands in the table. -/
theorem entry_stands {x : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    {i : event.PayloadId} {p : image.FlowDescriptor × image.PacketDescriptor} (here : Entry x i p) :
    Stands x i p.2 := by
  obtain ⟨e, stored, eq⟩ := here.stored
  have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
    StoreProof.reads x.packets inv i
  simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, Option.map_eq_some_iff] at stored
  obtain ⟨r, found, rfl⟩ := stored
  rw [found] at get
  exact ⟨here.id, r, get, eq⟩

theorem gate {sets : Paused} {p : Usize} {b : Bool}
    (run : scalar.pfc.order.open setOps (some sets) p = ok b) : b = openAt sets p.val := by
  unfold scalar.pfc.order.open at run
  obtain ⟨t, slot, run⟩ := bound run
  obtain ⟨n, len, run⟩ := bound run
  cases same run
  have at' : sets.val[p.val]? = some t := by
    rw [Array.index_usize, Array.getElem?_Usize_eq] at slot
    cases h : sets.val[p.val]? <;> simp [h] at slot; rw [slot]
  have zero := size_zero len
  apply Bool.eq_iff_iff.mpr
  simp only [openAt, at', Option.all_some, List.isEmpty_iff, decide_eq_true_eq, UScalar.eq_equiv]
  rw [← List.length_eq_zero_iff, ← zero]; exact Iff.rfl

/-- **The candidates under PFC**: the packets whose class is not paused, in queue
    order, each with its position. -/
theorem competing_open {HPCC : Bool} {x : Rust} {sets : Paused} {left right : Slice event.PayloadId}
    {xs : List (image.FlowDescriptor × image.PacketDescriptor)}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (all : List.Forall₂ (Entry x) (left.val ++ right.val) xs)
    {slots : alloc.vec.Vec (Usize × Usize)} {found : alloc.vec.Vec image.PacketDescriptor}
    {e : scalar.pfc.order.Eligible} (i : Usize) (within : i.val ≤ xs.length)
    (run : scalar.pfc.order.candidates_loop setOps (readOpen HPCC) (classOpen HPCC) (some sets) x.packets x.image
      left right slots found i = ok (.Ok e)) :
    e.packets.val = found.val ++ ((xs.zipIdx.drop i.val).filter fun x => clear sets x.1).map (·.1.2) ∧
      e.slots.val.map (fun s => (s.1.val, s.2.val)) = slots.val.map (fun s => (s.1.val, s.2.val)) ++
        ((xs.zipIdx.drop i.val).filter fun x => clear sets x.1).map
          fun x => (x.2, Admission.packetClass x.1.1 x.1.2.kind) := by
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
    rw [at_refines _ _ _ i inside, bind_ok] at run
    have here := (List.forall₂_iff_get.mp all).2 i.val inside (size ▸ inside)
    simp only [List.get_eq_getElem] at here
    obtain ⟨r, read, run⟩ := bound run
    have read : scalar.resident_packet x.packets _ = ok r := read
    cases same (read.symm.trans (resident_read (entry_stands inv here)))
    kept run
    obtain ⟨c, class', run⟩ := bound run
    obtain ⟨u, prio, value, _⟩ := Admission.packet_priority_refines xs[i.val].1 xs[i.val].2.kind
    have class' : scalar.flow_class x.image _ _ = ok c := class'
    unfold scalar.flow_class at class'
    rw [flow_read here.flow] at class'
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift, prio] at class'
    cases same class'
    kept run
    have lane : (core.convert.num.FromUsizeU8.from u).val = Admission.packetClass xs[i.val].1 xs[i.val].2.kind :=
      (core.convert.num.FromUsizeU8.from_val_eq u).trans value
    obtain ⟨b, opens, run⟩ := bound run
    have opens : b = clear sets xs[i.val] := by rw [gate opens, lane]; rfl
    obtain ⟨⟨slots', found'⟩, both, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have moved : j.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [step] at this
      simpa using this.2.1
    obtain ⟨rest, slots''⟩ := competing_open inv all j (by rw [moved, ← size]; exact inside) run
    have inside' : i.val < xs.zipIdx.length := by rw [List.length_zipIdx]; exact size ▸ inside
    have cons : xs.zipIdx.drop i.val = (xs[i.val], i.val) :: xs.zipIdx.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons inside', List.getElem_zipIdx, Nat.zero_add]
    rw [rest, slots'', moved, cons]
    subst opens
    cases free : clear sets xs[i.val] with
    | false =>
      rw [free] at both
      cases same both
      rw [List.filter_cons_of_neg (by simp [free])]
      exact ⟨rfl, rfl⟩
    | true =>
      rw [free] at both
      simp only [ite_true] at both
      obtain ⟨s', one, both⟩ := bound both
      obtain ⟨f', two, both⟩ := bound both
      cases same both
      rw [List.filter_cons_of_pos (by simp [free]), pushed one, pushed two]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, lane, and_self]
  · rename_i less
    cases same run
    have done : xs.length ≤ i.val := by
      rw [← size, List.length_append, ← sum]
      exact Nat.le_of_not_lt less
    rw [List.drop_eq_nil_of_le (by rw [List.length_zipIdx]; exact done)]
    simp
termination_by (left.val ++ right.val).length - i.val
decreasing_by omega

/-! ## The discipline -/

/-- The packets of the queue whose class is not paused. -/
def contending (net : image.SimulationImage) (sets : Paused) (seen : List Seen) : List image.PacketDescriptor :=
  (descriptors seen).filter fun d => (flowAt net d.flow).all fun f => openAt sets (Admission.packetClass f d.kind)

/-- The service that the discipline grants next among the packets that are not paused. -/
def openTurn (kept : Kept) (seen : List Seen) : Option RoundSpec.Service :=
  match kept.queues with
  | [q] =>
    match roundOf q.scheduler, pfcOf q.pfc with
    | some state, some p =>
      match RoundSpec.choose state ((descriptors seen).map RoundProof.packet)
          ((contending kept.net p.paused_by_controller seen).map RoundProof.packet) with
      | .ok service => service
      | .error _ => none
    | _, _ => none
  | _ => none

/-- **A round-robin port with PFC.** -/
noncomputable def openRounds (via : Paths) : Policy where
  pick kept queue seen := (openTurn kept seen).map fun service => queue.idxOf service.selected.id
  start kept seen i parent :=
    let after := draining via kept seen i parent
    match after.queues, openTurn kept seen with
    | [q], some service => { after with queues := [{ q with scheduler := installed q.scheduler service.after }] }
    | _, _ => after
  sends := resumes via
  owes kept seen i parent := (drained via kept seen i parent).isSome = true

/-- A round-robin PFC port without credits. It has no class order. -/
def OpenTurning (HPCC : Bool) (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) :
    Prop :=
  (∀ q, kept.queues = [q] → Watched HPCC q.pfc ∧ servesHead q = false) ∧ kept.order = none ∧
    Monitored image net kept

/-! ## The commit -/

theorem committed_open {Fair T : Type} {find : core.ops.function.Fn T event.PayloadId (Option event.FlowId)}
    {ctx : T} {parent : event.Event} {id : U64} {kind after : model.SchedulerKind Fair}
    {eligible : scalar.pfc.order.Eligible} {choice : scalar.round_robin.Choice} {incoming}
    {p : image.PfcQueueState} {ports : Slice image.PfcIngressState} {back} {order : Option Order} {bytes : U64}
    {b' : scalar.pfc.egress.Buffer Ring} {queue left : Library.Ids} {busy' : Option event.PayloadId}
    {service : scalar.round_robin.Service}
    (open' : lift (alloc.vec.Vec.deref_mut p.ingresses) = ok (ports, back))
    (run : scalar.round_robin.serve ringOps Library.queueOps find parent id kind eligible choice incoming
      ⟨ports, order, bytes⟩ queue none ctx = ok (.Ok service, after, b', left, busy')) :
    ∃ place c d, eligible.slots.val[choice.rank.val]? = some (place, c) ∧
      eligible.packets.val[choice.rank.val]? = some d ∧
      queue.contents[place.val]? = some service.payload ∧
      left.contents = queue.contents.eraseIdx place.val ∧ busy' = some service.payload ∧
      service.packet = d ∧
      settle p parent d c incoming = some (tagged 0#u64 service.update, { p with ingresses := back b'.ingresses }) ∧
      b'.order = dequeued order c ∧ U64.checked_sub bytes d.size_bytes = some b'.bytes ∧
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
  obtain ⟨at', gone, rfl, settled, order', less⟩ := egress_started open' start
  simp only [core.option.Option.is_some] at run
  obtain ⟨final, drain, run⟩ := bound run
  kept run
  obtain ⟨row, _, run⟩ := bound run
  cases same run
  exact ⟨place, c, d, looked slot, looked packet, at', gone, rfl, rfl, settled, order', less, drain⟩

/-! ## The whole call -/

theorem fst_filter {α : Type} (p : α → Bool) (l : List α) :
    (l.zipIdx.filter fun x => p x.1).map Prod.fst = l.filter p := by
  rw [show (fun x : α × Nat => p x.1) = p ∘ Prod.fst from rfl, ← List.filter_map, List.zipIdx_map_fst]

theorem served_open_at {HPCC SPRAY : Bool} {via : Paths} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {s : image.SwitchState} {q : image.SwitchQueueState}
    {p : image.PfcQueueState} {cursor : Nat}
    {served : Option scalar.switch.ServedPacket}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q) {k : Kept}
    (queues : k.queues = [erase q]) (net : k.net = x.image)
    (order : k.order = orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val)
    (egress : (erase q).egress_link = some port.egress_link)
    (low : high q.pfc = []) (which : pfcOf q.pfc = some p) (known : Telemetric HPCC q.pfc) (fair : servesHead q = false)
    (unique : (q.queue.contents.map (·.val)).Nodup)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lined : Lined x.image (orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val) cursor (seenOf x q.queue.contents))
    (chose : LaneChosen SPRAY via x (q.queue.contents.map (·.val)) port.egress_link)
    (run : scalar.switch.TransitionState.serve_round_robin HPCC SPRAY x node parent port =
      ok (.Ok served, y)) :
    let ids := q.queue.contents.map (·.val)
    q.in_service = none ∧ ServingAt port.queue_slot.val SPRAY x y port.state_slot.val s q port.egress_link
      ((openRounds via).pick k ids (seenIn x ids)) (fun i u q' =>
        q'.egress_link = q.egress_link ∧ OtherOrders x y port.state_slot.val port.queue_slot.val ∧
        (openRounds via).start k (seenIn x ids) i parent =
          { leaving k (seenIn x ids) i with
            queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val port.queue_slot.val } ∧
        (∀ first, (openRounds via).sends k (seenIn x ids) i parent first = frameOf x.image u.1 parent first) ∧
        (openRounds via).owes k (seenIn x ids) i parent ∧
        proposal via k (seenIn x ids) i parent = u.1)
      served := by
  intro ids
  have queueR : ids = q.queue.contents.map (·.val) := rfl
  have control : pfcOf (erase q).pfc = some p := (pfcOf_unrecorded q.pfc).trans which
  have seen : seenIn x ids = seenOf x q.queue.contents := by
    rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  obtain ⟨xs, all⟩ := entries named lined
  have packetIds : xs.map (·.2.id.val) = q.queue.contents.map (·.val) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact all.flip.imp fun _ _ here => congrArg _ here.id
  have waits : (descriptors (seenOf x q.queue.contents)).map RoundProof.packet =
      (xs.map Prod.snd).map RoundProof.packet := by
    rw [seen_packets all, List.map_map, List.map_map]; rfl
  have contends : (contending x.image p.paused_by_controller (seenOf x q.queue.contents)).map RoundProof.packet =
      ((rivals p.paused_by_controller xs).map (·.1.2)).map RoundProof.packet := by
    have firsts : (rivals p.paused_by_controller xs).map (·.1.2) =
        (xs.filter (clear p.paused_by_controller)).map Prod.snd := by
      rw [← fst_filter, List.map_map]; rfl
    rw [firsts, contending, seen_packets all, List.filter_map, List.map_map, List.map_map]
    congr 1
    refine List.filter_congr fun z mem => ?_
    obtain ⟨_, here⟩ := entry_of all z mem
    simp only [Function.comp_apply, here.flow, Option.all_some, clear]
  obtain ⟨which', shares, counts, cursor', kindEq⟩ : ∃ which shares counts turn,
      q.scheduler = RoundProof.wrap _ which shares counts turn := by
    unfold servesHead at fair
    cases kind : q.scheduler with
    | DeficitRoundRobin t => exact ⟨.drr, _, _, _, rfl⟩
    | WeightedRoundRobin t => exact ⟨.wrr, _, _, _, rfl⟩
    | _ => simp [kind] at fair
  have profiled : ∀ (a b : alloc.vec.Vec U64) (c : U64),
      roundOf (RoundProof.wrap _ which' a b c) = some (RoundProof.profile which' a b c) := by
    intro a b c; cases which' <;> rfl
  have turned : ∀ service, RoundSpec.choose (RoundProof.profile which' shares counts cursor')
        ((xs.map Prod.snd).map RoundProof.packet)
        (((rivals p.paused_by_controller xs).map (·.1.2)).map RoundProof.packet) = .ok service →
      openTurn k (seenIn x ids) = service := by
    intro service chosen
    have round : roundOf (erase q).scheduler = some (RoundProof.profile which' shares counts cursor') := by
      change roundOf q.scheduler = _
      rw [kindEq]; exact profiled _ _ _
    have onNet : k.net = x.image := net
    simp only [openTurn, queues, round, control, seen, onNet, waits, contends, chosen]
  unfold scalar.switch.TransitionState.serve_round_robin at run
  obtain ⟨⟨r, x1⟩, gather, run⟩ := bound run
  unfold scalar.switch.TransitionState.eligible_packets at gather
  obtain ⟨s0, readS, gather⟩ := bound gather
  obtain ⟨q0, readQ, gather⟩ := bound gather
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    exact Option.some.inj (found.symm.trans (looked readQ))
  rw [pfc_read known, which, bind_ok] at gather
  dsimp only at gather
  obtain ⟨_, _, gather⟩ := bound gather
  obtain ⟨probe, _, gather⟩ := bound gather
  obtain ⟨r', offer, gather⟩ := bound gather
  cases same gather
  replace run := passed run
  rcases run with ⟨eligible, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  unfold scalar.pfc.order.candidates at offer
  obtain ⟨⟨l, r⟩, cut, offer⟩ := bound offer
  have ⟨ring, fits⟩ : l.val ++ r.val = q.queue.contents ∧ q.queue.contents.length ≤ Usize.max := by
    have cut : alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (l, r) := cut
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · rename_i fits
      cases same cut; exact ⟨by simp [Slice.from_val], fits⟩
    · simp at cut
  obtain ⟨offered, slots⟩ := competing_open store (ring ▸ all) 0#usize (Nat.zero_le _) offer
  replace offered : eligible.packets.val = (rivals p.paused_by_controller xs).map (·.1.2) := by
    simpa [rivals] using offered
  replace slots : eligible.slots.val.map (fun s => (s.1.val, s.2.val)) = (rivals p.paused_by_controller xs).map
      fun x => (x.2, Admission.packetClass x.1.1 x.1.2.kind) := by simpa [rivals] using slots
  dsimp only at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
  obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain rfl : q = q0 := by
    exact Option.some.inj (found.symm.trans atQueue)
  have fresh : ∀ z, (putQueue z).val = s.queues.val.set port.queue_slot.val z := writeQueue
  have inside := (List.getElem?_eq_some_iff.mp found).1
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
  have view : eligible.packets.deref.val = (rivals p.paused_by_controller xs).map (·.1.2) := by
    rw [← offered]; unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
  rw [kindEq] at select
  by_cases empty : (rivals p.paused_by_controller xs).map (·.1.2) = []
  · rw [RoundProof.select_idle _ _ _ (by rw [view]; exact empty)] at select
    cases same select
    cases same choose
    cases same run
    have idle := turned none (by rw [empty]; rfl)
    refine ⟨?_, _, _, by rw [fresh, kindEq, free], rfl, rfl, writeState _⟩
    simp only [openRounds, idle, Option.map_none]
  obtain ⟨rank, steps, d, counts', turn', rfl, rfl, at', drains, spec⟩ :=
    RoundProof.scheduler_select_position_left (by rw [view]; exact empty) select
  cases same choose
  dsimp only at run
  have chosen := spec ((xs.map Prod.snd).map RoundProof.packet)
  rw [view] at chosen at'
  have grant := turned _ chosen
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
  rw [fresh, List.getElem?_set_self inside] at atQueue'
  obtain rfl : _ = q1 := by simpa using atQueue'
  have fresh' : ∀ z, (putQueue' z).val = s.queues.val.set port.queue_slot.val z := by
    intro z; rw [writeQueue', fresh, List.set_set]
  obtain ⟨slot, cast, run⟩ := bound run
  obtain ⟨⟨ports, putPorts⟩, lend, run⟩ := bound run
  unfold scalar.switch.ingresses_mut at lend
  dsimp only at lend
  obtain ⟨⟨o1, putPfc⟩, control', lend⟩ := bound lend
  obtain ⟨rfl, putPfc'⟩ := pfc_lent known which control'
  obtain ⟨⟨ports', putPorts'⟩, open', lend⟩ := bound lend
  cases same lend
  obtain ⟨⟨order, putOrder⟩, entry, run⟩ := bound run
  obtain ⟨ordered, put⟩ := lent_at entry
  subst ordered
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
  obtain ⟨place, c, d', slotAt, packet, waits', gone, rfl, kept, settled, order', less, drain⟩ :=
    committed_open open' commit
  rw [offered, at'] at packet
  obtain rfl := Option.some.inj packet
  -- The rank among the candidates names one entry of the queue.
  obtain ⟨⟨pr, indexOfRival⟩, rival, prD⟩ := (List.getElem?_map ▸ at' : ((rivals p.paused_by_controller xs)[rank.val]?).map _ = _)
    |> Option.map_eq_some_iff.mp
  have placed : place.val = indexOfRival ∧ c.val = Admission.packetClass pr.1 pr.2.kind := by
    have := congrArg (·[rank.val]?) slots
    simp only [List.getElem?_map, slotAt, rival, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact this
  obtain ⟨placed, laneC⟩ := placed
  have prD : pr.2 = d := prD
  have inside : xs[place.val]? = some pr := by
    have := (List.mem_filter.mp (List.mem_of_getElem? rival)).1
    rw [placed]; exact List.mem_zipIdx_iff_getElem?.mp this
  obtain ⟨fitsX, atX⟩ := List.getElem?_eq_some_iff.mp inside
  obtain ⟨fitsQ, atQ⟩ := List.getElem?_eq_some_iff.mp waits'
  have here : Entry x done.payload pr := by
    have := (List.forall₂_iff_get.mp all).2 place.val fitsQ fitsX
    simp only [List.get_eq_getElem, atX, atQ] at this
    exact this
  have stands : Stands x done.payload d := prD ▸ entry_stands store here
  have standAll : List.Forall₂ (Stands x) q.queue.contents (xs.map Prod.snd) := by
    rw [List.forall₂_map_right_iff]; exact all.imp fun _ _ here => entry_stands store here
  have ids' : ((xs.map Prod.snd).map RoundProof.packet).map LeanGuard.Days.Semantics.Packet.id =
      q.queue.contents.map (·.val) := by rw [← packetIds, List.map_map, List.map_map]; rfl
  obtain ⟨counts2, drain', after⟩ := RoundProof.drain_refines _ which' shares counts' turn' (rest := left) drains
    (flows_read (HPCC := HPCC) (SPRAY := SPRAY) standAll)
    (by rw [ids']; exact unique)
    (i := place.val) (x := RoundProof.packet d) (by
      rw [List.getElem?_map, List.getElem?_map, inside, Option.map_some, Option.map_some, prD])
    (Library.deque left (by rw [gone]; exact (List.length_eraseIdx_le _ _).trans fits)) (by
      change left.contents.map _ = _
      rw [gone, ← List.eraseIdx_map, ← ids', List.eraseIdx_map])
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
  obtain ⟨way, decoded⟩ := step_way step
  have lane := step_lane step decoded
  have waitsR : ids[place.val]? = some done.payload.val := by rw [queueR, List.getElem?_map, waits']; rfl
  have sameLane : laneOf x.image way port.egress_link d = laneOf x.image (via d.id) port.egress_link d := by
    rw [← desc]
    exact chose _ (List.mem_of_getElem? waitsR) e stored
      (by rw [desc, stands.1]) way (by rw [desc]; exact decoded)
  have seenAt : (seenIn x ids)[place.val]? = some (some (e.sourceTime, { d with ecn_marked := false })) := by
    simp only [seenIn, List.getElem?_map, waitsR, Option.map_some, stored, ← desc]; rfl
  have lanes : step'.class = c := by
    obtain ⟨f, look, value⟩ := lane_class lane
    have flow := here.flow
    rw [prD] at flow
    obtain rfl := Option.some.inj (flow.symm.trans look)
    exact UScalar.eq_of_val_eq (value.trans (by rw [laneC, prD]))
  have out : drained via k (seenIn x ids) place.val parent =
      some (c, tagged 0#u64 done.update, { p with ingresses := putPorts' buffer.ingresses }) := by
    have lane' : laneOf x.image (via d.id) port.egress_link { d with ecn_marked := false } =
        some (c, step'.incoming) := lanes ▸ sameLane.symm.trans lane
    have settled' : settle p parent { d with ecn_marked := false } c step'.incoming =
        some (tagged 0#u64 done.update, { p with ingresses := putPorts' buffer.ingresses }) := settled
    simp only [drained, queues, control, seenAt, Option.join_some, egress, net]
    change (laneOf x.image _ _ _).bind _ = _
    rw [lane']
    change (settle _ _ _ _ _).bind _ = _
    rw [settled']; rfl
  have kept' : buffer.order.isSome = (orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val).isSome := by
    rw [order']; simp [dequeued]
  obtain ⟨hereO, others⟩ := put buffer.order kept'
  refine ⟨place.val, { q with
    queue := left, in_service := some done.payload, tx_ready_pending := false
    pfc := withPfc q.pfc { p with ingresses := putPorts' buffer.ingresses }
    scheduler := RoundProof.wrap _ which' shares counts2 turn' },
    done.payload, e, ?_, ⟨rfl, others, ?_, fun first => ?_, by change (drained via k _ _ _).isSome = true; rw [out]; rfl,
      by rw [proposal, out]; rfl⟩, kept.trans desc.symm, ?_⟩
  · simp only [openRounds, grant, Option.map_some]
    have mapped : (q.queue.contents.map (·.val))[place.val]'(by simpa using fitsQ) = d.id.val := by
      rw [List.getElem_map, atQ, stands.1]
    change some (List.idxOf d.id.val _) = _
    rw [queueR, ← mapped, List.Nodup.idxOf_getElem unique]
  · have here' : orderAt (putOrder buffer.order) port.state_slot.val port.queue_slot.val = dequeued k.order c := by
      rw [order]; exact hereO.trans order'
    have next : installed (erase q).scheduler (RoundProof.afterDrain which' shares counts' turn'
        (RoundProof.packet d) ((xs.map Prod.snd).map RoundProof.packet)) =
        RoundProof.wrap _ which' shares counts2 turn' := installed_eq (by rw [profiled, after])
    simp only [openRounds, draining, queues, out, grant, here', next]
    simp only [erase, unrecorded_withPfc]
  · change (drained via k _ _ _).bind _ = _
    rw [out, net]; rfl
  · have stays : waitingPackets { q with
        queue := left, in_service := some done.payload, tx_ready_pending := false
        pfc := withPfc q.pfc { p with ingresses := putPorts' buffer.ingresses }
        scheduler := RoundProof.wrap _ which' shares counts2 turn' } = left.contents :=
      waits_low ((high_withPfc which _).trans low)
    exact { at' := by rw [waits_low low]; exact waits'
            fits := by scalar_tac
            left := by rw [stays, waits_low low]; exact gone
            busy := rfl, wake := rfl
            options := optionsOf_withPfc which _, mark := rfl, tuned := tuningOf_withPfc which _, lengths := lengths
            records := (withPfc_int which _).2, gauge := (withPfc_int which _).1
            states := by
              refine ⟨_, ?_, ?_, (writeState' _).trans (by rw [writeState, List.set_set])⟩
              · rw [fresh', putPfc']
              · rfl
            bytes := .inl ⟨low, v, b, buffer.bytes, putByte buffer.bytes, atBytes, atByte,
              by rw [desc]; exact less, writeByte _, writeBytes _⟩
            frame := ⟨_, _, ps, _, _, rfl⟩
            orders := fun i ne => others i 0 (fun h => ne h.1)
            stored := stored, named := by rw [desc]; exact stands.1
            store := inv, table := table
            step := fun t l link aim => by rw [desc]; exact step_found step link aim }

/-- The original one-queue statement follows by projecting at index zero. -/
theorem served_open {HPCC SPRAY : Bool} {via : Paths} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {s : image.SwitchState} {q : image.SwitchQueueState}
    {p : image.PfcQueueState} {cursor : Nat} {sentBits : SentBits}
    {served : Option scalar.switch.ServedPacket}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (lone : s.queues.val = [q])
    (zero : port.queue_slot.val = 0) (egress : (erase q).egress_link = some port.egress_link)
    (low : high q.pfc = []) (which : pfcOf q.pfc = some p) (known : Telemetric HPCC q.pfc) (fair : servesHead q = false)
    (unique : (q.queue.contents.map (·.val)).Nodup)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lined : Lined x.image (orderAt x.switch_pfc_orders port.state_slot.val) cursor (seenOf x q.queue.contents))
    (chose : Chosen SPRAY via x (q.queue.contents.map (·.val)))
    (run : scalar.switch.TransitionState.serve_round_robin HPCC SPRAY x node parent port =
      ok (.Ok served, y)) :
    let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s
    q.in_service = none ∧ Serving SPRAY x y port.state_slot.val s q port.egress_link
      ((openRounds via).pick R.rest R.queue (seenIn x R.queue)) (fun i u q' =>
        (openRounds via).start R.rest (seenIn x R.queue) i parent =
          { leaving R.rest (seenIn x R.queue) i with
            queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val } ∧
        (∀ first, (openRounds via).sends R.rest (seenIn x R.queue) i parent first = frameOf x.image u.1 parent first) ∧
        (openRounds via).owes R.rest (seenIn x R.queue) i parent)
      served := by
  intro R
  have queueR : R.queue = q.queue.contents.map (·.val) := by simp [R, row, Row.queue, portRow, lone, waits_low low]
  have queues : R.rest.queues = [erase q] := by simp [R, row, lone]
  have found : s.queues.val[port.queue_slot.val]? = some q := by rw [lone, zero]; rfl
  have order : R.rest.order = orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val := by rw [zero]; rfl
  obtain ⟨free, effect⟩ := served_open_at store read found queues rfl order egress low which known fair unique named
    (by rw [zero]; exact lined) (chose.lane _) run
  refine ⟨free, ?_⟩
  rw [zero] at effect
  rw [queueR]
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, picked, ⟨_, _, start, sends, owes, _⟩, packet, F⟩ := effect
    exact ⟨i, q', payload, e, picked, ⟨start, sends, owes⟩, packet, F⟩

/-! ## The arm -/

variable {sentBits : SentBits} {HPCC SPRAY TRIM : Bool}

/-- **The effect at a PFC port under DRR or WRR.** -/
theorem turn_took {via : Paths} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
    {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}
    {before out : alloc.vec.Vec event.Event} (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (opens : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      OpenTurning HPCC image net r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue)
    (lined : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      Lines r.rest r.cursor (seenIn x r.queue) ∧ Chosen SPRAY via x r.queue)
    (ahead : Ahead sentBits SPRAY x node) (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM (openRounds via) x y node parent before out node.state_slot.val R N := by
  refine serve_took real ordinary switch fitted single (fun r here q queues => by
    obtain ⟨⟨⟨p, is⟩, _⟩, _⟩ := (opens r here).1 _ queues
    rw [← creditOf_unrecorded]
    exact watched_free is) ?_ ahead run
  intro port s q served y at' lone home zero egress held run
  have old : ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) := by
    rw [← home]; exact row_at at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  obtain ⟨⟨⟨p, is⟩, told⟩, fair⟩ := (opens _ old).1 _ queues
  have which : pfcOf q.pfc = some p := (pfcOf_unrecorded q.pfc).symm.trans is
  have known : Telemetric HPCC q.pfc := telemetric_unrecorded.mp told
  have low : high q.pfc = [] := high_pause (compatible_unrecorded _ |>.mp ((fitted _ old).mix _ queues)) which
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone, Row.queue, portRow, waits_low low]
  obtain ⟨unique, named⟩ := held
  obtain ⟨lines, chose⟩ := lined _ old
  have seenEq : seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      seenOf x q.queue.contents := by rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  have lined' := lines.classes _ p queues is
  erw [seenEq] at lined'
  have serves : scalar.scheduler_serves_head q.scheduler = ok false := by
    change servesHead (erase q) = false at fair
    have : (erase q).scheduler = q.scheduler := rfl
    simp only [servesHead, this] at fair
    cases h : q.scheduler <;> simp_all [scalar.scheduler_serves_head]
  rcases serve_split at' (q := q) (by rw [lone, zero]; rfl) (fun _ => low) run with ⟨_, run⟩ | ⟨_, _, _, more, _⟩
  swap
  · rw [low] at more; cases more
  simp only [serves, bind_ok, Bool.false_eq_true, ite_false] at run
  obtain ⟨free, effect⟩ := served_open real.store at' lone zero egress low which known fair (queueR ▸ unique)
    (by rw [← seenEq, ← queueR]; exact named) lined' (queueR ▸ chose) run
  exact ⟨free, serving_counted (sentBits := sentBits) (policy := openRounds via) effect low lone⟩

/-- What a start at a round-robin PFC port keeps. -/
theorem openRounds_start (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    (openRounds via).start kept seen i parent = draining via kept seen i parent ∨
      ∃ q scheduler, (draining via kept seen i parent).queues = [q] ∧
        (servesHead q = false → servesHead { q with scheduler := scheduler } = false) ∧
        (openRounds via).start kept seen i parent =
          { draining via kept seen i parent with queues := [{ q with scheduler := scheduler }] } := by
  simp only [openRounds]
  split
  · rename_i q service one some'
    refine .inr ⟨q, _, one, fun old => ?_, rfl⟩
    unfold installed
    split
    · rename_i found
      have := found.choose_spec
      revert this
      generalize found.choose = k
      cases k <;> simp [roundOf, servesHead]
    · exact old
  · exact .inl rfl

/-- A start keeps the scheduler and the kind of the link control. -/
theorem draining_port {via : Paths} {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event} {head : Bool}
    (port : ∀ q, kept.queues = [q] → Watched HPCC q.pfc ∧ servesHead q = head) :
    ∀ q, (draining via kept seen i parent).queues = [q] → Watched HPCC q.pfc ∧ servesHead q = head := by
  intro q one
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
    ⟨q0, p, d, s, egress, lane, incoming, u, p', one', _, _, _, _, _, _, eq⟩ <;> rw [eq] at one
  · exact port q one
  · obtain rfl := List.singleton_inj.mp one
    exact ⟨(port q0 one').1.draining p', (port q0 one').2⟩

theorem draining_unordered {via : Paths} {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event}
    (none' : kept.order = none) : (draining via kept seen i parent).order = none := by
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ <;>
    rw [eq]
  simp only [dequeued, none', Option.map_none]

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}

/-- A turn of DRR or WRR leaves a queue without an order to keep. -/
theorem openRounds_order (via : Paths) {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event} {q' : RustTime.image.SwitchQueueState}
    (port : ∀ q, kept.queues = [q] → Watched HPCC q.pfc ∧ servesHead q = false)
    (one' : ((openRounds via).start kept seen i parent).queues = [q']) :
    ∃ q, kept.queues = [q] ∧ (q'.scheduler = q.scheduler ∨ Unsorted q'.scheduler) := by
  rcases openRounds_start via kept seen i parent with eq | ⟨q0, scheduler, one0, fair, eq⟩ <;> rw [eq] at one'
  · exact draining_order via one'
  · obtain ⟨q, one, _⟩ := draining_order via one0
    obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, one, .inr (unsorted (fair (draining_port (via := via) port q0 one0).2))⟩

theorem openRounds_starts (via : Paths) : Starts (openRounds via) (OpenTurning HPCC image net) where
  keeps {kept seen i parent} good := by
    obtain ⟨port, unordered, watched⟩ := good
    have port' := draining_port (via := via) (seen := seen) (i := i) (parent := parent) port
    have watched' := watched.draining (via := via) seen i parent
    have none' := draining_unordered (via := via) (seen := seen) (i := i) (parent := parent) unordered
    rcases openRounds_start via kept seen i parent with eq | ⟨q, scheduler, one, fair, eq⟩ <;> rw [eq]
    · exact ⟨port', none', watched'⟩
    · refine ⟨fun q' one' => ?_, none', fun q' p egress l one' which link look m mem => ?_⟩
      · obtain rfl := List.singleton_inj.mp one'
        exact ⟨(port' q one).1, fair (port' q one).2⟩
      · obtain rfl := List.singleton_inj.mp one'
        exact watched' q p egress l one which link look m mem
  clock {kept seen i parent} good := by
    obtain ⟨port, _, _⟩ := good
    have port' := draining_port (via := via) (seen := seen) (i := i) (parent := parent) port
    have none' : ∀ k : Kept, (∀ q, k.queues = [q] → servesHead q = false) → wfqOf k = none := by
      intro k fair
      unfold wfqOf
      split
      · rename_i q one
        have := fair q one
        cases h : q.scheduler <;> simp_all [servesHead]
      · rfl
    rw [none' kept fun q one => (port q one).2]
    rcases openRounds_start via kept seen i parent with eq | ⟨q, scheduler, one, fair, eq⟩ <;> rw [eq]
    · exact none' _ fun q one => (port' q one).2
    · exact none' _ fun q' one' => by
        obtain rfl := List.singleton_inj.mp one'
        exact fair (port' q one).2
  mixed {kept seen i parent} good mix := by
    have mix' := draining_mixed via mix seen i parent
    rcases openRounds_start via kept seen i parent with eq | ⟨q, scheduler, one, _, eq⟩ <;> rw [eq]
    · exact mix'
    · intro q' one'
      obtain rfl := List.singleton_inj.mp one'
      exact mix' q one
  order {kept queue seen i parent} good mix _ := by
    obtain ⟨port, _, _⟩ := good
    exact ⟨.turn fun _ => openRounds_order via port, behind_low (low_watched port mix) _ _ _⟩
  wires {kept seen i parent} _ := by
    rcases openRounds_start via kept seen i parent with eq | ⟨q, scheduler, one, _, eq⟩ <;> rw [eq]
    · exact draining_wires ..
    · rw [← draining_wires via kept seen i parent, one]; rfl
  classes {kept queue seen i parent cursor later} good lines _ named _ _ _ := by
    obtain ⟨_, unordered, _⟩ := good
    have none' := draining_unordered (via := via) (seen := seen) (i := i) (parent := parent) unordered
    obtain ⟨_, _, rest⟩ := descriptors_named named
    have flows : ∀ q p, kept.queues = [q] → pfcOf q.pfc = some p →
        Lined kept.net none later.val (seen.eraseIdx i) := fun q p one which =>
      ⟨fun d mem => (lines.classes q p one which).flows d (List.mem_of_mem_eraseIdx (rest i ▸ mem)), fun _ no => by cases no⟩
    have drains : Classes (draining via kept seen i parent) later.val (seen.eraseIdx i) := by
      intro q0 p0 one0 which0
      rw [none']
      rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
        ⟨q, p, _, _, _, _, _, _, _, one, which, _, _, _, _, _, eq⟩ <;> rw [eq] at one0 ⊢
      · exact flows q0 p0 one0 which0
      · exact flows q p one which
    rcases openRounds_start via kept seen i parent with eq | ⟨q, scheduler, one, _, eq⟩ <;> rw [eq]
    · exact drains
    · intro q0 p0 one0 which0
      obtain rfl := List.singleton_inj.mp one0
      exact drains q p0 one which0

/-- Whether the port has PFC. -/
def paused (kept : Kept) : Bool :=
  match kept.queues with
  | [q] => (pfcOf q.pfc).isSome
  | _ => false

/-- **A switch port without credits**: each of the five disciplines, with or without PFC. -/
noncomputable def controlled (via : Paths) : Policy :=
  .by paused (.by byHead (openHeads via) (openRounds via)) (trimmed bare)

/-- A port without credits. A PFC port has the declared channel for each of its
    monitors, and no class order under DRR and WRR. -/
def Uncredited (HPCC : Bool) (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) :
    Prop :=
  Bare kept ∨ Opens HPCC image net kept ∨ OpenTurning HPCC image net kept

theorem Uncredited.paused {kept : Kept} (good : Uncredited HPCC image net kept) (is : paused kept = true) :
    Opens HPCC image net kept ∨ OpenTurning HPCC image net kept := by
  refine good.resolve_left fun bare => ?_
  unfold SwitchReady.paused at is
  split at is
  · rename_i q one; rw [(bare q one).1] at is; cases is
  · cases is

theorem Uncredited.free {kept : Kept} (good : Uncredited HPCC image net kept) (is : SwitchReady.paused kept = false) :
    Bare kept := by
  have no : ∀ q, kept.queues = [q] → Watched HPCC q.pfc → False := by
    rintro q one ⟨⟨p, which⟩, _⟩
    simp only [SwitchReady.paused, one, which] at is
    cases is
  rcases good with bare | ⟨port, _⟩ | ⟨port, _⟩
  · exact bare
  · exact fun q one => (no q one (port q one).1).elim
  · exact fun q one => (no q one (port q one).1).elim

theorem opens_head {kept : Kept} (good : Opens HPCC image net kept ∨ OpenTurning HPCC image net kept) :
    (byHead kept = true → Opens HPCC image net kept) ∧ (byHead kept = false → OpenTurning HPCC image net kept) := by
  by_cases one : ∃ q, kept.queues = [q]
  · obtain ⟨q, one⟩ := one
    rcases good with left | right
    · exact ⟨fun _ => left, fun no => by simp [byHead, one, (left.1 q one).2] at no⟩
    · exact ⟨fun no => by simp [byHead, one, (right.1 q one).2] at no, fun _ => right⟩
  · have none' : ∀ q, kept.queues ≠ [q] := fun q eq => one ⟨q, eq⟩
    refine ⟨fun _ => ⟨fun q eq => (none' q eq).elim, ?_⟩, fun no => ?_⟩
    · rcases good with left | right
      · exact left.2
      · exact right.2.2
    · unfold byHead at no
      split at no
      · rename_i q eq; exact (none' q eq).elim
      · cases no

theorem controlled_starts (via : Paths) : Starts (controlled via) (Uncredited HPCC image net) :=
  .by (goodY := fun k => Opens HPCC image net k ∨ OpenTurning HPCC image net k) (goodN := Bare)
    (.by (openHeads_starts via) (openRounds_starts via) (fun good => (opens_head good).1)
      (fun good => (opens_head good).2) .inl .inr)
    bare_starts Uncredited.paused Uncredited.free .inr .inl

theorem controlled_frames {via : Paths} {course : Course} {fits : SwitchArm.Facts → Prop}
    (controls : Controls image net course fits) :
    Frames image net course fits (controlled via) (Uncredited HPCC image net) :=
  Frames.by (goodY := fun k => Opens HPCC image net k ∨ OpenTurning HPCC image net k) (goodN := Bare)
    (Frames.by (openHeads_frames controls)
      (fun mem owner good onNet path source sent =>
        resumes_allowed controls good.2.2 onNet mem owner path source sent)
      (fun good => (opens_head good).1) (fun good => (opens_head good).2))
    (fun _ _ _ _ _ _ sent => by simp only [trimmed] at sent; split at sent <;> cases sent) Uncredited.paused Uncredited.free

/-- **The effect at a port without credits.** -/
theorem controlled_took {via : Paths} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (good : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Uncredited HPCC image net r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY via x r.queue)
    (lines : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      Lines r.rest r.cursor (seenIn x r.queue))
    (ahead : Ahead sentBits SPRAY x node) (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM (controlled via) x y node parent before out node.state_slot.val R N := by
  have two := fun r at' => And.intro (single r at').1 (single r at').2.1
  have lined := fun r at' => And.intro (lines r at') (single r at').2.2
  cases slot : ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? with
  | none =>
    have never : ∀ {P : Row Kept → Prop} r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
        P r := fun r at' => by rw [slot] at at'; cases at'
    obtain ⟨R, _, T⟩ := head_took (sentBits := sentBits) (HPCC := HPCC) (SPRAY := SPRAY) real ordinary switch fitted never never two ahead run
    exact never (P := fun _ => _) R T.moved.old
  | some r =>
    have sole : ∀ {P : Row Kept → Prop}, P r → ∀ r', ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? =
        some r' → P r' := fun holds r' at' => by obtain rfl := Option.some.inj (slot.symm.trans at'); exact holds
    have fine := good r slot
    cases is : SwitchReady.paused r.rest with
    | false =>
      obtain ⟨R, N, T⟩ := bare_at real ordinary switch fitted (sole (P := fun r => Bare r.rest) (fine.free is)) two ahead run
      obtain rfl := Option.some.inj (slot.symm.trans T.moved.old)
      obtain ⟨pick, start, sends⟩ := Policy.by_no (yes := .by byHead (openHeads via) (openRounds via)) (no := trimmed bare) is
      exact ⟨_, N, T.policy pick.symm start.symm sends.symm (Policy.owes_no is).symm⟩
    | true =>
      obtain ⟨pick, start, sends⟩ := Policy.by_yes (yes := .by byHead (openHeads via) (openRounds via)) (no := trimmed bare) is
      have both := opens_head (fine.paused is)
      cases head : byHead r.rest with
      | true =>
        obtain ⟨R, N, T⟩ := open_took real ordinary switch fitted (sole (P := fun r => Opens HPCC image net r.rest) (both.1 head)) two lined ahead run
        obtain rfl := Option.some.inj (slot.symm.trans T.moved.old)
        obtain ⟨pick', start', sends'⟩ := Policy.by_yes (yes := openHeads via) (no := openRounds via) head
        exact ⟨_, N, T.policy (pick.trans pick').symm (start.trans start').symm (sends.trans sends').symm
          ((Policy.owes_yes is).trans (Policy.owes_yes head)).symm⟩
      | false =>
        obtain ⟨R, N, T⟩ :=
          turn_took real ordinary switch fitted (sole (P := fun r => OpenTurning HPCC image net r.rest) (both.2 head)) two lined ahead run
        obtain rfl := Option.some.inj (slot.symm.trans T.moved.old)
        obtain ⟨pick', start', sends'⟩ := Policy.by_no (yes := openHeads via) (no := openRounds via) head
        exact ⟨_, N, T.policy (pick.trans pick').symm (start.trans start').symm (sends.trans sends').symm
          ((Policy.owes_yes is).trans (Policy.owes_no head)).symm⟩

end DispatchProof.SwitchReady
