import Proof.Dispatch.SwitchCredit

/-! # The arm `switch_tx_ready` in every run without HPCC

`switched_arm` covers the five disciplines at ports without link control, with
PFC and with credits. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf flowOf Paths decodes kindOf Wired Listed pathsOf target_via begun)
open ControlFrame (result nodes sentOver returnOf creditPacket delivered_return)

/-! ## The publication -/

/-- **What the publication of a credited start does.** The credit frame, if there is
    one, comes first. -/
theorem published_return {x y : Rust} {slot : Usize} {parent : event.Event} {plan : Option scalar.CreditReturnPlan}
    {suffix : scalar.pfc.egress.Suffix} {before out : alloc.vec.Vec event.Event} {s : image.SwitchState}
    (read : x.switch_states.val[slot.val]? = some s)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (room : StoreProof.storeRoom x.packets)
    (run : scalar.switch.TransitionState.emit_credit_return x slot parent plan suffix before =
      ok (.Ok (), y, out)) :
    Published x y slot.val parent suffix before out s (returnOf x.image plan parent s.next_origin_seq) := by
  unfold scalar.switch.TransitionState.emit_credit_return at run
  obtain ⟨r0, len, run⟩ := bound run
  obtain ⟨count, unwrap, run⟩ := bound run
  have counted : nodes x.image = some count := by
    simp only [nodes, len, bind_ok, unwrap, ControlFrame.result_ok]
  obtain ⟨⟨s0, put⟩, readState, run⟩ := bound run
  obtain ⟨atState, write⟩ := taken readState
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain ⟨⟨r, last, c, sent⟩, publish, run⟩ := bound run
  cases same run
  cases plan with
  | none =>
    unfold scalar.credit.publish at publish
    obtain ⟨⟨r', last', sent'⟩, emit, publish⟩ := bound publish
    cases same publish
    exact ⟨before, _, last, _, _, .nil .., emit, fun _ no => (by cases no), rfl, store, rfl, write _⟩
  | some plan =>
    obtain ⟨frame, cursor, mid, spoke, wrote, emit, free, kept, table⟩ :=
      delivered_return (net := x.image) (by simp [alloc.vec.Vec.deref, Slice.from_val]) counted store (fun _ _ => room)
        publish
    have spoke' : returnOf x.image (some plan) parent s.next_origin_seq =
        some (frame, creditPacket plan frame.event.payload) := by
      simp only [returnOf, Option.bind_some, spoke, Option.map_some]
    rw [spoke']
    refine ⟨mid, cursor, last, _, _, .cons wrote (.nil ..), emit, ?_, rfl, kept, table, write _⟩
    intro f mem
    obtain rfl := Option.some.inj mem
    exact free

/-! ## The scheduler -/

/-- The flow of a waiting packet, as the drain of a credited start asks for it. -/
theorem flows_credited {HPCC SPRAY : Bool} {x : Rust} {ids : List event.PayloadId}
    {ds : List image.PacketDescriptor} (all : List.Forall₂ (Stands x) ids ds) :
    RoundProof.Reads (scalar.switch.TransitionState.switch_credit_tx_ready.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId
      HPCC SPRAY) x.packets (ds.map RoundProof.packet) := by
  intro p mem id eq
  obtain ⟨flow, read, is⟩ := flows_read (HPCC := HPCC) (SPRAY := SPRAY) all p mem id eq
  exact ⟨flow, read, is⟩

/-- A copy of a round-robin scheduler. -/
theorem cloned {which : RoundSpec.Kind} {a b : alloc.vec.Vec U64} {c : U64} {kind : Kind}
    (run : model.SchedulerKind.Insts.CoreCloneClone.clone
      (model.WfqSchedulerState.Insts.CoreCloneClone
        (alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone event.PayloadId.Insts.CoreCloneClone
          (num_rational.Ratio.Insts.CoreCloneClone num_bigint.biguint.BigUint.Insts.CoreCloneClone)
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
        (num_rational.Ratio.Insts.CoreCloneClone num_bigint.biguint.BigUint.Insts.CoreCloneClone))
      (RoundProof.wrap _ which a b c) = ok kind) : kind = RoundProof.wrap _ which a b c := by
  cases which <;>
    simp only [RoundProof.wrap, model.SchedulerKind.Insts.CoreCloneClone.clone,
      model.DrrSchedulerState.Insts.CoreCloneClone.clone, model.WrrSchedulerState.Insts.CoreCloneClone.clone,
      copied, bind_ok, lift] at run <;>
    exact (same run).symm

theorem set_same {α : Type} {l : List α} {i : Nat} {a : α} (at' : l[i]? = some a) : l.set i a = l := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact List.set_getElem_self fits

/-- The test for a discipline that serves the head of its queue. -/
theorem heads_first {q : image.SwitchQueueState} {head : Bool}
    (run : scalar.scheduler_serves_head q.scheduler = ok head) : servesHead (erase q) = head := by
  have : (erase q).scheduler = q.scheduler := rfl
  simp only [servesHead, this]
  cases h : q.scheduler <;> rw [h] at run <;> cases same run <;> rfl

/-- A discipline that serves the head of its queue has no counters to drain. -/
theorem drained_head {HPCC SPRAY : Bool} {kind next : Kind} {left : Library.Ids} {packets}
    (serves : scalar.scheduler_serves_head kind = ok true)
    (run : scalar.round_robin.drain waitingOps
      (scalar.switch.TransitionState.switch_credit_tx_ready.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId
        HPCC SPRAY) kind left packets = ok next) : next = kind := by
  cases kind <;> cases same serves <;>
    (simp only [scalar.round_robin.drain] at run; exact (same run).symm)

/-! ## The whole call -/

variable {sentBits : SentBits} {SPRAY : Bool} {hosts : Rust → List (Row H)}
  {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}

set_option maxHeartbeats 1000000 in
/-- **The effect at a credited port.** -/
theorem credited_took {via : Paths} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (storage sentBits hosts) x)
    (good : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r → Credited image net r.rest)
    (single : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY via x r.queue)
    (roomy : ControlFrame.Roomy x) (moded : x.spray.isSome = SPRAY) (owner : node.id = parent.target)
    (run : step false SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits SPRAY hosts (credited via) x y node parent before out node.state_slot.val R N := by
  unfold step at run
  obtain ⟨⟨r, y', out', bag⟩, run, eq⟩ := bound run
  cases same eq
  unfold scalar.switch.TransitionState.switch_tx_ready_with at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨a, b⟩, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  obtain ⟨home, zero, s, q, at', lone⟩ := port_found real.whole real.single port
  dsimp only at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  have old := row_at (sentBits := sentBits) (hosts := hosts) at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest.queues = [erase q] := by
    simp [row, lone]
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  obtain ⟨c, is, _⟩ := good _ (home ▸ old) _ queues
  obtain ⟨unique, named, chose⟩ := single _ (home ▸ old)
  have which : q.pfc = some (.Credit c) := by
    change unrecorded q.pfc = _ at is
    cases h : q.pfc with
    | none => rw [h] at is; cases is
    | some c' => rw [h] at is; cases c' <;> simp_all [unrecorded]
  cases link' : q.egress_link with
  | none => rw [link'] at run; cases same run
  | some egress =>
  rw [link'] at run
  have paid : RustTime.image.SwitchLinkControl.credit_in false q.pfc = ok (some c) := by rw [which]; rfl
  simp only [paid, bind_ok, core.option.Option.is_some, Option.isSome_some, ite_true] at run
  have seenEq : seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue =
      seenOf x q.queue.contents := by rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  have names : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some := by rw [← seenEq, ← queueR]; exact named
  obtain ⟨ds, all, seen⟩ := standing real.store names
  -- What a call that starts nothing leaves.
  have idle : ∀ {states : alloc.vec.Vec RustTime.image.SwitchState} {s'}, s'.queues.val = [{ q with tx_ready_pending := false }] →
      s' = { s with queues := s'.queues } → states.val = x.switch_states.val.set a.val s' →
      y = { x with switch_states := states } → q.in_service = none → out = before →
      (credited via).pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest
        (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue
        (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) = none →
      ∃ R N, Took sentBits SPRAY hosts (credited via) x y node parent before out node.state_slot.val R N := by
    intro states s' one shape written after free quiet nothing
    subst after
    rw [← home]
    refine ⟨_, _, .idle (moved_of at' written (fun _ _ => rfl) (fun _ _ => rfl) (by rw [one]; rfl)
      real.single rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ fun _ => by rw [one, lone]; rfl) (by simp [row, lone, free]) nothing ?_ rfl quiet⟩
    rw [shape]
    simp [row, lone, one, erase]
  unfold scalar.switch.TransitionState.switch_credit_tx_ready at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  cases free : q.in_service with
  | some id =>
    simp only [free, core.option.Option.is_some, Option.isSome_some, ite_true] at run
    cases same run
  | none =>
  simp only [free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
  obtain ⟨o, peek, run⟩ := bound run
  have peek : q.queue.contents.head? = o := by
    revert peek
    cases h : q.queue.contents.head? <;> intro peek <;>
    simpa [h, core.option.OptionShared0T.copied,
      alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head,
      alloc.collections.vec_deque.VecDeque.front] using peek
  -- One queue, one switch: what each write leaves.
  have writes : ∀ {s0 q0 putState putQueue},
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice RustTime.image.SwitchState) x.switch_states a =
        ok (s0, putState) →
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice RustTime.image.SwitchQueueState) s0.queues b =
        ok (q0, putQueue) →
      s = s0 ∧ q = q0 ∧ (∀ z, (putState z).val = x.switch_states.val.set a.val z) ∧ ∀ z, (putQueue z).val = [z] := by
    intro s0 q0 putState putQueue readState readQueue
    obtain ⟨atState, writeState⟩ := taken readState
    obtain ⟨atQueue, writeQueue⟩ := taken readQueue
    obtain rfl : s = s0 := Option.some.inj (at'.symm.trans atState)
    obtain rfl : q = q0 := by rw [lone, zero] at atQueue; simpa using atQueue
    exact ⟨rfl, rfl, writeState, fun z => by rw [writeQueue, lone, zero]; rfl⟩
  cases o with
  | none =>
    dsimp only at run
    obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
    obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
    obtain ⟨rfl, rfl, writeState, fresh⟩ := writes readState readQueue
    cases same run
    have empty := List.head?_eq_none_iff.mp peek
    refine idle (fresh _) rfl (writeState _) rfl free rfl ?_
    simp only [credited, Option.filter_eq_none_iff]
    have none' : bare.pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest
        (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue
        (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) = none := by
      rw [seenEq, queueR, empty]
      simp only [bare]
      split
      · rfl
      · simp only [rounds, turn, queues, seenOf, List.map_nil, descriptors, List.filterMap_nil]
        cases roundOf (erase q).scheduler <;> rfl
    intro i is; rw [none'] at is; cases is
  | some first =>
  have some' : ds ≠ [] := by
    rintro rfl
    cases h : q.queue.contents with
    | nil => rw [h] at peek; cases peek
    | cons _ _ => rw [h] at all; cases all
  obtain ⟨head, serves, run⟩ := bound run
  have byHead' : byHead (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest = head := by
    simp only [byHead, queues]
    exact heads_first serves
  -- The discipline's choice, and what it installs. The rest of the call is the same text for both kinds.
  cases head
  case' true =>
    obtain ⟨r, read, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨packet, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨rest, left⟩ : ∃ rest, q.queue.contents = first :: rest := by
      cases h : q.queue.contents with
      | nil => rw [h] at peek; cases peek
      | cons a l => rw [h] at peek; exact ⟨l, by rw [Option.some.inj peek]⟩
    have stands : Stands x first packet := by
      rw [left] at all
      cases all with
      | cons here _ => cases same (read.symm.trans (resident_read here)); exact here
    generalize zeroAt : (0#usize) = pos at run
    obtain ⟨payload, waits, stands⟩ : ∃ payload, q.queue.contents[pos.val]? = some payload ∧ Stands x payload packet :=
      ⟨first, by rw [← zeroAt, left]; rfl, stands⟩
    have picks : bare.pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest
        (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue
        (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) = some pos.val := by
      rw [← zeroAt]
      simp only [bare, byHead', ite_true, heads, queueR, left]; rfl
    have installs : ∀ left kind, left.contents = q.queue.contents.eraseIdx pos.val →
        scalar.round_robin.drain waitingOps
          (scalar.switch.TransitionState.switch_credit_tx_ready.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId
            false SPRAY) q.scheduler left x.packets = ok kind →
        bare.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest
          (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val parent =
        { leaving (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest
            (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val with
          queues := [{ erase q with scheduler := kind }] } := by
      intro left kind _ drain
      have kept : kind = q.scheduler := drained_head serves drain
      rw [kept]
      simp only [bare, byHead', ite_true, heads]
      change leaving _ _ _ = { leaving _ _ _ with queues := [erase q] }
      rw [← queues]; rfl
  case' false =>
    obtain ⟨which', shares, counts, turn', kindEq⟩ : ∃ which shares counts turn,
        q.scheduler = RoundProof.wrap _ which shares counts turn := by
      cases kind : q.scheduler with
      | DeficitRoundRobin t => exact ⟨.drr, _, _, _, rfl⟩
      | WeightedRoundRobin t => exact ⟨.wrr, _, _, _, rfl⟩
      | _ => simp [kind, scalar.scheduler_serves_head] at serves
    have profiled : ∀ (a b : alloc.vec.Vec U64) (c : U64),
        roundOf (RoundProof.wrap _ which' a b c) = some (RoundProof.profile which' a b c) := by
      intro a b c; cases which' <;> rfl
    obtain ⟨r, gather, run⟩ := bound run
    obtain ⟨waiting, rfl, listed⟩ := gathered all gather
    kept run
    obtain ⟨full, _, run⟩ := bound run
    obtain ⟨shot, _, run⟩ := bound run
    obtain ⟨copy, clone, run⟩ := bound run
    rw [kindEq] at clone
    obtain rfl := cloned clone
    have view : waiting.deref.val = ds := by
      rw [← listed]; unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
    have fits : q.queue.contents.length ≤ Usize.max := by
      rw [all.length_eq, ← listed]; exact waiting.property
    obtain ⟨⟨r, after⟩, select, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨choice, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨pos, steps, packet, counts', turn'', rfl, rfl, atD, drains, spec⟩ :=
      RoundProof.scheduler_select_position_left (by rw [view]; exact some') select
    rw [view] at atD
    have chosen := spec ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet)
    have waits' : (descriptors (seenOf x q.queue.contents)).map RoundProof.packet = ds.map RoundProof.packet := by
      rw [seen, erased]
    rw [view, ← waits'] at chosen
    have turned : turn (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) =
        some ⟨RoundProof.packet packet, RoundProof.afterDrain which' shares counts' turn'' (RoundProof.packet packet)
          ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet), steps.val⟩ := by
      have round : roundOf (erase q).scheduler = some (RoundProof.profile which' shares counts turn') := by
        change roundOf q.scheduler = _
        rw [kindEq]; exact profiled _ _ _
      simp only [seenEq, turn, queues, round, chosen]
    obtain ⟨payload, waits, stands⟩ : ∃ payload, q.queue.contents[pos.val]? = some payload ∧ Stands x payload packet := by
      obtain ⟨fits', atD⟩ := List.getElem?_eq_some_iff.mp atD
      have fitsQ : pos.val < q.queue.contents.length := all.length_eq ▸ fits'
      have := (List.forall₂_iff_get.mp all).2 pos.val fitsQ fits'
      simp only [List.get_eq_getElem, atD] at this
      exact ⟨_, List.getElem?_eq_getElem fitsQ, this⟩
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
    have picks : bare.pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) = some pos.val := by
      simp only [bare, byHead', Bool.false_eq_true, ite_false, rounds, turned, Option.map_some, Option.some.injEq]
      have inside : pos.val < (q.queue.contents.map (·.val)).length := by
        rw [List.length_map, all.length_eq]; exact (List.getElem?_eq_some_iff.mp atD).1
      have mapped : (q.queue.contents.map (·.val))[pos.val] = packet.id.val := by
        have := congrArg (·[pos.val]?) idsEq
        simp only [List.getElem?_map, atD, Option.map_some] at this
        rw [List.getElem_map]
        rw [List.getElem?_eq_getElem (by simpa using inside)] at this
        exact (Option.some.inj this).symm
      change List.idxOf packet.id.val _ = _
      rw [queueR, ← mapped]
      exact List.Nodup.idxOf_getElem (queueR ▸ unique) _ _
    have installs : ∀ left kind, left.contents = q.queue.contents.eraseIdx pos.val →
        scalar.round_robin.drain waitingOps
          (scalar.switch.TransitionState.switch_credit_tx_ready.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId
            false SPRAY) (RoundProof.wrap _ which' shares counts' turn'') left x.packets = ok kind →
        bare.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val parent =
        { leaving (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val with queues := [{ erase q with scheduler := kind }] } := by
      intro left kind gone drain
      obtain ⟨counts2, drain', after⟩ := RoundProof.drain_refines _ which' shares counts' turn'' (rest := left) drains
        (flows_credited (HPCC := false) (SPRAY := SPRAY) all)
        (by rw [idsEq]; exact queueR ▸ unique)
        (i := pos.val) (by rw [List.getElem?_map, atD]; rfl)
        (Library.deque left (by rw [gone]; exact (List.length_eraseIdx_le _ _).trans fits)) (by
          change left.contents.map _ = _
          rw [gone, ← List.eraseIdx_map, ← idsEq, List.eraseIdx_map])
      cases same (drain'.symm.trans drain)
      simp only [bare, byHead', Bool.false_eq_true, ite_false, rounds, queues, turned]
      rw [installed_eq (by rw [profiled, after, waits'])]
    dsimp only at run
    obtain ⟨packet', index, run⟩ := bound run
    have index := looked index
    rw [listed, atD] at index
    obtain rfl := Option.some.inj index
  all_goals
    obtain ⟨r, enters, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨incoming, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    dsimp only at run
    obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
    obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
    obtain ⟨rfl, rfl, writeState, fresh⟩ := writes readState readQueue
    obtain ⟨⟨o1, putCredit⟩, lend, run⟩ := bound run
    have lent : o1 = some c ∧ ∀ c', putCredit (some c') = some (.Credit c') := by
      rw [which] at lend; cases same lend; exact ⟨rfl, fun _ => rfl⟩
    obtain ⟨rfl, putCredit'⟩ := lent
    obtain ⟨⟨ports, putPorts⟩, open', run⟩ := bound run
    have samePorts : putPorts ports = c.ingresses := by
      simp only [lift, alloc.vec.Vec.deref_mut] at open'; cases same open'; rfl
    obtain ⟨⟨v, putBytes⟩, readBytes, run⟩ := bound run
    obtain ⟨⟨b0, putByte⟩, readByte, run⟩ := bound run
    obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
    obtain ⟨atByte, writeByte⟩ := taken readByte
    obtain ⟨⟨r, token, egress', ports', left', busy', bytes'⟩, start, run⟩ := bound run
    cases r with
    | Err e => stopped run
    | Ok served =>
    kept run
    obtain ⟨rfl, effect⟩ := credit_started start
    -- The packet that the discipline picked, as the table shows it.
    obtain ⟨e, stored, desc⟩ : ∃ e, packets x payload.val = some e ∧ e.descriptor = packet := by
      obtain ⟨r, get, eq⟩ := stands.2
      have look := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
        StoreProof.reads x.packets real.store payload
      rw [get] at look
      have look := (same look).symm
      rw [← StoreProof.storeView_eq] at look
      exact ⟨_, congrArg (Option.map _) look, eq⟩
    subst desc
    have waitsR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue[pos.val]? = some payload.val := by rw [queueR, List.getElem?_map, waits]; rfl
    have here : (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue)[pos.val]? =
        some (some (e.sourceTime, { e.descriptor with ecn_marked := false })) := by
      simp only [seenIn, List.getElem?_map, waitsR, Option.map_some, stored]; rfl
    have control : creditOf (erase q).pfc = some c := by
      change creditOf (unrecorded q.pfc) = _; rw [creditOf_unrecorded, which]; rfl
    have gate' : affords (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val = (pays c.egress e.descriptor.size_bytes).isSome := by
      simp only [affords, queues, here, Option.join_some, control, Option.any_some]
    rcases effect with ⟨rfl, short, spent, monitors, queued, idles, counts0⟩ |
      ⟨payload', plan, watch, write, watch', rfl, gate, look, release, rfl, waits', gone, rfl, less⟩
    · -- The credits do not pay for the packet: only the token is spent.
      obtain rfl := monitors.symm
      obtain rfl := counts0.symm
      subst spent queued idles
      cases same run
      have control' : putCredit (some { egress := c.egress, ingresses := putPorts ports }) = q.pfc := by
        rw [putCredit', samePorts, which]
      have bytes' : putBytes (putByte b0) = x.switch_queue_bytes := by
        refine (Slice.eq_iff _ _).mpr ?_
        rw [writeBytes, show putByte b0 = v from alloc.vec.Vec.ext _ _ (by
          rw [writeByte]; exact set_same (by simpa using atByte))]
        exact set_same (by simpa using atBytes)
      refine idle (states := putState { s with queues := putQueue _ }) (s' := { s with queues := putQueue _ })
        ((fresh _).trans ?_) rfl (writeState _) (by rw [bytes']) free rfl ?_
      · rw [control', free]
      · simp only [credited, picks, Option.filter_some, gate', short]; rfl
    · obtain rfl := Option.some.inj (waits.symm.trans waits')
      dsimp only at run
      obtain ⟨kind, drain, run⟩ := bound run
      have next := installs _ _ gone drain
      obtain ⟨r, _, run⟩ := bound run
      replace run := passed run
      rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
      dsimp only at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨record, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨⟨r, x2⟩, note, run⟩ := bound run
      obtain ⟨summary, observations, departures, mechanism, rfl⟩ := observed note
      replace run := passed run
      rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
      dsimp only at run
      obtain ⟨⟨r, x3⟩, begin', run⟩ := bound run
      replace run := passed run
      rcases run with ⟨packet', rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
      obtain ⟨e', stored', rfl, named', ⟨ps, rfl⟩, inv, table⟩ := begun (by exact real.store) begin'
      obtain rfl : e = e' := Option.some.inj (stored.symm.trans stored')
      have size := begun_size (by exact real.store) begin'
      dsimp only at run
      obtain ⟨target, aim, run⟩ := bound run
      obtain ⟨⟨r, x4, bag'⟩, send, run⟩ := bound run
      replace run := passed run
      rcases run with ⟨suffix, rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
      obtain ⟨rfl, link, arrival, departure, linked, source, arrives, departs, rfl⟩ := launched send
      dsimp only at run
      obtain ⟨⟨r, x5, sent⟩, publish, run⟩ := bound run
      cases same run
      obtain ⟨way, choice, incoming'⟩ := came moded enters
      obtain rfl : way = via e.descriptor.id :=
        chose payload.val (List.mem_of_getElem? waitsR) e stored way choice
      have settles : credits via (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val parent =
          some (plan, { egress := egress', ingresses := putPorts (write watch') }) := by
        have back : returned c.ingresses parent.target incoming { e.descriptor with ecn_marked := false } =
            some (plan, putPorts (write watch')) := by
          rw [← owner]
          simp only [returned, open', bind_ok, uncurry, look,
            show scalar.credit.release node.id watch { e.descriptor with ecn_marked := false } =
              ok (.Ok plan, watch') from release, ControlFrame.result_ok, Option.join_some]
        have over : cameOver (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest.net (via e.descriptor.id) parent.target
            { e.descriptor with ecn_marked := false } = some incoming := by rw [← owner]; exact incoming'
        simp only [credits, queues, control, here, Option.join_some, Option.bind_eq_bind, Option.bind_some, gate, over,
          back]; rfl
      rw [← home]
      refine ⟨_, started_took (policy := credited via) (i := pos.val) (payload := payload) (e := e)
        (x1 := { x with
          switch_states := putState { s with queues := putQueue { q with
            scheduler := kind, pfc := putCredit (some { egress := egress', ingresses := putPorts (write watch') })
            queue := left', in_service := some payload, tx_ready_pending := false } }
          switch_queue_bytes := putBytes (putByte bytes'), packets := ps })
        (q' := { q with
          scheduler := kind, pfc := putCredit (some { egress := egress', ingresses := putPorts (write watch') })
          queue := left', in_service := some payload, tx_ready_pending := false })
        (plan := fun first => returnOf x.image plan parent first) (target := target)
        real at' lone free link' unique roomy ?_ ?_ ?_ ?_ ⟨summary, observations, departures, mechanism, rfl⟩ linked source
        arrives departs ?_⟩
      · exact {
          at' := waits
          fits := by scalar_tac
          left := gone, busy := rfl, wake := rfl
          records := by rw [putCredit', which]; rfl
          states := ⟨_, fresh _, rfl, writeState _⟩
          bytes := ⟨v, b0, bytes', putByte bytes', atBytes, by rw [zero] at atByte; exact atByte, less,
            by rw [writeByte, zero], writeBytes _⟩
          frame := ⟨_, _, ps, _, _, rfl⟩
          orders := fun _ _ => rfl
          stored := stored, named := named'
          store := inv, table := table, size := size
          step := fun t l look' aim' => by
            subst aim'
            have same' : l.id = egress := link_named look'
            exact ⟨via e.descriptor.id, choice, target_via (SPRAY := SPRAY) look' (by exact choice) (same' ▸ aim)⟩ }
      · simp only [credited, picks, Option.filter_some, gate', gate, Option.isSome_some, ite_true]
      · simp only [credited, next, settles, putCredit']
        have : withCredit (erase q).pfc { egress := egress', ingresses := putPorts (write watch') } =
            unrecorded (some (.Credit { egress := egress', ingresses := putPorts (write watch') })) := by
          change withCredit (unrecorded q.pfc) _ = _; rw [which]; rfl
        rw [this]; rfl
      · intro first
        simp only [credited, settles, Option.bind_some]; rfl
      · intro s' at2 inv' room'
        exact published_return at2 inv' room' publish

/-! ## Every port -/

/-- Whether the port has credits. -/
def onCredit (kept : Kept) : Bool :=
  match kept.queues with
  | [q] => (creditOf q.pfc).isSome
  | _ => false

/-- **A switch port in a run without HPCC**: each of the five disciplines, without link
    control, with PFC and with credits. -/
noncomputable def switched (via : Paths) : Policy := .by onCredit (credited via) (controlled via)

/-- The link control of a port, with the declared channel for each of its monitors. -/
def Linked (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) :
    Prop :=
  Uncredited image net kept ∨ Credited image net kept

theorem Linked.credited {kept : Kept} (good : Linked image net kept) (is : onCredit kept = true) :
    Credited image net kept := by
  refine good.resolve_left fun free => ?_
  unfold onCredit at is
  split at is
  swap
  · cases is
  rename_i q one
  rcases free with bare | ⟨port, _⟩ | ⟨port, _⟩
  · rw [(bare q one).2.1] at is; cases is
  · obtain ⟨⟨p, which⟩, _⟩ := port q one; rw [which] at is; cases is
  · obtain ⟨⟨p, which⟩, _⟩ := port q one; rw [which] at is; cases is

theorem Linked.free {kept : Kept} (good : Linked image net kept) (is : onCredit kept = false) :
    Uncredited image net kept := by
  rcases good with free | credit
  · exact free
  · refine .inl fun q one => ?_
    obtain ⟨c, which, _⟩ := credit q one
    simp only [onCredit, one, which, creditOf, Option.isSome_some] at is
    cases is

theorem switched_starts (via : Paths) : Starts (switched via) (Linked image net) :=
  .by (credited_starts via) (controlled_starts via) Linked.credited Linked.free .inr .inl

theorem switched_frames {via : Paths} {course : Course} {fits : SwitchArm.Facts → Prop}
    (controls : Controls image net course fits) : Frames image net course fits (switched via) (Linked image net) :=
  Frames.by (credited_frames controls) (controlled_frames controls) Linked.credited Linked.free

/-- **The effect at every port** in a run without HPCC. -/
theorem switched_took {via : Paths} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (storage sentBits hosts) x)
    (good : ∀ r ∈ (storage sentBits hosts).rows x .switch, Linked image net r.rest)
    (single : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY via x r.queue)
    (lines : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r →
      Lines r.rest r.cursor (seenIn x r.queue))
    (roomy : ControlFrame.Roomy x) (moded : x.spray.isSome = SPRAY) (owner : node.id = parent.target)
    (run : step false SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits SPRAY hosts (switched via) x y node parent before out node.state_slot.val R N := by
  by_cases credit : ∃ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r ∧ onCredit r.rest = true
  · obtain ⟨r, slot, is⟩ := credit
    obtain ⟨R, N, T⟩ := credited_took (image := image) (net := net) (via := via) real (fun r' at' => by
      obtain rfl := Option.some.inj (slot.symm.trans at')
      exact (good _ (List.mem_of_getElem? slot)).credited is) single roomy moded owner run
    obtain rfl := Option.some.inj (slot.symm.trans T.moved.old)
    obtain ⟨pick, start, sends⟩ := Policy.by_yes (yes := credited via) (no := controlled via) is
    exact ⟨_, N, T.policy pick.symm start.symm sends.symm⟩
  · have none' : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r → onCredit r.rest = false :=
      fun r at' => by simpa using fun is => credit ⟨r, at', is⟩
    obtain ⟨R, N, T⟩ := controlled_took (image := image) (net := net) (via := via) real
      (fun r at' => (good r (List.mem_of_getElem? at')).free (none' r at')) single lines roomy run
    obtain ⟨pick, start, sends⟩ := Policy.by_no (yes := credited via) (no := controlled via) (none' R T.moved.old)
    exact ⟨R, N, T.policy pick.symm start.symm sends.symm⟩

/-- **The arm `switch_tx_ready` in every run without HPCC**: FIFO, static priority,
    WFQ, DRR and WRR, each without link control, with PFC and with credits.
    Per-packet spraying may be on or off. -/
theorem switched_arm {A Y : Type} {d : Driver A Rust Y}
    {course : Course} {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {fits : SwitchArm.Facts → Prop} {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    (other : Port (Role H))
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      x.image = y.image → hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxReady (step false SPRAY))
    (wired : Wired image net (pathsOf fix.chosen) course) (listed : Listed image fix.identity)
    (controls : Controls image net course fits)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxReady
      (Serves image (switchPort (pathsOf fix.chosen) (switched (pathsOf fix.chosen)) other)) reached)
    (filled : ∀ {x s}, reached x s → ∀ k, ((storage fix.sent hosts).rows x k).length = (image.stateArena k).length)
    (roomy : ∀ {x s}, reached x s → ControlFrame.Roomy x)
    (moded : ∀ {x s}, reached x s → x.spray.isSome = SPRAY)
    (buf : TimerBuffer d (view (storage fix.sent hosts) image
      (Inv fix.sent image hosts (Linked image net) course payloads reached)))
    (held : buf.held = (storage fix.sent hosts).timers)
    (rest' : buf.rest = Rest (storage fix.sent hosts) image
      (Inv fix.sent image hosts (Linked image net) course payloads reached)) :
    Arm buf image (Serves image (switchPort (pathsOf fix.chosen) (switched (pathsOf fix.chosen)) other)) fix.marks
      .SwitchTxReady :=
  ⟨Serves.protocol ids oracle,
    ready_handles agree owned ids distinct routes
      (fun real good here owner single run => switched_took real good (fun r at' => (single r at').1)
        (fun r at' => (single r at').2) (roomy here.choose_spec) (moded here.choose_spec) owner run)
      (switched_starts _) (switched_frames controls) filled wired listed run buf held rest'⟩

end DispatchProof.SwitchReady
