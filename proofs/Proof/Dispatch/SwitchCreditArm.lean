import Proof.Dispatch.SwitchCredit

/-! # `switch_tx_ready` at every port

`switched_took` covers the five disciplines at ports without link control, with
PFC and with credits, in runs with and without HPCC. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf flowOf Paths decodes kindOf Known Wired Listed pathsOf target_via begun)
open scoped HostArm
open ControlFrame (result nodes sentOver returnOf creditPacket delivered_return)

/-! ## The publication -/

/-- **What the publication of a credited start does.** The credit frame, if there is
    one, comes first. -/
theorem published_return {x y : Rust} {slot : Usize} {parent : event.Event} {plan : Option scalar.CreditReturnPlan}
    {suffix : scalar.pfc.egress.Suffix} {before out : alloc.vec.Vec event.Event} {s : image.SwitchState}
    (read : x.switch_states.val[slot.val]? = some s)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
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
    exact ⟨before, _, last, _, _, .nil .., emit, fun _ no => (by cases no), rfl, store, rfl, rfl, write _⟩
  | some plan =>
    obtain ⟨frame, cursor, mid, spoke, wrote, emit, free, kept, table, lengths⟩ :=
      delivered_return (net := x.image) (by simp [alloc.vec.Vec.deref, Slice.from_val]) counted store publish
    have spoke' : returnOf x.image (some plan) parent s.next_origin_seq =
        some (frame, creditPacket plan frame.event.payload) := by
      simp only [returnOf, Option.bind_some, spoke, Option.map_some]
    rw [spoke']
    refine ⟨mid, cursor, last, _, _, .cons wrote (.nil ..), emit, ?_, rfl, kept, table, lengths, write _⟩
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

variable {sentBits : SentBits} {HPCC SPRAY TRIM : Bool}
  {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}

set_option maxHeartbeats 1000000 in
/-- **The effect at a credited port.** -/
theorem credited_took {via : Paths} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (plain : TRIM = false)
    (good : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Credited HPCC image net r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY via x r.queue)
    (ahead : Ahead sentBits SPRAY x node) (moded : x.spray.isSome = SPRAY) (owner : node.id = parent.target)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM (credited via) x y node parent before out node.state_slot.val R N := by
  subst plain
  unfold step at run
  obtain ⟨⟨r, y', out', bag⟩, run, eq⟩ := bound run
  cases r with
  | Err e => cases (Prod.mk.inj (same eq)).1
  | Ok bit =>
  cases same eq
  unfold scalar.switch.TransitionState.switch_tx_ready_with at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨a, b⟩, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  obtain ⟨home, zero, s, q, at', lone⟩ := port_found real.whole (real.one ordinary) port
  dsimp only at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  have old : ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s) := by
    rw [← home]; exact row_at at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest.queues = [erase q] := by
    simp [row, lone]
  obtain ⟨c, is, told, _⟩ := good _ old _ queues
  obtain ⟨unique, named, chose⟩ := single _ old
  have which : creditOf q.pfc = some c := (creditOf_unrecorded q.pfc).symm.trans is
  have low : high q.pfc = [] := high_paid which
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone, Row.queue, portRow, waits_low low]
  have known : Telemetric HPCC q.pfc := telemetric_unrecorded.mp told
  cases link' : q.egress_link with
  | none => rw [link'] at run; cases (Prod.mk.inj (same run)).1
  | some egress =>
  rw [link'] at run
  have paid : RustTime.image.SwitchLinkControl.credit_in HPCC q.pfc = ok (some c) := by
    rw [credit_read known, which]
  simp only [paid, bind_ok, core.option.Option.is_some, Option.isSome_some, ite_true] at run
  obtain ⟨⟨r, y1, out1, bag1⟩, run, eq⟩ := bound run
  replace eq := passed eq
  rcases eq with ⟨_, rfl, eq⟩ | ⟨_, rfl, eq⟩
  swap
  · failed eq
  cases same eq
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
      ∃ R N, Took sentBits HPCC SPRAY false (credited via) x y node parent before out node.state_slot.val R N := by
    intro states s' one shape written after free quiet nothing
    subst after
    rw [← home]
    refine ⟨_, _, .idle (moved_of at' written (fun _ _ => rfl) (fun _ _ => rfl) (by rw [one]; rfl)
      real.single ordinary rfl rfl rfl rfl (.of rfl rfl) ⟨rfl, rfl, rfl⟩) (by simp [row, lone, free, Row.busy, portRow]) nothing ?_ rfl quiet
      (fun m p => HostArm.held_switch at' written rfl (fun _ _ => by rw [one, lone]; rfl) (fun _ _ => by rw [one, lone]; rfl)) rfl⟩
    rw [shape]
    simp [row, lone, one, erase, waitingPackets, Row.one, Row.queue, Row.busy, Row.sent, portRow]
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
            HPCC SPRAY) q.scheduler left x.packets = ok kind →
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
            HPCC SPRAY) (RoundProof.wrap _ which' shares counts' turn'') left x.packets = ok kind →
        bare.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val parent =
        { leaving (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val with queues := [{ erase q with scheduler := kind }] } := by
      intro left kind gone drain
      obtain ⟨counts2, drain', after⟩ := RoundProof.drain_refines _ which' shares counts' turn'' (rest := left) drains
        (flows_credited (HPCC := HPCC) (SPRAY := SPRAY) all)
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
    obtain ⟨rfl, putCredit'⟩ := credit_lent known which lend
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
      change creditOf (unrecorded q.pfc) = _; rw [creditOf_unrecorded, which]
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
        rw [putCredit', samePorts]; exact withCredit_same which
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
      obtain ⟨mechanism, rfl⟩ := observed note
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
      have lengths := HostArm.begun_saved (by exact real.store) begin'
      obtain rfl : e = e' := Option.some.inj (stored.symm.trans stored')
      dsimp only at run
      obtain ⟨target, aim, run⟩ := bound run
      obtain ⟨⟨r, x4, bag'⟩, send, run⟩ := bound run
      replace run := passed run
      rcases run with ⟨suffix, rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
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
      have counts : charged (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest.bytes
          (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue) pos.val =
          (putBytes (putByte bytes')).val[a.val]? := by
        rw [writeBytes, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atBytes).1]
        change charged x.switch_queue_bytes.val[a.val]? _ _ = _
        rw [atBytes]
        rw [zero] at atByte
        simp only [charged, here, atByte, less, Option.some.injEq]
        exact alloc.vec.Vec.ext _ _ (by simp [writeByte, zero])
      refine started_took (policy := credited via) (port := ⟨a, b, egress⟩) (i := pos.val) (payload := payload) (e := e)
        (x1 := { x with
          switch_states := putState { s with queues := putQueue { q with
            scheduler := kind, pfc := putCredit (some { egress := egress', ingresses := putPorts (write watch') })
            queue := left', in_service := some payload, tx_ready_pending := false } }
          switch_queue_bytes := putBytes (putByte bytes'), packets := ps })
        (q' := { q with
          scheduler := kind, pfc := putCredit (some { egress := egress', ingresses := putPorts (write watch') })
          queue := left', in_service := some payload, tx_ready_pending := false })
        (plan := fun first => returnOf x.image plan parent first) (target := target)
        (x3 := { x with
          mechanism_transitions := mechanism
          switch_states := putState { s with queues := putQueue { q with
            scheduler := kind, pfc := putCredit (some { egress := egress', ingresses := putPorts (write watch') })
            queue := left', in_service := some payload, tx_ready_pending := false } }
          switch_queue_bytes := putBytes (putByte bytes'), packets := ps })
        real ordinary switch at' lone home zero free link' (fitted _ (home ▸ old)) unique ahead ?_ ?_ ?_ ?_
        (by change (credits via _ _ _ _).isSome = true; rw [settles]; rfl) (.none fun on => by cases on) ⟨mechanism, rfl⟩
        (by simp only [Forwards, Bool.false_eq_true, ite_false]) send ?_
      · exact {
          at' := by rw [waits_low low]; exact waits
          fits := by scalar_tac
          left := by rw [waits_low low, waits_low (by dsimp only; rw [putCredit']; exact high_paid (creditOf_with _ _))]; exact gone
          busy := rfl, wake := rfl, mark := rfl, lengths := lengths
          options := by dsimp only; rw [putCredit']; exact optionsOf_withCredit which _
          tuned := tuningOf_withCredit which _ rfl (by dsimp only; rw [putCredit'])
          records := by dsimp only; rw [putCredit']; exact (withCredit_int which _).2
          gauge := by dsimp only; rw [putCredit']; exact (withCredit_int which _).1
          states := ⟨_, by rw [fresh, lone]; rfl, rfl, writeState _⟩
          bytes := .inl ⟨low, v, b0, bytes', putByte bytes', atBytes, by rw [zero] at atByte; exact atByte, less,
            by rw [writeByte, zero], writeBytes _⟩
          frame := ⟨_, _, ps, _, _, rfl⟩
          orders := fun _ _ => rfl
          stored := stored, named := named'
          store := inv, table := table
          step := fun t l look' aim' => by
            subst aim'
            have same' : l.id = egress := link_named look'
            exact ⟨via e.descriptor.id, choice, target_via (SPRAY := SPRAY) look' (by exact choice) (same' ▸ aim)⟩ }
      · simp only [credited, picks, Option.filter_some, gate', gate, Option.isSome_some, ite_true]
      · simp only [credited, next, settles, putCredit']
        have : withCredit (erase q).pfc { egress := egress', ingresses := putPorts (write watch') } =
            unrecorded (withCredit q.pfc { egress := egress', ingresses := putPorts (write watch') }) :=
          (unrecorded_withCredit _ _).symm
        rw [this, ← counts]; rfl
      · intro first
        simp only [credited, settles, Option.bind_some]; rfl
      · intro s' net at2 _ inv'
        rw [← net]; exact published_return at2 inv' publish

/-! ## Every port -/

/-- Whether the port has credits. -/
def onCredit (kept : Kept) : Bool :=
  match kept.queues with
  | [q] => (creditOf q.pfc).isSome
  | _ => false

/-- **A switch port**: each of the five disciplines, without link
    control, with PFC and with credits. -/
noncomputable def switched (via : Paths) : Policy := .by onCredit (credited via) (controlled via)

/-- The link control of a port, with the declared channel for each of its monitors. The validator excludes credits
    in a run that trims, marks at departure or has SACK. -/
def Linked (HPCC TRIM : Bool) (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) :
    Prop :=
  Uncredited HPCC image net kept ∨ TRIM = false ∧ Credited HPCC image net kept

theorem Linked.credited {kept : Kept} (good : Linked HPCC TRIM image net kept) (is : onCredit kept = true) :
    TRIM = false ∧ Credited HPCC image net kept := by
  refine good.resolve_left fun free => ?_
  unfold onCredit at is
  split at is
  swap
  · cases is
  rename_i q one
  have none' : creditOf q.pfc = none := by
    rcases free with bare | ⟨port, _⟩ | ⟨port, _⟩
    · exact (bare q one).2.1
    · exact watched_free (port q one).1.1.choose_spec
    · exact watched_free (port q one).1.1.choose_spec
  rw [none'] at is; cases is

theorem Linked.free {kept : Kept} (good : Linked HPCC TRIM image net kept) (is : onCredit kept = false) :
    Uncredited HPCC image net kept := by
  rcases good with free | credit
  · exact free
  · refine .inl fun q one => ?_
    obtain ⟨c, which, _⟩ := credit.2 q one
    simp only [onCredit, one, which, Option.isSome_some] at is
    cases is

/-- A fact of the run stays beside what holds at a port. -/
theorem Starts.given {policy : Policy} {good : Kept → Prop} (starts : Starts policy good) (fact : Prop) :
    Starts policy fun kept => fact ∧ good kept where
  keeps fine := ⟨fine.1, starts.keeps fine.2⟩
  clock fine := starts.clock fine.2
  order fine := starts.order fine.2
  mixed fine := starts.mixed fine.2
  wires fine := starts.wires fine.2
  classes fine := starts.classes fine.2

theorem switched_starts (via : Paths) : Starts (switched via) (Linked HPCC TRIM image net) :=
  .by ((credited_starts via).given _) (controlled_starts via) Linked.credited Linked.free .inr .inl

theorem switched_frames {via : Paths} {course : Course} {fits : SwitchArm.Facts → Prop}
    (controls : Controls image net course fits) : Frames image net course fits (switched via) (Linked HPCC TRIM image net) :=
  Frames.by (credited_frames controls) (controlled_frames controls) (fun good is => (good.credited is).2) Linked.free

/-- **The effect at every port.** -/
theorem switched_took {via : Paths} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (good : ∀ r ∈ (hostStorage sentBits).rows x .switch, Linked HPCC TRIM image net r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY via x r.queue)
    (lines : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      Lines r.rest r.cursor (seenIn x r.queue))
    (ahead : Ahead sentBits SPRAY x node) (moded : x.spray.isSome = SPRAY) (owner : node.id = parent.target)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM (switched via) x y node parent before out node.state_slot.val R N := by
  by_cases credit : ∃ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r ∧ onCredit r.rest = true
  · obtain ⟨r, slot, is⟩ := credit
    obtain ⟨R, N, T⟩ := credited_took (image := image) (net := net) (via := via) real ordinary switch fitted
      ((good _ (List.mem_of_getElem? slot)).credited is).1 (fun r' at' => by
      obtain rfl := Option.some.inj (slot.symm.trans at')
      exact ((good _ (List.mem_of_getElem? slot)).credited is).2) single ahead moded owner run
    obtain rfl := Option.some.inj (slot.symm.trans T.moved.old)
    obtain ⟨pick, start, sends⟩ := Policy.by_yes (yes := credited via) (no := controlled via) is
    exact ⟨_, N, T.policy pick.symm start.symm sends.symm (Policy.owes_yes is).symm⟩
  · have none' : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → onCredit r.rest = false :=
      fun r at' => by simpa using fun is => credit ⟨r, at', is⟩
    obtain ⟨R, N, T⟩ := controlled_took (image := image) (net := net) (via := via) real ordinary switch fitted
      (fun r at' => (good r (List.mem_of_getElem? at')).free (none' r at')) single lines ahead run
    obtain ⟨pick, start, sends⟩ := Policy.by_no (yes := credited via) (no := controlled via) (none' R T.moved.old)
    exact ⟨R, N, T.policy pick.symm start.symm sends.symm (Policy.owes_no (none' R T.moved.old)).symm⟩

/-- New telemetry leaves the link control of a port alone. -/
theorem Linked.counted {kept : Kept} (good : Linked HPCC TRIM image net kept) (on : HPCC = true)
    (int : hpcc.SwitchIntState) :
    Linked HPCC TRIM image net (metering kept int) := by
  have back : ∀ q, kept.queues.map (fun q => { q with pfc := withInt q.pfc int }) = [q] →
      ∃ q0, kept.queues = [q0] ∧ q = { q0 with pfc := withInt q0.pfc int } := by
    intro q one
    obtain ⟨q0, one, eq⟩ := List.map_eq_singleton_iff.mp one
    exact ⟨q0, one, eq.symm⟩
  have off : ∀ {control}, Telemetric HPCC control := fun no => by rw [on] at no; cases no
  have watched : ∀ {q : RustTime.image.SwitchQueueState}, Watched HPCC q.pfc → Watched HPCC (withInt q.pfc int) := by
    rintro q ⟨⟨p, which⟩, _⟩
    exact ⟨⟨p, (pfcOf_int _ _).trans which⟩, off⟩
  have lanes : Monitored image net kept →
      Monitored image net { kept with queues := kept.queues.map fun q => { q with pfc := withInt q.pfc int } } := by
    intro monitored q p egress l one which link look
    obtain ⟨q0, one0, rfl⟩ := back q one
    exact monitored q0 p egress l one0 ((pfcOf_int _ _).symm.trans which) link look
  rcases good with (bare | ⟨port, monitored⟩ | ⟨port, unordered, monitored⟩) | credit
  · refine .inl (.inl fun q one => ?_)
    obtain ⟨q0, one0, rfl⟩ := back q one
    obtain ⟨noPfc, noCredit, unordered⟩ := bare q0 one0
    exact ⟨(pfcOf_int _ _).trans noPfc, (creditOf_int _ _).trans noCredit, unordered⟩
  · refine .inl (.inr (.inl ⟨fun q one => ?_, lanes monitored⟩))
    obtain ⟨q0, one0, rfl⟩ := back q one
    exact ⟨watched (port q0 one0).1, (port q0 one0).2⟩
  · refine .inl (.inr (.inr ⟨fun q one => ?_, unordered, lanes monitored⟩))
    obtain ⟨q0, one0, rfl⟩ := back q one
    exact ⟨watched (port q0 one0).1, (port q0 one0).2⟩
  · refine .inr ⟨credit.1, fun q one => ?_⟩
    obtain ⟨q0, one0, rfl⟩ := back q one
    obtain ⟨c, which, _, claims⟩ := credit.2 q0 one0
    exact ⟨c, (creditOf_int _ _).trans which, off, claims⟩

end DispatchProof.SwitchReady
