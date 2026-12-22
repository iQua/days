import Proof.Dispatch.SwitchAdmit
import Proof.Wfq.Enqueue

/-! # Where an arriving packet joins the queue, and its WFQ stamp

Strict priority and WFQ bisect the queue. On a queue in service order (`InOrder`) the
place is the rank of the specification, wherever the ring wraps. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady

/-- Two lists of packets are equal if their numbers are. -/
private theorem same_ids {xs ys : List event.PayloadId} (h : xs.map (fun i => i.val) = ys.map (fun i => i.val)) : xs = ys :=
  List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h

/-! ## Strict priority -/

/-- The descriptors of a queue whose packets the table names, one for each packet. -/
theorem descriptors_seen {x : Rust} : ∀ {queue : List Nat}, Named x queue →
    (descriptors (seenIn x queue)).map (fun d => d.id.val) = queue
  | [], _ => rfl
  | p :: ps, named => by
    simp only [Named, seenIn, List.map_cons, List.cons.injEq] at named
    have rest := descriptors_seen (x := x) (queue := ps) named.2
    cases entry : packets x p with
    | none => simp [entry] at named
    | some e =>
      have head : (resident e).seen.2.id.val = p := by simpa [entry] using named.1
      simp only [seenIn, descriptors, List.map_cons, entry, Option.map_some, List.filterMap_cons, List.cons.injEq]
      exact ⟨head, rest⟩

/-- A descriptor of the queue is the stored one, without its CE bit. -/
theorem of_descriptors {x : Rust} {queue : List Nat} {d : image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (mem : d ∈ descriptors (seenIn x queue)) :
    ∃ r, StoreProof.storeView x.packets d.id.val = some r ∧ r.descriptor.flow = d.flow := by
  obtain ⟨seen, inside, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp inside
  cases entry : StoreProof.storeView x.packets p with
  | none => simp [packets, StoreProof.specOf, entry] at eq
  | some r =>
    simp only [packets, StoreProof.specOf, entry, Option.map_some, Option.some.injEq] at eq
    subst eq
    have key : r.descriptor.id.val = p := StoreProof.packet_store_ops.keys _ store _ _ entry
    refine ⟨r, ?_, rfl⟩
    change StoreProof.storeView x.packets r.descriptor.id.val = _
    rw [key]; exact entry

theorem sp_place {x : Rust} {node : image.NodeDescriptor} {q : image.SwitchQueueState} {table : alloc.vec.Vec U64}
    {packet : image.PacketDescriptor} {place : scalar.queue.Place} {rate : U64} (f : image.FlowDescriptor)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (kind : q.scheduler = .StaticPriority table)
    (named : Named x (q.queue.contents.map (·.val)))
    (order : SpSpec.Ordered (levelOf table) (descriptors (seenIn x (q.queue.contents.map (·.val)))))
    (run : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate))) :
    ∃ i, place = .At i ∧ i.val =
      SpSpec.rank (levelOf table) (descriptors (seenIn x (q.queue.contents.map (·.val)))) packet := by
  let ds := descriptors (seenIn x (q.queue.contents.map (·.val)))
  have ids : ds.map (·.id) = q.queue.contents := by
    have := descriptors_seen named
    apply same_ids
    rw [List.map_map]; exact this
  unfold scalar.switch.TransitionState.arrival_place at run
  simp only [kind] at run
  obtain ⟨r, ranked, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨i, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  cases same run
  refine ⟨i, rfl, ?_⟩
  unfold scalar.TransitionState.switch_sp_insertion_position at ranked
  obtain ⟨⟨left, right⟩, cut, ranked⟩ := bound ranked
  unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
  split at cut
  swap
  · simp at cut
  rename_i fits
  obtain ⟨l, r⟩ := Prod.mk.inj (same cut)
  change scalar.sp.rank _ node.id (alloc.vec.Vec.deref table) packet.flow left right x.packets = _ at ranked
  let xs : List SpProof.Entry := ds.map fun d => (f, d)
  have rows : SpProof.Rows scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId
      x.packets left right xs := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← l, ← r]
      simp only [Slice.from_val, List.take_append_drop, SpProof.ids, xs, List.map_map]
      exact ids.symm
    · simp only [xs, List.length_map]
      rw [← List.length_map (f := fun d : image.PacketDescriptor => d.id), ids]; exact fits
    · intro e mem
      obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨r, at', flow⟩ := of_descriptors store inside
      have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
        StoreProof.reads x.packets store d.id
      rw [← StoreProof.storeView_eq, at'] at get
      replace get : packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
        scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets d.id = ok (some r) := get
      change scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call
        x.packets d.id = ok (some d.flow)
      unfold scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call
      rw [get, ← flow]
      refine (bind_tc_ok _ _).trans ?_
      simp only [bind_tc_ok, core.option.Option.map,
        scalar.TransitionState.switch_sp_insertion_position.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4ResidentPacketFlowId.call_once]
  by_cases valid : (alloc.vec.Vec.deref table).val = []
  · rw [SpProof.rank_empty node.id valid] at ranked; cases same ranked
  have level : ∀ d, SpProof.level (alloc.vec.Vec.deref table) (f, d) = levelOf table d := fun d => by
    simp [SpProof.level, SpProof.table, levelOf, alloc.vec.Vec.deref, Slice.from_val]
  have order' : SpSpec.Ordered (SpProof.level (alloc.vec.Vec.deref table)) xs := by
    unfold SpSpec.Ordered at order ⊢
    exact List.pairwise_map.mpr (order.imp fun h => by rw [level, level]; exact h)
  obtain ⟨k, ran, value⟩ := SpProof.rank_scan node.id valid rows order' (f, packet)
  cases same (ranked.symm.trans ran)
  rw [value, ← (order.insert packet).1]
  simp only [xs, List.findIdx_map]
  exact congrArg (List.findIdx · ds) (funext fun d => by simp only [Function.comp, level])

/-! ## WFQ -/

abbrev waitOps := Library.queueOps

abbrev stamp (wfq : WfqProof.State Library.Finish) (q : Library.Ids) (packet : image.PacketDescriptor) (now rate : U64)
    (node : event.NodeId) :=
  scalar.wfq.enqueue Rational.arithmetic Library.tagOps Library.queueOps lineOps wfq q packet now rate node

/-- The place does not matter for the tags. -/
theorem placed_ok {tags tags' : Library.Finish} {q q' : Library.Ids} {id : event.PayloadId} {finish : WfqProof.Q}
    {node : event.NodeId}
    (run : scalar.wfq.place Rational.arithmetic Library.tagOps Library.queueOps lineOps tags q id finish node =
      ok (.Ok (), tags', q')) :
    Library.tag tags id.val = none ∧ ∃ q0,
      scalar.wfq.place Rational.arithmetic Library.tagOps Library.queueOps lineOps tags ⟨[], 0⟩ id finish node =
        ok (.Ok (), tags', q0) := by
  obtain ⟨t, store, _⟩ := Library.table.store tags id finish
  replace store : alloc.collections.btree.map.BTreeMapPayloadIdRatioBigUintGlobal.Insts.Days_executorScalarWfqTagsRatioBigUint.store
    tags id finish = ok (Library.tag tags id.val, t) := store
  have stores : Library.tag tags id.val = none ∧ t = tags' := by
    unfold scalar.wfq.place at run
    obtain ⟨⟨left, right⟩, _, run⟩ := bound run
    obtain ⟨r, _, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨i, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    dsimp only at run
    split at run
    · obtain ⟨r, _, run⟩ := bound run
      replace run := passed run
      rcases run with ⟨i, rfl, run⟩ | ⟨_, rfl, run⟩
      swap
      · failed run
      obtain ⟨_, _, run⟩ := bound run
      rw [store] at run
      cases entry : Library.tag tags id.val with
      | some _ => simp [entry] at run
      | none =>
        simp only [entry, bind_ok, core.option.Option.is_some, Option.isSome_none] at run
        obtain ⟨_, _, run⟩ := bound run
        cases same run; exact ⟨rfl, rfl⟩
    · rw [store] at run
      cases entry : Library.tag tags id.val with
      | some _ => simp [entry] at run
      | none =>
        simp only [entry, bind_ok, core.option.Option.is_some, Option.isSome_none] at run
        obtain ⟨_, _, run⟩ := bound run
        cases same run; exact ⟨rfl, rfl⟩
  obtain ⟨fresh, rfl⟩ := stores
  refine ⟨fresh, ?_⟩
  have empty : ∀ f, scalar.wfq.rank Rational.arithmetic Library.tagOps tags (Slice.from ([] : List event.PayloadId) (by simp)) f node =
      ok (.Ok 0#usize) := by
    intro f
    unfold scalar.wfq.rank
    rw [scalar.wfq.rank_loop.eq_def]
    simp [Slice.len, Slice.from_val]
  have cut : Library.queueOps.slices ⟨[], 0⟩ = ok (Slice.from [] (by simp), Slice.from [] (by simp)) := by
    simp [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.slices,
      alloc.collections.vec_deque.VecDeque.as_slices]
  have len : Slice.len (Slice.from ([] : List event.PayloadId) (by simp)) = 0#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.from_val])
  have sum : (0#usize + 0#usize : Result Usize) = ok 0#usize := by
    obtain ⟨k, add, value⟩ := Protocols.success (Usize.add_spec (x := 0#usize) (y := 0#usize) (by simp))
    rw [add]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using value))
  obtain ⟨q0, put, _⟩ := line.put ⟨[], 0⟩ 0#usize id (by simp)
  refine ⟨q0, ?_⟩
  unfold scalar.wfq.place
  rw [cut]
  replace put : alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting.put
    ⟨[], 0⟩ 0#usize id = ok q0 := put
  simp [empty, core.result.Result.Insts.CoreOpsTry.branch, len, sum, store, fresh, core.option.Option.is_some, put]

/-- The first step of a call that is known. -/
theorem bind_to {α β : Type} {m : Result α} {f : α → Result β} {a : α} {r : Result β} (h : m = ok a) (rest : f a = r) :
    (m >>= f) = r := by subst h; exact (bind_tc_ok _ _).trans rest

/-- Goes past the first step of a call. -/
macro "past " h:term : tactic => `(tactic| (refine bind_to $h ?_; try dsimp only))

/-- What a successful stamp says about the clock before it, and that its result does not
    depend on the queue. -/
theorem stamped {wfq out : WfqProof.State Library.Finish} {q q' : Library.Ids} {packet : image.PacketDescriptor}
    {now rate : U64} {node : event.NodeId} (valid : WfqProof.Valid wfq)
    (run : stamp wfq q packet now rate node = ok (.Ok (), out, q')) :
    Library.tag wfq.packet_finish_times packet.id.val = none ∧ wfq.last_updated_ns.val ≤ now.val ∧
      WfqProof.count wfq packet < U64.max ∧ ∃ q0, stamp wfq ⟨[], 0⟩ packet now rate node = ok (.Ok (), out, q0) := by
  obtain ⟨i, w, n, slot⟩ := valid.slot packet
  obtain ⟨same', counts'⟩ := valid.lengths
  unfold stamp scalar.wfq.enqueue at run ⊢
  simp only [slot.lookup, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    WfqProof.index slot.weight, slot.nonzero, ite_false, same', counts', bne_self_eq_false, Bool.false_eq_true] at run ⊢
  by_cases late : now < wfq.last_updated_ns
  · simp [late] at run
  simp only [late, ite_false] at run ⊢
  have onTime : wfq.last_updated_ns.val ≤ now.val := by rw [UScalar.lt_equiv] at late; omega
  have room : ∀ {m}, U64.checked_add n 1#u64 = some m → WfqProof.count wfq packet < U64.max := by
    intro m add
    have spec := U64.checked_add_bv_spec n 1#u64
    rw [add] at spec
    rw [slot.physical]
    scalar_tac
  obtain ⟨idle, isIdle, run⟩ := bound run
  rw [isIdle]
  simp only [bind_ok]
  cases idle with
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨t, zero, run⟩ := bound run
    obtain ⟨⟨s1, back⟩, lent, run⟩ := bound run
    obtain ⟨s2, fill, run⟩ := bound run
    obtain ⟨t1, prev, run⟩ := bound run
    obtain ⟨finish, made, run⟩ := bound run
    obtain ⟨t2, copy, run⟩ := bound run
    obtain ⟨⟨old, back1⟩, put, run⟩ := bound run
    obtain ⟨⟨r, t3, waiting⟩, place, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨fresh, q0, place0⟩ := placed_ok place
    simp only [WfqProof.index slot.active, bind_ok, lift] at run
    cases add : U64.checked_add n 1#u64 with
    | none => rw [add] at run; stopped run
    | some m =>
    rw [add] at run
    dsimp only at run
    kept run
    dsimp only at run
    kept run
    dsimp only at run
    obtain ⟨⟨_, back2⟩, put2, run⟩ := bound run
    cases same run
    refine ⟨fresh, onTime, room add, q0, ?_⟩
    past zero; past lent; past fill; past prev; past made; past copy; past put; past place0; past rfl; past WfqProof.index slot.active
    past congrArg ok add; past rfl; past rfl; past put2
    rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨⟨r, t⟩, advance, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨t1, prev, run⟩ := bound run
    obtain ⟨finish, made, run⟩ := bound run
    obtain ⟨t2, copy, run⟩ := bound run
    obtain ⟨⟨old, back1⟩, put, run⟩ := bound run
    obtain ⟨⟨r, t3, waiting⟩, place, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨fresh, q0, place0⟩ := placed_ok place
    simp only [WfqProof.index slot.active, bind_ok, lift] at run
    cases add : U64.checked_add n 1#u64 with
    | none => rw [add] at run; stopped run
    | some m =>
    rw [add] at run
    dsimp only at run
    kept run
    dsimp only at run
    kept run
    dsimp only at run
    obtain ⟨⟨_, back2⟩, put2, run⟩ := bound run
    cases same run
    refine ⟨fresh, onTime, room add, q0, ?_⟩
    past advance; past rfl; past prev; past made; past copy; past put; past place0; past rfl; past WfqProof.index slot.active
    past congrArg ok add; past rfl; past rfl; past put2
    rfl

/-- The specification's arrival adds one packet to its class and moves the clock to the
    present. -/
theorem enqueue_counts {line rate : Nat} {weights : List Nat} {before after : LeanGuard.Days.Semantics.Wfq.State}
    {c size now : Nat} {start finish : Rat}
    (run : LeanGuard.Days.Semantics.Wfq.enqueue line rate weights before c size now = .ok (after, start, finish)) :
    after.activePackets = before.activePackets.set c (before.activePackets.getD c 0 + 1) ∧ after.lastUpdatedNs = now := by
  unfold LeanGuard.Days.Semantics.Wfq.enqueue LeanGuard.Shared.require at run
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at run
  repeat' split at run
  all_goals first
    | cases run; exact ⟨rfl, rfl⟩
    | cases run

/-- The rank of a new packet in a WFQ queue. `out` is the state that holds its tag. -/
def tagRank (wfq out : WfqProof.State Library.Finish) (ids : List Nat) (p : Nat) : Nat :=
  WfqSpec.rank (WfqProof.tags Library.tag wfq.packet_finish_times) ids
    ((WfqProof.tags Library.tag out.packet_finish_times p).getD 0)

/-- **What the stamp of a new packet does to the clock and the queue.** -/
structure Stamped (wfq out : WfqProof.State Library.Finish) (packet : image.PacketDescriptor) (now : U64) : Prop where
  valid : WfqProof.Valid out
  bound : WfqProof.Bound Library.tag out.packet_finish_times packet.id.val
  other : ∀ k, k ≠ packet.id.val → Library.tag out.packet_finish_times k = Library.tag wfq.packet_finish_times k
  weights : out.weights = wfq.weights
  counts : (WfqProof.clock out).activePackets = (WfqProof.clock wfq).activePackets.set
    (WfqProof.classId wfq packet) (WfqProof.count wfq packet + 1)
  time : out.last_updated_ns = now

theorem stamp_joins {wfq out : WfqProof.State Library.Finish} {q q' : Library.Ids} {packet : image.PacketDescriptor}
    {now rate : U64} {node : event.NodeId} (valid : WfqProof.Valid wfq) (short : q.contents.length ≤ Usize.max)
    (all : ∀ id ∈ q.contents, WfqProof.Bound Library.tag wfq.packet_finish_times id.val)
    (order : WfqSpec.Ordered (WfqProof.tags Library.tag wfq.packet_finish_times) (q.contents.map UScalar.val))
    (run : stamp wfq q packet now rate node = ok (.Ok (), out, q')) :
    Stamped wfq out packet now ∧
      q'.contents = q.contents.insertIdx (tagRank wfq out (q.contents.map UScalar.val) packet.id.val) packet.id := by
  obtain ⟨fresh, onTime, room, _⟩ := stamped valid run
  obtain ⟨out', q1, start, finish, ran, fine, spec, tagged⟩ := WfqProof.enqueue_refines Rational.exact Library.table
    valid now rate node none onTime room line (Library.deque q short) all order fresh
  have ran' : stamp wfq q packet now rate node = ok (.Ok (), out', q1) := ran
  cases same (run.symm.trans ran')
  simp only [WfqSpec.enqueue, WfqProof.port, Bind.bind, Except.bind, Pure.pure, Except.pure] at spec
  cases step : LeanGuard.Days.Semantics.Wfq.enqueue 0 rate.val (WfqProof.weights wfq) (WfqProof.clock wfq)
      (LeanGuard.Days.Semantics.packetClass (WfqProof.packet packet) (WfqProof.weights wfq).length)
      (WfqProof.packet packet).sizeBytes now.val with
  | error _ => rw [step] at spec; cases spec
  | ok r =>
    obtain ⟨clock, start', finish'⟩ := r
    rw [step] at spec
    obtain ⟨ports, times⟩ := Prod.mk.inj (Except.ok.inj spec)
    obtain ⟨_, finishes⟩ := Prod.mk.inj times
    have clocks : clock = WfqProof.clock out := congrArg WfqSpec.Port.clock ports
    have lines := congrArg WfqSpec.Port.waiting ports
    obtain ⟨counts, moved⟩ := enqueue_counts step
    rw [clocks] at counts moved
    refine ⟨⟨fine, tagged.kept, tagged.other, tagged.same, counts, UScalar.eq_of_val_eq moved⟩, ?_⟩
    apply same_ids
    rw [List.map_insertIdx]
    unfold tagRank
    rw [tagged.tag, Option.getD_some, ← finishes]
    exact lines.symm

/-- **A packet that joins keeps the clock facts.** -/
theorem clock_join {kept kept' : Kept} {queue busy : List Nat} {ws bs : List Seen} {i : Nat} {stamp : Option Nat}
    {d packet : image.PacketDescriptor} {now : U64} (clock : Clock kept (queue ++ busy) (ws ++ bs))
    (size : ws.length = queue.length) (within : i ≤ queue.length) (new : packet.id.val ∉ queue ++ busy)
    (id : d.id = packet.id) (flow : d.flow = packet.flow)
    (step : (wfqOf kept' = none) ∨ ∃ wfq out, wfqOf kept = some wfq ∧ wfqOf kept' = some out ∧ Stamped wfq out packet now) :
    Clock kept' (queue.insertIdx i packet.id.val ++ busy) (ws.insertIdx i (some (stamp, d)) ++ bs) := by
  have named := clock.named
  rw [List.map_append, List.map_append] at named
  obtain ⟨names, rest⟩ := List.append_inj named (by simpa using size)
  have named' : (ws.insertIdx i (some (stamp, d)) ++ bs).map (fun x => x.map fun y => y.2.id.val) =
      (queue.insertIdx i packet.id.val ++ busy).map some := by
    rw [List.map_append, List.map_append, List.map_insertIdx, List.map_insertIdx, names, rest]
    simp [id]
  rcases step with none' | ⟨wfq, out, which, which', S⟩
  · exact ⟨named', by simp [none'], by simp [none'], by simp [none']⟩
  have perm : (descriptors (ws.insertIdx i (some (stamp, d)) ++ bs)).Perm (d :: descriptors (ws ++ bs)) := by
    have := ((List.perm_insertIdx (some (stamp, d)) ws (size ▸ within)).append_right bs).filterMap
      (fun x : Seen => x.map Prod.snd)
    simpa [descriptors] using this
  have others : ∀ e ∈ descriptors (ws ++ bs), e.id.val ≠ packet.id.val := by
    intro e mem same'
    obtain ⟨x, inside, eq⟩ := List.mem_filterMap.mp mem
    have : some e.id.val ∈ (ws ++ bs).map fun x => x.map fun y => y.2.id.val := by
      refine List.mem_map.mpr ⟨x, inside, ?_⟩
      cases x with
      | none => cases eq
      | some y => cases eq; rfl
    rw [clock.named] at this
    exact new (by simpa [same'] using this)
  have classes : ∀ e, WfqProof.classId out e = WfqProof.classId wfq e := fun e => by
    simp only [WfqProof.classId, WfqProof.weights, S.weights]
  have mine : WfqProof.classId wfq d = WfqProof.classId wfq packet := by
    simp only [WfqProof.classId, WfqProof.packet, LeanGuard.Days.Semantics.packetClass, flow]
  refine ⟨named', ?_, ?_, ?_⟩
  · intro w eq; cases which'.symm.trans eq; exact S.valid
  · intro w eq e mem
    cases which'.symm.trans eq
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | old
    · rw [id]; exact S.bound
    · obtain ⟨v, found, fine⟩ := clock.tagged wfq which e old
      exact ⟨v, by rw [S.other _ (others e old)]; exact found, fine⟩
  · intro w eq c bound
    cases which'.symm.trans eq
    rw [S.weights] at bound
    have before := clock.counted wfq which c bound
    have long : c < (WfqProof.clock wfq).activePackets.length := by
      simpa [WfqProof.clock, (clock.valid wfq which).counts] using bound
    rw [perm.countP_eq, List.countP_cons]
    simp only [classes, S.counts, mine]
    rw [List.getD_eq_getElem?_getD] at before ⊢
    by_cases mineC : WfqProof.classId wfq packet = c
    · subst mineC
      rw [List.getElem?_set_self long]
      rw [WfqProof.count, List.getD_eq_getElem?_getD, before]
      simp
    · rw [List.getElem?_set_ne mineC, before]
      simp [mineC]

end DispatchProof.SwitchArrive
