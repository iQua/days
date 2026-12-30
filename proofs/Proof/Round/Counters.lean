import Proof.Dispatch.Restored
import Proof.Local.SwitchPause

/-! # The byte counters and the class orders of a switch, in both engines

`derive_switch_queues` reads each switch queue once. It counts the bytes of the queue, and builds a class order if the queue starts with a paused class.
Each result depends on the queue and on the packets that wait in it, and on nothing else. So the worker of a switch, which has this switch at slot 0 and has
its packets, starts with the counters and with the class orders of the serial engine. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof
open DispatchProof.Start hiding State
open DispatchProof.SwitchArm (packets)

/-! ## What a look-up says -/

abbrev Packets := packet_store.PacketStore scalar.ResidentPacket
abbrev inv (t : Packets) : Prop := StoreProof.StoreInv StoreProof.payloadOf t
abbrev found (t : Packets) : Nat → Option Entry := StoreProof.specOf StoreProof.storeView t

/-- Both tables have the same descriptor of `p`, or neither has the packet. -/
def SameAt (a b : Packets) (p : Nat) : Prop := (found a p).map (·.descriptor) = (found b p).map (·.descriptor)

private theorem got {a : Packets} (h : inv a) (p : event.PayloadId) :
    packet_store.PacketStore.get StoreProof.residentInst StoreProof.copyInst a p = ok (StoreProof.storeView a p.val) := by
  rw [StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf StoreProof.reads a h p, StoreProof.storeView_eq]

private theorem views {a b : Packets} {p : Nat} (r : SameAt a b p) :
    (StoreProof.storeView a p).map (·.descriptor) = (StoreProof.storeView b p).map (·.descriptor) := by
  simpa [SameAt, found, StoreProof.specOf, Option.map_map, Function.comp_def, StoreProof.entryOf] using r

variable {a b : Packets} (ha : inv a) (hb : inv b)

include ha hb in
theorem resident_same {p : event.PayloadId} (r : SameAt a b p.val) : scalar.resident_packet a p = scalar.resident_packet b p := by
  have eq := views r
  unfold scalar.resident_packet
  rw [show packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy a p = _ from got ha p,
    show packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy b p = _ from got hb p, bind_ok, bind_ok]
  cases x : StoreProof.storeView a p.val <;> cases y : StoreProof.storeView b p.val <;> rw [x, y] at eq <;> simp at eq
  simp [core.option.Option.map, scalar.resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once, eq]

abbrev sizeOf (t : Packets) (p : event.PayloadId) : Result (Option U64) :=
  scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64.call t p

include ha hb in
theorem size_same {p : event.PayloadId} (r : SameAt a b p.val) : sizeOf a p = sizeOf b p := by
  have eq := views r
  unfold sizeOf scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64.call
  rw [show packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy a p = _ from got ha p,
    show packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy b p = _ from got hb p, bind_ok, bind_ok]
  cases x : StoreProof.storeView a p.val <;> cases y : StoreProof.storeView b p.val <;> rw [x, y] at eq <;> simp at eq
  simp [core.option.Option.map, scalar.restore_queue.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ResidentPacketU64.call_once, eq]

/-! ## One queue -/

/-- The two slices of a queue. -/
theorem sliced {q : HostArm.Contents} {left right : Slice event.PayloadId} (cut : alloc.collections.vec_deque.VecDeque.as_slices q = ok (left, right)) :
    left.val ++ right.val = q.contents := by
  unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
  split at cut
  · cases same cut; simp [Slice.from_val]
  · simp at cut

/-- The packet at a place of a queue is one of its two slices. -/
private theorem at_mem {left right : Slice event.PayloadId} {i : Usize} {p : event.PayloadId}
    (run : scalar.pfc.at event.PayloadId.Insts.CoreMarkerCopy left right i = ok p) : p ∈ left.val ∨ p ∈ right.val := by
  unfold scalar.pfc.at at run
  dsimp only at run
  split at run
  · exact .inl (List.mem_of_getElem? (slice_at run))
  · obtain ⟨j, _, run⟩ := bound run
    exact .inr (List.mem_of_getElem? (slice_at run))

private theorem size_loop {left right : Slice event.PayloadId} {node node' : event.NodeId} {build : Bool}
    (same' : ∀ p, p ∈ left.val ∨ p ∈ right.val → sizeOf a p = sizeOf b p) (n : Nat) : ∀ {i : Usize} {m : U64} {u v : U64 × Bool},
      left.val.length + right.val.length - i.val = n →
      scalar.pfc.order.restore_loop scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64 node left right a build m i = ok (.Ok u) →
      scalar.pfc.order.restore_loop scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64 node' left right b build m i = ok (.Ok v) → u = v := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i m u v size one two
    rw [scalar.pfc.order.restore_loop] at one two
    obtain ⟨k, sum, one⟩ := bound one
    simp only [sum, bind_ok] at two
    split at one
    · rename_i more
      simp only [more, ite_true] at two
      obtain ⟨p, place, one⟩ := bound one
      simp only [place, bind_ok] at two
      obtain ⟨o, size', one⟩ := bound one
      have size'' : sizeOf b p = ok o := (same' p (at_mem place)).symm.trans size'
      rw [show scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64.call b p = ok o from size'', bind_ok] at two
      cases o with
      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one
      | some w =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at one two
      cases add : U64.checked_add m w with
      | none => simp [add, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one
      | some s =>
      simp only [add, bind_ok] at one two
      obtain ⟨j, step, one⟩ := bound one
      simp only [step, bind_ok] at two
      have step := next step
      have less : i.val < left.val.length + right.val.length := by
        have total : k.val = left.val.length + right.val.length := by
          have := UScalar.add_equiv left.len right.len
          rw [sum] at this
          simpa using this.2.1
        have : i.val < k.val := by simpa using more
        omega
      exact ih _ (by omega) rfl one two
    · rename_i done
      simp only [done, ite_false] at two
      cases same one; cases same two; rfl

include ha hb in
/-- **The bytes of a queue and whether it needs a class order** are the same for two tables that have the same packets of the queue. -/
theorem restored_same {node node' : event.NodeId} {q : image.SwitchQueueState} {u v : U64 × Bool} (reads : ∀ p ∈ q.queue.contents, SameAt a b p.val)
    (one : scalar.restore_queue a node q = ok (.Ok u)) (two : scalar.restore_queue b node' q = ok (.Ok v)) : u = v := by
  unfold scalar.restore_queue at one two
  obtain ⟨sets, which, one⟩ := bound one
  obtain ⟨sets', which', two⟩ := bound two
  cases same (which.symm.trans which')
  obtain ⟨fifo, kind, one⟩ := bound one
  obtain ⟨fifo', kind', two⟩ := bound two
  cases same (kind.symm.trans kind')
  obtain ⟨⟨left, right⟩, cut, one⟩ := bound one
  simp only [cut, bind_ok, uncurry] at two
  simp only [uncurry] at one
  have all := (sliced cut)
  unfold scalar.pfc.order.restore at one two
  obtain ⟨build, need, one⟩ := bound one
  obtain ⟨build', need', two⟩ := bound two
  cases same (need.symm.trans need')
  exact size_loop (fun p mem => size_same ha hb (reads p (all ▸ List.mem_append.mpr mem))) _ rfl one two

abbrev ringOps := alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane

private theorem order_loop {T : Type} {read : core.ops.function.Fn T event.PayloadId (core.result.Result Usize scalar.ExecutionError)} {s t : T}
    {left right : Slice event.PayloadId} (same' : ∀ p, p ∈ left.val ∨ p ∈ right.val → read.call s p = read.call t p) (n : Nat) : ∀ {i : Usize} {o u v : Order},
      left.val.length + right.val.length - i.val = n →
      scalar.pfc.order.PfcClassOrder.build_loop ringOps read left right s o i = ok (.Ok u) →
      scalar.pfc.order.PfcClassOrder.build_loop ringOps read left right t o i = ok (.Ok v) → u = v := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i o u v size one two
    rw [scalar.pfc.order.PfcClassOrder.build_loop.eq_def] at one two
    obtain ⟨k, sum, one⟩ := bound one
    simp only [sum, bind_ok] at two
    split at one
    · rename_i more
      simp only [more, ite_true] at two
      obtain ⟨p, place, one⟩ := bound one
      simp only [place, bind_ok] at two
      obtain ⟨r, call, one⟩ := bound one
      have call' := (same' p (at_mem place)).symm.trans call
      simp only [call', bind_ok] at two
      obtain ⟨c, branch, one⟩ := bound one
      simp only [branch, bind_ok] at two
      rcases carried branch with ⟨c, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one
      obtain ⟨o', push, one⟩ := bound one
      simp only [push, bind_ok] at two
      obtain ⟨j, step, one⟩ := bound one
      simp only [step, bind_ok] at two
      have step := next step
      have less : i.val < left.val.length + right.val.length := by
        have total : k.val = left.val.length + right.val.length := by
          have := UScalar.add_equiv left.len right.len
          rw [sum] at this
          simpa using this.2.1
        have : i.val < k.val := by simpa using more
        omega
      exact ih _ (by omega) rfl one two
    · rename_i done
      simp only [done, ite_false] at two
      cases same one; cases same two; rfl

include ha hb in
/-- **The class order of a queue** is the same for two tables that have the same packets of the queue. -/
theorem class_order_same {net : image.SimulationImage} {left right : Slice event.PayloadId} {u v : Order} (reads : ∀ p ∈ left.val ++ right.val, SameAt a b p.val)
    (one : scalar.class_order net a (left, right) = ok (.Ok u)) (two : scalar.class_order net b (left, right) = ok (.Ok v)) : u = v := by
  unfold scalar.class_order at one two
  obtain ⟨classes, blank, one⟩ := bound one
  obtain ⟨classes', blank', two⟩ := bound two
  cases same (blank.symm.trans blank')
  refine order_loop (fun p mem => ?_) _ rfl one two
  change scalar.class_order.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError.call (a, net) p =
    scalar.class_order.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError.call (b, net) p
  unfold scalar.class_order.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError.call
  change (do let r ← scalar.resident_packet a p; _) = (do let r ← scalar.resident_packet b p; _)
  rw [resident_same ha hb (reads p (List.mem_append.mpr mem))]; rfl

/-! ## All queues -/

/-- The queue `j` of the switch at slot `i` is in the list. -/
def Has (l : List (Usize × Usize)) (i j : Nat) : Prop := ∃ z ∈ l, z.1.val = i ∧ z.2.val = j

theorem Has.snoc {l : List (Usize × Usize)} {z : Usize × Usize} {i j : Nat} : Has (l ++ [z]) i j ↔ Has l i j ∨ (z.1.val = i ∧ z.2.val = j) := by
  simp only [Has, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨y, mem | rfl, eq⟩
    · exact .inl ⟨y, mem, eq⟩
    · exact .inr eq
  · rintro (⟨y, mem, eq⟩ | eq)
    · exact ⟨y, .inl mem, eq⟩
    · exact ⟨z, .inr rfl, eq⟩

/-- `bytes` are the counters of the first queues of the switch at slot `slot`, and the list has those of them that need a class order. -/
private def Metered (t : Packets) (node : event.NodeId) (slot : Nat) (queues : List image.SwitchQueueState) (bytes : List U64) (paused : List (Usize × Usize)) : Prop :=
  (∀ j q, queues[j]? = some q → j < bytes.length → ∃ m b, bytes[j]? = some m ∧ scalar.restore_queue t node q = ok (.Ok (m, b)) ∧ (Has paused slot j ↔ b = true)) ∧
    ∀ j, Has paused slot j → j < bytes.length

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

private theorem queues_loop {t : Packets} {node : event.NodeId} {slot : Usize} {queues : Slice image.SwitchQueueState} (n : Nat) :
    ∀ {paused paused' : alloc.vec.Vec (Usize × Usize)} {bytes out : alloc.vec.Vec U64} {i : Usize},
      queues.val.length - i.val = n → bytes.val.length = i.val → i.val ≤ queues.val.length → Metered t node slot.val queues.val bytes.val paused.val →
      scalar.queue_bytes_loop t node slot queues paused bytes i = ok (.Ok out, paused') →
      out.val.length = queues.val.length ∧ Metered t node slot.val queues.val out.val paused'.val ∧ ∀ i j, i ≠ slot.val → (Has paused'.val i j ↔ Has paused.val i j) := by
  induction n with
  | zero =>
    intro paused paused' bytes out i left size inside old run
    rw [scalar.queue_bytes_loop] at run
    have stop : ¬ i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨by omega, old, fun _ _ _ => .rfl⟩
  | succ n ih =>
    intro paused paused' bytes out i left size inside old run
    rw [scalar.queue_bytes_loop] at run
    have more : i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [more, ↓reduceIte] at run
    obtain ⟨q, read, run⟩ := bound run
    have here := slice_at read
    obtain ⟨r, count, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨m, b⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨paused1, note, run⟩ := bound run
    obtain ⟨bytes1, put, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have put := pushed put
    have step := next step
    have marks : ∀ i' j', Has paused1.val i' j' ↔ Has paused.val i' j' ∨ (b = true ∧ slot.val = i' ∧ i.val = j') := fun i' j' => by
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at note; cases same note; simp
      | true => simp only [↓reduceIte] at note; rw [pushed note, Has.snoc]; simp
    have fresh : ¬Has paused.val slot.val i.val := fun has => by have := old.2 _ has; omega
    obtain ⟨long, meters, rest⟩ := ih (by omega) (by rw [put]; simp; omega) (by omega) (paused := paused1) (bytes := bytes1) ⟨fun k q' at' low => by
      rw [put, List.length_append, List.length_singleton] at low
      rcases Nat.lt_or_ge k bytes.val.length with before | now
      · obtain ⟨m', b', eq, ran, flag⟩ := old.1 k q' at' before
        refine ⟨m', b', by rw [put, List.getElem?_append_left before]; exact eq, ran, (marks _ _).trans ?_⟩
        rw [← flag]
        exact or_iff_left fun h => by omega
      · obtain rfl : k = i.val := by omega
        obtain rfl := Option.some.inj (at'.symm.trans here)
        refine ⟨m, b, by rw [put, ← size]; simp, count, (marks _ _).trans ?_⟩
        simp [fresh], fun k has => by
      rw [put, List.length_append, List.length_singleton]
      rcases (marks _ _).mp has with has | ⟨_, _, rfl⟩
      · have := old.2 _ has; omega
      · omega⟩ run
    exact ⟨long, meters, fun i' j' away => (rest i' j' away).trans ((marks i' j').trans (or_iff_left fun h => away h.2.1.symm))⟩

/-- What the list and the counters say about the first switches. -/
private def Metered' (t : Packets) (switches : List image.SwitchState) (bytes : List (alloc.vec.Vec U64)) (paused : List (Usize × Usize)) : Prop :=
  (∀ i s, switches[i]? = some s → i < bytes.length → ∃ row node, bytes[i]? = some row ∧ row.val.length = s.queues.val.length ∧
      Metered t node i s.queues.val row.val paused) ∧ ∀ i j, Has paused i j → i < bytes.length

private theorem switches_loop {t : Packets} {owners : Slice (Option event.NodeId)} {switches : Slice image.SwitchState} (n : Nat) :
    ∀ {paused paused' : alloc.vec.Vec (Usize × Usize)} {bytes out : alloc.vec.Vec (alloc.vec.Vec U64)} {i : Usize},
      switches.val.length - i.val = n → bytes.val.length = i.val → i.val ≤ switches.val.length → Metered' t switches.val bytes.val paused.val →
      scalar.switch_bytes_loop t owners switches paused bytes i = ok (.Ok out, paused') →
      out.val.length = switches.val.length ∧ Metered' t switches.val out.val paused'.val := by
  induction n with
  | zero =>
    intro paused paused' bytes out i left size inside old run
    rw [scalar.switch_bytes_loop] at run
    have stop : ¬ i < switches.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨by omega, old⟩
  | succ n ih =>
    intro paused paused' bytes out i left size inside old run
    rw [scalar.switch_bytes_loop] at run
    have more : i < switches.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [more, ↓reduceIte] at run
    obtain ⟨owner, _, run⟩ := bound run
    cases owner with
    | none => obtain ⟨_, _, run⟩ := bound run; simp at run
    | some node =>
    obtain ⟨s, read, run⟩ := bound run
    have here := slice_at read
    obtain ⟨⟨r, paused1⟩, count, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨row, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨bytes1, put, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have put := pushed put
    have step := next step
    have none' : ∀ j, ¬Has paused.val i.val j := fun j has => by have := old.2 _ _ has; omega
    unfold scalar.queue_bytes at count
    obtain ⟨long, meters, rest⟩ := queues_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp)
      ⟨by intro k _ _ low; simp [alloc.vec.Vec.with_capacity] at low, fun k has => absurd has (none' k)⟩ count
    have whole : s.queues.deref.val = s.queues.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    rw [whole] at long meters
    refine ih (by omega) (by rw [put]; simp; omega) (by omega) ⟨fun k s' at' low => ?_, fun k j' has => ?_⟩ run
    · rw [put, List.length_append, List.length_singleton] at low
      rcases Nat.lt_or_ge k bytes.val.length with before | now
      · obtain ⟨row', node', eq, size', each, few⟩ := old.1 k s' at' before
        have away : k ≠ i.val := by omega
        refine ⟨row', node', by rw [put, List.getElem?_append_left before]; exact eq, size', fun j q at' low => ?_, fun j has => few j ((rest k j away).mp has)⟩
        obtain ⟨m, b, one, two, three⟩ := each j q at' low
        exact ⟨m, b, one, two, (rest k j away).trans three⟩
      · obtain rfl : k = i.val := by omega
        obtain rfl := Option.some.inj (at'.symm.trans here)
        exact ⟨row, node, by rw [put, ← size]; simp, long, meters⟩
    · rw [put, List.length_append, List.length_singleton]
      by_cases eq : k = i.val
      · omega
      · have := old.2 _ _ ((rest k j' eq).mp has); omega

/-- The class order of the queue `j` of the switch at slot `i`. -/
private def Built (net : image.SimulationImage) (t : Packets) (switches : List image.SwitchState) (i j : Nat) (o : Order) : Prop :=
  ∃ s q left right, switches[i]? = some s ∧ s.queues.val[j]? = some q ∧ alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (left, right) ∧
    scalar.class_order net t (left, right) = ok (.Ok o)

private theorem orders_loop (x : State) {net : image.SimulationImage} {t : Packets} {switches : Slice image.SwitchState} {queues : Slice (Usize × Usize)} (n : Nat) :
    ∀ {orders out : scalar.PfcClassOrders} {i : Usize}, queues.val.length - i.val = n →
      (∀ a b, (order (some orders) a b = none ↔ ¬Has (queues.val.take i.val) a b) ∧ ∀ o, order (some orders) a b = some o → Built net t switches.val a b o) →
      scalar.class_orders_loop net t switches queues orders i = ok (.Ok out) →
      ∀ a b, (order (some out) a b = none ↔ ¬Has queues.val a b) ∧ ∀ o, order (some out) a b = some o → Built net t switches.val a b o := by
  induction n with
  | zero =>
    intro orders out i left old run
    rw [scalar.class_orders_loop] at run
    have stop : ¬ i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    rwa [List.take_of_length_le (by omega)] at old
  | succ n ih =>
    intro orders out i left old run
    rw [scalar.class_orders_loop] at run
    have more : i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [more, ↓reduceIte] at run
    obtain ⟨⟨slot, queue⟩, read, run⟩ := bound run
    obtain ⟨s, own, run⟩ := bound run
    obtain ⟨q, port, run⟩ := bound run
    obtain ⟨⟨front, back⟩, cut, run⟩ := bound run
    obtain ⟨r, build, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨o, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨was, orders1⟩, put, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    have now : ∀ a b, order (some orders1) a b = if a = slot.val ∧ b = queue.val then some o else order (some orders) a b := by
      obtain ⟨t', eq, all⟩ := installed (x := { x with switch_pfc_orders := some orders }) (y := { x with switch_pfc_orders := some orders1 }) (i := slot) (q := queue) (v := o) (by
        unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install
        simp [core.option.Option.is_none, put])
      obtain rfl : t' = some orders1 := (congrArg scalar.TransitionState.switch_pfc_orders eq).symm
      exact all
    refine ih (by omega) (fun a b => ?_) run
    rw [step, List.take_add_one, slice_at read, Option.toList_some, Has.snoc, now]
    split
    · rename_i is
      exact ⟨by simp [is.1, is.2], fun o' eq => by
        cases eq; exact ⟨s, q, front, back, is.1 ▸ slice_at own, is.2 ▸ vec_at port, cut, build⟩⟩
    · rename_i is
      exact ⟨(old a b).1.trans (not_congr (or_iff_left fun h => is ⟨h.1.symm, h.2.symm⟩).symm), (old a b).2⟩

/-! ## The state that a constructor returns -/

/-- What `derive_switch_queues` ran. -/
def Derives (x : State) : Prop := ∃ (owners : Slice (Option event.NodeId)) (bytes : alloc.vec.Vec (alloc.vec.Vec U64)) (paused : alloc.vec.Vec (Usize × Usize)),
  scalar.switch_bytes x.packets owners x.switch_states.deref (alloc.vec.Vec.new (Usize × Usize)) = ok (.Ok bytes, paused) ∧
    alloc.vec.Vec.into_boxed_slice alloc.alloc.Global bytes = ok x.switch_queue_bytes ∧
    ((paused.val = [] ∧ x.switch_pfc_orders = none) ∨
      ∃ map, x.switch_pfc_orders = some map ∧ scalar.class_orders x.image x.packets x.switch_states.deref paused.deref = ok (.Ok map))

theorem derives {x y : State} (run : scalar.TransitionState.derive_switch_queues x = ok (.Ok (), y)) (none' : x.switch_pfc_orders = none) : Derives y := by
  unfold scalar.TransitionState.derive_switch_queues at run
  obtain ⟨⟨o, im, owners⟩, pick, run⟩ := bound run
  obtain ⟨rfl, rfl⟩ : o = x.local_node ∧ im = x.image := by
    cases node : x.local_node with
    | none => simp only [node] at pick; obtain ⟨_, _, pick⟩ := bound pick; cases same pick; exact ⟨rfl, rfl⟩
    | some n => simp only [node] at pick; obtain ⟨_, _, pick⟩ := bound pick; cases same pick; exact ⟨node ▸ rfl, rfl⟩
  obtain ⟨⟨r, paused⟩, count, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨bytes, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨boxed, box, run⟩ := bound run
  obtain ⟨b, ask, run⟩ := bound run
  cases b with
  | true =>
    simp only [ite_true] at run; cases same run
    refine ⟨_, _, _, count, box, .inl ⟨?_, none'⟩⟩
    simpa [alloc.vec.Vec.is_empty] using ask
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨r, order, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨orders, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · cases same run; exact ⟨_, _, _, count, box, .inr ⟨_, rfl, order⟩⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- **The counters and class orders** of a state that a constructor returned. -/
theorem Derives.queues {x : State} (d : Derives x) {i : Nat} {s : image.SwitchState} (own : x.switch_states.val[i]? = some s) :
    ∃ row node, x.switch_queue_bytes.val[i]? = some row ∧ row.val.length = s.queues.val.length ∧
      (∀ j q, s.queues.val[j]? = some q → ∃ m b, row.val[j]? = some m ∧ scalar.restore_queue x.packets node q = ok (.Ok (m, b)) ∧
        (order x.switch_pfc_orders i j = none ↔ b = false)) ∧
      (∀ j o, order x.switch_pfc_orders i j = some o → Built x.image x.packets x.switch_states.val i j o) ∧
      ∀ j, s.queues.val.length ≤ j → order x.switch_pfc_orders i j = none := by
  obtain ⟨owners, bytes, paused, count, box, made⟩ := d
  unfold scalar.switch_bytes at count
  have whole : x.switch_states.deref.val = x.switch_states.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  have none' : ∀ i j, ¬Has [] i j := fun i j ⟨_, mem, _⟩ => nomatch mem
  have new' : ∀ i j, ¬Has (alloc.vec.Vec.new (Usize × Usize)).val i j := fun i j ⟨_, mem, _⟩ => by simp at mem
  obtain ⟨long, meters, few⟩ := switches_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp)
    ⟨by intro k _ _ low; simp [alloc.vec.Vec.with_capacity] at low, fun i j has => absurd has (new' i j)⟩ count
  rw [whole] at long meters
  have low := (List.getElem?_eq_some_iff.mp own).1
  obtain ⟨row, node, at', size, each, short⟩ := meters i s own (by omega)
  have boxed : x.switch_queue_bytes.val = bytes.val := by
    unfold alloc.vec.Vec.into_boxed_slice at box; rw [← same box]; exact Slice.from_val _ _
  have all : ∀ a b, (order x.switch_pfc_orders a b = none ↔ ¬Has paused.val a b) ∧ ∀ o, order x.switch_pfc_orders a b = some o → Built x.image x.packets x.switch_states.val a b o := by
    rcases made with ⟨nil, none''⟩ | ⟨map, is, build⟩
    · rw [nil, none'']; exact fun a b => ⟨⟨fun _ => none' a b, fun _ => rfl⟩, fun _ no => nomatch no⟩
    · unfold scalar.class_orders at build
      obtain ⟨start, new, build⟩ := bound build
      cases same new
      have := orders_loop x _ rfl (fun a b => ⟨⟨fun _ => by simpa using none' a b, fun _ => rfl⟩, fun o no => by cases (show (none : Option Order) = some o from no)⟩) build
      rw [is]; simpa [alloc.vec.Vec.deref, Slice.from_val] using this
  refine ⟨row, node, boxed ▸ at', size, fun j q here => ?_, fun j o has => (all i j).2 o has, fun j past => (all i j).1.mpr fun has => ?_⟩
  · obtain ⟨m, b, one, two, flag⟩ := each j q here (by have := (List.getElem?_eq_some_iff.mp here).1; omega)
    exact ⟨m, b, one, two, (all i j).1.trans ((not_congr flag).trans (by simp))⟩
  · have := short j has; omega

/-- There is one row of counters for each switch. -/
theorem Derives.long {x : State} (d : Derives x) : x.switch_queue_bytes.val.length = x.switch_states.val.length := by
  obtain ⟨owners, bytes, paused, count, box, _⟩ := d
  unfold scalar.switch_bytes at count
  have whole : x.switch_states.deref.val = x.switch_states.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  have new' : ∀ i j, ¬Has (alloc.vec.Vec.new (Usize × Usize)).val i j := fun i j ⟨_, mem, _⟩ => by simp at mem
  obtain ⟨long, _⟩ := switches_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp)
    ⟨by intro k _ _ low; simp [alloc.vec.Vec.with_capacity] at low, fun i j has => absurd has (new' i j)⟩ count
  rw [show x.switch_queue_bytes.val = bytes.val by unfold alloc.vec.Vec.into_boxed_slice at box; rw [← same box]; exact Slice.from_val _ _, long, whole]

/-- **The worker of a switch starts with the counters and the class orders of the serial engine**, if it has this switch and the packets of its queues. -/
theorem Derives.agrees {x y : State} (d : Derives x) (e : Derives y) (hx : inv x.packets) (hy : inv y.packets) (net : y.image = x.image) {i k : Nat} {s : image.SwitchState}
    (own : x.switch_states.val[i]? = some s) (mine : y.switch_states.val[k]? = some s) (reads : ∀ p ∈ lined s, SameAt x.packets y.packets p) :
    (∃ row, x.switch_queue_bytes.val[i]? = some row ∧ y.switch_queue_bytes.val[k]? = some row) ∧
      ∀ j, order x.switch_pfc_orders i j = order y.switch_pfc_orders k j := by
  obtain ⟨row, node, at', size, each, built, past⟩ := d.queues own
  obtain ⟨row', node', at'', size', each', built', past'⟩ := e.queues mine
  have near : ∀ {j : Nat} {q : image.SwitchQueueState}, s.queues.val[j]? = some q → ∀ p ∈ q.queue.contents, SameAt x.packets y.packets p.val := fun here p mem =>
    reads _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? here, List.mem_map_of_mem (List.mem_append_right _ mem)⟩)
  refine ⟨⟨row, at', ?_⟩, fun j => ?_⟩
  · rw [at'']
    refine congrArg some (alloc.vec.Vec.ext _ _ (List.ext_getElem? fun j => ?_))
    by_cases low : j < s.queues.val.length
    · obtain ⟨m, b, one, two, _⟩ := each j _ (List.getElem?_eq_getElem low)
      obtain ⟨m', b', one', two', _⟩ := each' j _ (List.getElem?_eq_getElem low)
      rw [one, one', (Prod.mk.inj (restored_same hx hy (near (List.getElem?_eq_getElem low)) two two')).1]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · by_cases low : j < s.queues.val.length
    · obtain ⟨m, b, _, two, flag⟩ := each j _ (List.getElem?_eq_getElem low)
      obtain ⟨m', b', _, two', flag'⟩ := each' j _ (List.getElem?_eq_getElem low)
      obtain rfl := (Prod.mk.inj (restored_same hx hy (near (List.getElem?_eq_getElem low)) two two')).2
      cases one : order x.switch_pfc_orders i j with
      | none => exact (flag'.mpr (flag.mp one)).symm
      | some o =>
        cases other : order y.switch_pfc_orders k j with
        | none => cases one.symm.trans (flag.mpr (flag'.mp other))
        | some o' =>
          obtain ⟨s₁, q, left, right, a₁, b₁, cut, make⟩ := built j o one
          obtain ⟨s₂, q', left', right', a₂, b₂, cut', make'⟩ := built' j o' other
          obtain rfl := Option.some.inj (own.symm.trans a₁)
          obtain rfl := Option.some.inj (mine.symm.trans a₂)
          obtain rfl := Option.some.inj (b₁.symm.trans b₂)
          cases same (cut.symm.trans cut')
          rw [net] at make'
          exact congrArg some (class_order_same hx hy (fun p mem => near b₁ p (sliced cut ▸ mem)) make make')
    · rw [past j (by omega), past' j (by omega)]

end RoundProof.Opening
