import Proof.Dispatch.Started
import Proof.Dispatch.SwitchPause

/-! # The byte counters and the class orders at the start of a run

`derive_switch_queues` reads each switch queue once (`restore_queue`). It counts the bytes
of the queue, and builds the class order of a FIFO queue with PFC that starts with a paused
class. `Starts.metered` says this of each counter, `Starts.ordered` of each class order. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime SwitchArm

/-- A successful push appends. -/
private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {a : α} (run : alloc.vec.Vec.push v a = ok w) :
    w.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

/-- `bytes` are the counters of the first queues of a switch LP. -/
private def Metered (packets : Store) (node : event.NodeId) (queues : List image.SwitchQueueState)
    (bytes : List U64) : Prop :=
  ∀ j q, queues[j]? = some q → j < bytes.length → ∃ m b, bytes[j]? = some m ∧
    scalar.restore_queue packets node q = ok (.Ok (m, b))

/-- Each listed queue starts with a paused class. -/
private def Paused (packets : Store) (switches : List image.SwitchState) (z : Usize × Usize) : Prop :=
  ∃ s q node m, switches[z.1.val]? = some s ∧ s.queues.val[z.2.val]? = some q ∧
    scalar.restore_queue packets node q = ok (.Ok (m, true))

private theorem queues_metered {packets : Store} {node : event.NodeId} {slot : Usize} {switches : List image.SwitchState}
    {s : image.SwitchState} (own : switches[slot.val]? = some s) {queues : Slice image.SwitchQueueState}
    (whole : queues.val = s.queues.val) (n : Nat) :
    ∀ {paused paused' : alloc.vec.Vec (Usize × Usize)} {bytes out : alloc.vec.Vec U64} {i : Usize},
      queues.val.length - i.val = n → bytes.val.length = i.val → i.val ≤ queues.val.length →
      Metered packets node queues.val bytes.val →
      (∀ z ∈ paused.val, Paused packets switches z) →
      scalar.queue_bytes_loop packets node slot queues paused bytes i = ok (.Ok out, paused') →
      out.val.length = queues.val.length ∧ Metered packets node queues.val out.val ∧
        ∀ z ∈ paused'.val, Paused packets switches z := by
  induction n with
  | zero =>
    intro paused paused' bytes out i left size inside filled old run
    rw [scalar.queue_bytes_loop] at run
    have stop : ¬ i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨by omega, filled, old⟩
  | succ n ih =>
    intro paused paused' bytes out i left size inside filled old run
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
    refine ih (by omega) (by rw [put]; simp; omega) (by omega) ?_ ?_ run
    · intro k q' at' low
      rw [put, List.length_append, List.length_singleton] at low
      rcases Nat.lt_or_ge k bytes.val.length with before | now
      · obtain ⟨m', b', eq, ran⟩ := filled k q' at' before
        exact ⟨m', b', by rw [put, List.getElem?_append_left before]; exact eq, ran⟩
      · obtain rfl : k = i.val := by omega
        obtain rfl := Option.some.inj (at'.symm.trans here)
        exact ⟨m, b, by rw [put, ← size]; simp, count⟩
    · intro z mem
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at note; cases same note; exact old z mem
      | true =>
        simp only [↓reduceIte] at note
        rw [pushed note] at mem
        rcases List.mem_append.mp mem with before | now
        · exact old z before
        · obtain rfl := List.mem_singleton.mp now
          exact ⟨s, q, node, m, own, whole ▸ here, count⟩

private theorem switches_metered {packets : Store} {owners : Slice (Option event.NodeId)}
    {switches : Slice image.SwitchState} (n : Nat) :
    ∀ {paused paused' : alloc.vec.Vec (Usize × Usize)} {bytes out : alloc.vec.Vec (alloc.vec.Vec U64)} {i : Usize},
      switches.val.length - i.val = n → bytes.val.length = i.val → i.val ≤ switches.val.length →
      (∀ (j : Nat) s, switches.val[j]? = some s → j < bytes.val.length → ∃ row node, bytes.val[j]? = some row ∧
        row.val.length = s.queues.val.length ∧ Metered packets node s.queues.val row.val) →
      (∀ z ∈ paused.val, Paused packets switches.val z) →
      scalar.switch_bytes_loop packets owners switches paused bytes i = ok (.Ok out, paused') →
      out.val.length = switches.val.length ∧
      (∀ (j : Nat) s, switches.val[j]? = some s → j < out.val.length → ∃ row node, out.val[j]? = some row ∧
        row.val.length = s.queues.val.length ∧ Metered packets node s.queues.val row.val) ∧
      ∀ z ∈ paused'.val, Paused packets switches.val z := by
  induction n with
  | zero =>
    intro paused paused' bytes out i left size inside filled old run
    rw [scalar.switch_bytes_loop] at run
    have stop : ¬ i < switches.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨by omega, filled, old⟩
  | succ n ih =>
    intro paused paused' bytes out i left size inside filled old run
    rw [scalar.switch_bytes_loop] at run
    have more : i < switches.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [more, ↓reduceIte] at run
    obtain ⟨owner, _, run⟩ := bound run
    cases owner with
    | none =>
      obtain ⟨_, _, run⟩ := bound run
      simp at run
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
    unfold scalar.queue_bytes at count
    obtain ⟨long, meters, listed⟩ := queues_metered (s := s) here (by simp [alloc.vec.Vec.deref, Slice.from_val]) _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) (by simp) (by intro k _ _ low; simp [alloc.vec.Vec.with_capacity] at low)
      old count
    have whole : s.queues.deref.val = s.queues.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    rw [whole] at long meters
    refine ih (by omega) (by rw [put]; simp; omega) (by omega) ?_ listed run
    intro k s' at' low
    rw [put, List.length_append, List.length_singleton] at low
    rcases Nat.lt_or_ge k bytes.val.length with before | now
    · obtain ⟨row', node', eq, rest⟩ := filled k s' at' before
      exact ⟨row', node', by rw [put, List.getElem?_append_left before]; exact eq, rest⟩
    · obtain rfl : k = i.val := by omega
      obtain rfl := Option.some.inj (at'.symm.trans here)
      exact ⟨row, node, by rw [put, ← size]; simp, long, meters⟩

private abbrev pairs := Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize

private theorem put_in {k : Usize × Usize} {v : Order} : ∀ {es out : List ((Usize × Usize) × Order)},
    Entries.place pairs.cmp k v es = ok out → ∀ e ∈ out, e ∈ es ∨ e = (k, v)
  | [], out, run, e, mem => by cases same run; exact .inr (List.mem_singleton.mp mem)
  | (t, w) :: es, out, run, e, mem => by
    rw [Entries.place] at run
    obtain ⟨c, _, run⟩ := bound run
    have rest (run : (do let tail ← Entries.place pairs.cmp k v es; ok ((t, w) :: tail)) = ok out) :
        e ∈ (t, w) :: es ∨ e = (k, v) := by
      obtain ⟨tail, inner, run⟩ := bound run
      cases same run
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl List.mem_cons_self
      · exact (put_in inner e mem).imp_left (List.mem_cons_of_mem _)
    cases c with
    | lt =>
      cases same run
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr rfl
      · exact .inl mem
    | eq => exact rest run
    | gt => exact rest run

/-- An entry after an insert is an old one or the new one. -/
private theorem inserted {m m' : alloc.collections.btree.map.BTreeMap (Usize × Usize) Order alloc.alloc.Global}
    {k : Usize × Usize} {v : Order} {old : Option Order}
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone pairs m k v =
      ok (old, m')) : ∀ e ∈ m'.entries, e ∈ m.entries ∨ e = (k, v) := by
  intro e mem
  unfold alloc.collections.btree.map.BTreeMap.insert Entries.insert at run
  obtain ⟨⟨was, es⟩, inner, eq⟩ := bound run
  cases same eq
  obtain ⟨found, search, inner⟩ := bound inner
  have around := SwitchReady.split_at (found := found) search
  cases found with
  | none =>
    obtain ⟨es', place, inner⟩ := bound inner
    cases same inner
    exact put_in place e mem
  | some hit =>
    obtain ⟨front, t, w, rest⟩ := hit
    obtain ⟨all, one, two, _⟩ := around
    cases same inner
    have key : t = k := Prod.ext (UScalar.eq_of_val_eq one) (UScalar.eq_of_val_eq two)
    change e ∈ front ++ (t, v) :: rest at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (by rw [all]; exact List.mem_append_left _ mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (by rw [key])
      · exact .inl (by rw [all]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem))

/-- The order of one queue, built from its packets. -/
private def Built (net : image.SimulationImage) (packets : Store) (switches : List image.SwitchState)
    (e : (Usize × Usize) × Order) : Prop :=
  ∃ s q left right, switches[e.1.1.val]? = some s ∧ s.queues.val[e.1.2.val]? = some q ∧
    alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (left, right) ∧
    scalar.class_order net packets (left, right) = ok (.Ok e.2)

private theorem orders_built {net : image.SimulationImage} {packets : Store} {switches : Slice image.SwitchState}
    {queues : Slice (Usize × Usize)} (n : Nat) :
    ∀ {orders out : alloc.collections.btree.map.BTreeMap (Usize × Usize) Order alloc.alloc.Global} {i : Usize},
      queues.val.length - i.val = n →
      (∀ e ∈ orders.entries, e.1 ∈ queues.val ∧ Built net packets switches.val e) →
      scalar.class_orders_loop net packets switches queues orders i = ok (.Ok out) →
      ∀ e ∈ out.entries, e.1 ∈ queues.val ∧ Built net packets switches.val e := by
  induction n with
  | zero =>
    intro orders out i left old run
    rw [scalar.class_orders_loop] at run
    have stop : ¬ i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact old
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
    refine ih (by omega) (fun e mem => ?_) run
    rcases inserted put e mem with before | rfl
    · exact old e before
    · exact ⟨List.mem_of_getElem? (slice_at read), s, q, front, back, slice_at own, vec_at port, cut, build⟩

section Starts

variable {im : Image} {mode : scalar.ObservationMode} {x : State} (h : Starts im mode x)

include h in
/-- **Each byte counter is the count of its queue.** -/
theorem Starts.metered {i : Nat} {s : image.SwitchState} (own : x.switch_states.val[i]? = some s) :
    ∃ row node, x.switch_queue_bytes.val[i]? = some row ∧ row.val.length = s.queues.val.length ∧
      ∀ (j : Nat) q, s.queues.val[j]? = some q → ∃ m b, row.val[j]? = some m ∧
        scalar.restore_queue x.packets node q = ok (.Ok (m, b)) := by
  obtain ⟨owners, bytes, paused, count, box, _⟩ := h.derived
  unfold scalar.switch_bytes at count
  have whole : x.switch_states.deref.val = x.switch_states.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨long, meters, _⟩ := switches_metered _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp)
    (by intro k _ _ low; simp [alloc.vec.Vec.with_capacity] at low) (by intro z mem; cases mem) count
  rw [whole] at long meters
  have low := (List.getElem?_eq_some_iff.mp own).1
  obtain ⟨row, node, at', size, each⟩ := meters i s own (by omega)
  have boxed : x.switch_queue_bytes.val = bytes.val := by
    unfold alloc.vec.Vec.into_boxed_slice at box; rw [← same box]; exact Slice.from_val _ _
  exact ⟨row, node, boxed ▸ at', size, fun j q here => each j q here (by
    have := (List.getElem?_eq_some_iff.mp here).1; omega)⟩

private theorem copies_at {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} {i : Nat} {a : α} {b : β}
    (copies : List.Forall₂ r xs ys) (left : xs[i]? = some a) (right : ys[i]? = some b) : r a b := by
  obtain ⟨_, each⟩ := List.forall₂_iff_get.mp copies
  obtain ⟨low, eq⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨low', eq'⟩ := List.getElem?_eq_some_iff.mp right
  simpa only [List.get_eq_getElem, eq, eq'] using each i low low'

include h in
theorem Starts.copyAt {i j : Nat} {s s' : image.SwitchState} {q q' : image.SwitchQueueState}
    (left : im.switch_states.val[i]? = some s) (right : x.switch_states.val[i]? = some s')
    (before : s.queues.val[j]? = some q) (after : s'.queues.val[j]? = some q') : QueueCopy q q' :=
  copies_at (copies_at h.switches left right).2 before after

include h in
/-- **A class order at the start is the one of its queue**, and the queue starts with a paused class. -/
theorem Starts.orderedAt {i j : Nat} {o : Order} (has : orderAt x.switch_pfc_orders i j = some o) :
    ∃ s q left right node m, x.switch_states.val[i]? = some s ∧ s.queues.val[j]? = some q ∧
      scalar.restore_queue x.packets node q = ok (.Ok (m, true)) ∧
      alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (left, right) ∧
      scalar.class_order x.image x.packets (left, right) = ok (.Ok o) := by
  obtain ⟨owners, bytes, paused, count, _, none' | ⟨map, is, build⟩⟩ := h.derived
  · rw [none'] at has; cases has
  unfold scalar.switch_bytes at count
  have whole : x.switch_states.deref.val = x.switch_states.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨_, _, listed⟩ := switches_metered _ rfl (by simp [alloc.vec.Vec.with_capacity]) (Nat.zero_le _)
    (by intro k _ _ low; cases low) (by intro z mem; cases mem) count
  unfold scalar.class_orders at build
  obtain ⟨start, new, build⟩ := bound build
  cases same new
  have all := orders_built _ rfl (by intro e mem; cases mem) build
  rw [is] at has
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp (show (map.entries.find? _).map _ = some o from has)
  obtain ⟨one, two⟩ : e.1.1.val = i ∧ e.1.2.val = j := by simpa using List.find?_some found
  obtain ⟨mem, s, q, left, right, own, port, cut, made⟩ := all e (List.mem_of_find?_eq_some found)
  obtain ⟨s', q', node, m, own', port', paused'⟩ := listed e.1 (by simpa [alloc.vec.Vec.deref, Slice.from_val] using mem)
  rw [whole] at own own'
  obtain rfl := Option.some.inj (own.symm.trans own')
  obtain rfl := Option.some.inj (port.symm.trans port')
  exact ⟨s, q, left, right, node, m, one ▸ own, two ▸ port, paused', cut, made⟩

include h in
theorem Starts.ordered {i : Nat} {o : Order} (has : orderAt x.switch_pfc_orders i = some o) :
    ∃ s q left right node m, x.switch_states.val[i]? = some s ∧ s.queues.val[0]? = some q ∧
      scalar.restore_queue x.packets node q = ok (.Ok (m, true)) ∧
      alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (left, right) ∧
      scalar.class_order x.image x.packets (left, right) = ok (.Ok o) := by
  exact h.orderedAt (j := 0) has

end Starts

end DispatchProof.Start
