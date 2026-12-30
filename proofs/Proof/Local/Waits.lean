import Proof.Local.SwitchState

/-! # What a call does to a queue of waiting packets

A packet joins a queue only if it arrives or is made, and a packet that goes into service leaves the queue. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same waitingPackets high)

variable {q q' : Library.Ids} {p : event.PayloadId}

abbrev lineOps := alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting

/-- The queue `q'` is `q` without some packets. -/
def Within (q q' : Library.Ids) : Prop := ∀ p ∈ q'.contents, p ∈ q.contents
/-- `p` waited in `q`. If no packet waits twice, it no longer waits. -/
def Took (q : Library.Ids) (p : event.PayloadId) (q' : Library.Ids) : Prop := Within q q' ∧ p ∈ q.contents ∧ (q.contents.Nodup → p ∉ q'.contents)
/-- The packet `p` may have joined the queue. -/
def Joins (q : Library.Ids) (p : event.PayloadId) (q' : Library.Ids) : Prop := ∀ x ∈ q'.contents, x ∈ q.contents ∨ x = p

theorem popped {r} (run : Library.queueOps.pop q = ok (r, q')) : Within q q' ∧ ∀ p, r = some p → Took q p q' := by
  have sub : Within q q' := by cases same run; exact fun _ => List.mem_of_mem_tail
  refine ⟨sub, fun p first => ⟨sub, ?_⟩⟩
  cases same run
  refine ⟨List.mem_of_mem_head? first, fun once => ?_⟩
  obtain ⟨_ | ⟨p', rest⟩, w⟩ := q
  · cases first
  · cases first; exact (List.nodup_cons.mp once).1

theorem mem_removed {i o} (run : Library.queueOps.remove q i = ok (o, q')) (mem : p ∈ q'.contents) : p ∈ q.contents := by
  simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.remove,
    alloc.collections.vec_deque.VecDeque.remove] at run
  split at run <;> cases same run
  · exact mem
  · exact List.mem_of_mem_eraseIdx mem

theorem removed_queue {i r} (run : Library.queueOps.remove q i = ok (r, q')) : Within q q' ∧ ∀ p, r = some p → Took q p q' := by
  have sub : Within q q' := fun _ => mem_removed run
  simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.remove, alloc.collections.vec_deque.VecDeque.remove] at run
  split at run
  · cases same run; exact ⟨sub, nofun⟩
  · next at' =>
    cases same run
    refine ⟨sub, fun p first => ⟨sub, ?_⟩⟩
    cases first
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp at'
    refine ⟨eq ▸ List.getElem_mem fits, fun once mem => ?_⟩
    obtain ⟨j, _, other, same⟩ := List.mem_eraseIdx_iff_getElem.mp mem
    simp only [← eq] at same
    exact other (once.getElem_inj_iff.mp same)

theorem taken {α E : Type} {r : Option α} {e : E} {a : α} (run : core.option.Option.ok_or r e = ok (.Ok a)) : r = some a := by
  cases r <;> simp_all [core.option.Option.ok_or]

theorem put_joins {i} (run : lineOps.put q i p = ok q') : Joins q p q' := by
  simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting.put, alloc.collections.vec_deque.VecDeque.insert] at run
  split at run
  · cases same run; exact fun x mem => ((List.mem_insertIdx (by assumption)).mp mem).symm
  · simp at run

theorem append_joins (run : lineOps.append q p = ok q') : Joins q p q' := by
  cases same run
  exact fun x mem => by simpa using mem

theorem Joins.refl : Joins q p q := fun _ => .inl
/-- The packets that wait at the port, with its headers: one more in the queue of the data. -/
theorem Joins.waits {u u' : image.SwitchQueueState} (one : Joins u.queue p u'.queue) (same : high u'.pfc = high u.pfc := by rfl) :
    ∀ x ∈ waitingPackets u', x ∈ waitingPackets u ∨ x = p := fun x mem => by
  simp only [waitingPackets, List.mem_append, same] at mem ⊢
  exact mem.elim (fun h => .inl (.inl h)) fun h => (one x h).imp_left .inr
/-- A header joins the headers that wait. -/
theorem high_joins {u u' : image.SwitchQueueState} (one : ∀ x ∈ high u'.pfc, x ∈ high u.pfc ∨ x = p) (same : u'.queue = u.queue := by rfl) :
    ∀ x ∈ waitingPackets u', x ∈ waitingPackets u ∨ x = p := fun x mem => by
  simp only [waitingPackets, List.mem_append, same] at mem ⊢
  exact mem.elim (fun h => (one x h).imp_left .inl) fun h => .inl (.inr h)
theorem Joins.after {r : Library.Ids} (two : Joins r p q') (one : Joins q p r) : Joins q p q' := fun x mem => (two x mem).elim (one x) .inr

/-- A packet that is not kept has no place, or it is dropped. -/
theorem kept_choice {K C T : Type} {lanes : scalar.pfc.order.Lane K} {ctrl : scalar.pfc.reception.Controllers C}
    {policy : core.ops.function.FnOnce T Unit (core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError)}
    {e id packet flow inc b st pend drops rule a rest} (run : scalar.pfc.egress.arrive lanes ctrl policy e id packet flow inc b st pend drops rule = ok (.Ok a, rest))
    (gone : a.kept ≠ true) : a.choice = none ∨ a.choice = some .Drop := by
  have : Agree (fun x _ => ∀ a, x.1 = .Ok a → a.kept ≠ true → a.choice = none ∨ a.choice = some .Drop)
      (scalar.pfc.egress.arrive lanes ctrl policy e id packet flow inc b st pend drops rule)
      (scalar.pfc.egress.arrive lanes ctrl policy e id packet flow inc b st pend drops rule) := by
    unfold scalar.pfc.egress.arrive
    walk <;> (rename_i h no; cases h <;> first | exact .inl rfl | exact .inr rfl | contradiction)
  exact this _ _ run run a rfl gone

/-- The arrival at a queue: the packet of the event may join it, and it does not if it is dropped. -/
theorem arrive_joins {K C : Type} {lanes : scalar.pfc.order.Lane K} {ctrl : scalar.pfc.reception.Controllers C} {e id packet flow inc pol cap seed chosen b st pend drops place a b' pend' drops'}
    (run : scalar.queue.arrive lanes ctrl lineOps e id packet flow inc pol cap seed b st pend drops q place chosen = ok (.Ok a, b', pend', drops', q')) (key : p = e.payload) :
    Joins q p q' ∧ (a.kept ≠ true → q' = q) := by
  subst key
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r, _, _, _⟩, policy, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok r =>
  have choice := kept_choice policy
  simp only [uncurry] at run
  cases is : r.choice with
  | none => rw [is] at run; cases same run; exact ⟨.refl, fun _ => rfl⟩
  | some action =>
  rw [is] at run choice
  have out : action = .Enqueue ∨ action = .Mark → r.kept = true := fun no => by
    by_contra gone
    rcases choice gone with h | h <;> rcases no with rfl | rfl <;> cases h
  cases action <;> dsimp only at run
  case Enqueue | Mark =>
    have kept := out (by simp)
    split at run
    · obtain ⟨_, i, run⟩ := bound run; cases same run; exact ⟨append_joins i, fun no => absurd kept no⟩
    · obtain ⟨_, i, run⟩ := bound run; cases same run; exact ⟨put_joins i, fun no => absurd kept no⟩
    · cases same run; exact ⟨.refl, fun _ => rfl⟩
  all_goals (cases same run; exact ⟨.refl, fun _ => rfl⟩)

section wfq
variable {A T F N : Type} {X : scalar.wfq.Arithmetic A F N} {Y : scalar.wfq.Tags T F}

theorem place_joins {tags id f at' r tags'} (run : scalar.wfq.place X Y Library.queueOps lineOps tags q id f at' = ok (r, tags', q')) : Joins q id q' := by
  have : Agree (fun x _ => Joins q id x.2.2) (scalar.wfq.place X Y Library.queueOps lineOps tags q id f at') (scalar.wfq.place X Y Library.queueOps lineOps tags q id f at') := by
    unfold scalar.wfq.place
    walk <;> first | exact .refl | exact put_joins ‹_›
  exact this _ _ run run

theorem enqueue_joins {s packet now rate at' r s'} (run : scalar.wfq.enqueue X Y Library.queueOps lineOps s q packet now rate at' = ok (r, s', q')) : Joins q packet.id q' := by
  have : Agree (fun x _ => Joins q packet.id x.2.2) (scalar.wfq.enqueue X Y Library.queueOps lineOps s q packet now rate at') (scalar.wfq.enqueue X Y Library.queueOps lineOps s q packet now rate at') := by
    unfold scalar.wfq.enqueue
    walk <;> first | exact .refl | exact place_joins ‹_›
  exact this _ _ run run

end wfq

/-- The place of a packet in a WFQ queue. The other schedulers place it before. -/
theorem rank_joins {u u' : image.SwitchQueueState} {packet : Packet} {now rate node r} (run : scalar.switch.rank u packet now rate node = ok (r, u')) :
    Joins u.queue packet.id u'.queue ∧ u'.pfc = u.pfc := by
  have : Agree (fun x _ => Joins u.queue packet.id x.2.queue ∧ x.2.pfc = u.pfc) (scalar.switch.rank u packet now rate node) (scalar.switch.rank u packet now rate node) := by
    unfold scalar.switch.rank
    walk <;> first | exact ⟨.refl, rfl⟩ | exact .refl | exact enqueue_joins ‹_› | rfl
  exact this _ _ run run

/-- The place of a packet at a port with credits. -/
theorem join_joins {u u' : image.SwitchQueueState} {place} {packet : Packet} {now rate node r} (run : scalar.switch.join u place packet now rate node = ok (r, u')) :
    Joins u.queue packet.id u'.queue ∧ u'.pfc = u.pfc := by
  have : Agree (fun x _ => Joins u.queue packet.id x.2.queue ∧ x.2.pfc = u.pfc) (scalar.switch.join u place packet now rate node) (scalar.switch.join u place packet now rate node) := by
    unfold scalar.switch.join
    walk <;> first | exact append_joins ‹_› | exact put_joins ‹_› | exact rank_joins ‹_› | exact (rank_joins ‹_›).1 | exact (rank_joins ‹_›).2 | rfl
  exact this _ _ run run

/-- A port with credits keeps a packet unless its queue drops it. -/
theorem credit_kept {parent packet action i s e t busy pend drops depth one a r} (run : scalar.credit.arrive parent packet action i s e t busy pend drops depth one = ok (.Ok a, r))
    (joins : action ≠ .Drop) : a.kept = true := by
  have : Agree (fun x _ => ∀ a, x.1 = .Ok a → a.kept = true) (scalar.credit.arrive parent packet action i s e t busy pend drops depth one) (scalar.credit.arrive parent packet action i s e t busy pend drops depth one) := by
    unfold scalar.credit.arrive
    walk <;> (rename_i h; cases h <;> first | rfl | exact absurd rfl joins)
  exact this _ _ run run a rfl

/-- The credits of a port come back into its queue without a change of the packets. -/
theorem credit_queue {u : image.SwitchQueueState} {o back} (run : u.credit_state_mut = ok (o, back)) (x) : waitingPackets (back x) = waitingPackets u := by
  unfold image.SwitchQueueState.credit_state_mut at run
  obtain ⟨⟨_, _⟩, lent, run⟩ := bound run
  cases same run
  rcases u with ⟨_, _, _, _, _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _⟩), _, _, _⟩ <;>
    simp only [image.SwitchLinkControl.credit_in_mut] at lent <;> cases same lent <;> rfl

/-- The telemetry of a port comes back into its queue without a change of the packets. -/
theorem int_queue {u : image.SwitchQueueState} {o back} (run : u.int_state_mut = ok (o, back)) (x) : waitingPackets (back x) = waitingPackets u := by
  rcases u with ⟨_, _, _, _, _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩), _, _, _⟩ <;>
    simp only [image.SwitchQueueState.int_state_mut] at run <;> cases same run <;> first | rfl | (cases x <;> rfl)

/-! ## The place of the first packet that may leave -/

section first
variable {T : Type} {F : core.ops.function.Fn T event.PayloadId (core.result.Result Usize scalar.ExecutionError)} {c : T} {left right : Slice event.PayloadId} {i j k : Usize}

/-- The search names a packet by its place in the queue. -/
def Placed (q : List event.PayloadId) (r : core.result.Result (Option (Usize × event.PayloadId) × Usize) scalar.ExecutionError) : Prop :=
  ∀ j p n, r = .Ok (some (j, p), n) → q[j.val]? = some p

/-- The packet stands in the queue at this position. -/
def Stands (q : Library.Ids) (r : Option (Usize × event.PayloadId)) : Prop := ∀ j p, r = some (j, p) → q.contents[j.val]? = some p

theorem sum (add : i + j = ok k) : k.val = i.val + j.val := by
  have := UScalar.add_equiv i j
  rw [add] at this
  simpa using this.2.1

theorem at_place (run : scalar.pfc.at event.PayloadId.Insts.CoreMarkerCopy left right i = ok p) : (left.val ++ right.val)[i.val]? = some p := by
  unfold scalar.pfc.at at run
  dsimp only at run
  split at run
  · next less =>
    rw [List.getElem?_append_left (by simpa using less)]; exact slice_get run
  · next no =>
    obtain ⟨k, sub, run⟩ := bound run
    have := UScalar.sub_equiv i (Slice.len left)
    rw [sub] at this
    have eq : i.val = k.val + left.val.length := by simpa using this.2.1
    rw [List.getElem?_append_right (by omega), ← show k.val = i.val - left.val.length by omega]; exact slice_get run

theorem scan_place {part : Slice event.PayloadId} {base paused n} (i : Usize) (run : scalar.pfc.scan_slice_loop F part base paused c i = ok (.Ok (some (j, p), n))) :
    ∃ k, j.val = base.val + k ∧ part.val[k]? = some p := by
  rw [scalar.pfc.scan_slice_loop.eq_def] at run
  dsimp only at run
  split at run
  · next more =>
    obtain ⟨id, slot, run⟩ := bound run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err e => stopped run
    | Ok a =>
    kept run
    obtain ⟨b, _, run⟩ := bound run
    cases b with
    | true =>
      obtain ⟨next, add, run⟩ := bound run
      have := sum add
      have : i.val < part.val.length := by simpa using more
      exact scan_place next run
    | false =>
      obtain ⟨pos, add, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact ⟨_, sum add, slice_get slot⟩
  · obtain ⟨_, _, run⟩ := bound run
    cases same run
termination_by part.val.length - i.val
decreasing_by simp_all; omega

theorem whole_place {paused r} (run : scalar.pfc.scan F left right paused c = ok r) : Placed (left.val ++ right.val) r := by
  rintro j p n rfl
  obtain ⟨r, one, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok r =>
  kept run
  obtain ⟨hit, m⟩ := r
  cases hit with
  | some =>
    cases same run
    obtain ⟨k, at', here⟩ := scan_place _ one
    rw [at', show (0#usize).val + k = k from Nat.zero_add k, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]; exact here
  | none =>
    obtain ⟨k, at', here⟩ := scan_place _ run
    rw [at', List.getElem?_append_right (by simp)]; simpa using here

theorem first_place {o node paused r} (run : scalar.pfc.Waiting.first F ⟨(left, right), o⟩ node paused c = ok r) : Placed (left.val ++ right.val) r := by
  have : Agree (fun x _ => Placed (left.val ++ right.val) x) (scalar.pfc.Waiting.first F ⟨(left, right), o⟩ node paused c) (scalar.pfc.Waiting.first F ⟨(left, right), o⟩ node paused c) := by
    unfold scalar.pfc.Waiting.first
    walk <;> first | exact whole_place ‹_› | (rintro _ _ _ ⟨⟩ <;> exact at_place ‹_›)
  exact this _ _ run run

theorem cut {q : Library.Ids} (run : Library.queueOps.slices q = ok (left, right)) : left.val ++ right.val = q.contents := by
  change alloc.collections.vec_deque.VecDeque.as_slices q = _ at run
  unfold alloc.collections.vec_deque.VecDeque.as_slices at run
  split at run
  · cases same run; simp [Slice.from_val]
  · simp at run

theorem open_place {K U V W : Type} {X : scalar.pfc.order.Lane K} {Y : scalar.pfc.reception.Controllers U}
    {G : core.ops.function.Fn V event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
    {H : core.ops.function.Fn W (event.FlowId × image.PacketKind) (core.result.Result Usize scalar.ExecutionError)} {node sets order v w r}
    (run : scalar.pfc.order.first X Library.queueOps Y G H node q sets order v w = ok r) : Placed q.contents r := by
  obtain ⟨o, head, run⟩ := bound run
  have : o = q.contents.head? := by
    simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head] at head
    obtain ⟨_, one, two⟩ := bound head
    cases same one; cases h : q.contents.head? <;> simp_all [core.option.OptionShared0T.copied]
  cases o with
  | none => cases same run; rintro _ _ _ ⟨⟩
  | some first =>
    obtain ⟨b, _, run⟩ := bound run
    cases b with
    | false => cases same run; rintro _ _ _ ⟨⟩; rw [show (0#usize).val = 0 from rfl, ← List.head?_eq_getElem?]; exact this.symm
    | true =>
      obtain ⟨⟨l, r⟩, halves, run⟩ := bound run
      obtain ⟨⟨⟨l', r'⟩, o'⟩, lanes, run₁⟩ := bound run
      obtain ⟨_, _, run₂⟩ := bound run₁
      have : l' = l ∧ r' = r := by
        have : Agree (fun x _ => x.payloads = (l, r)) (scalar.pfc.order.Waiting.from_slices X (l, r) order) (scalar.pfc.order.Waiting.from_slices X (l, r) order) := by
          unfold scalar.pfc.order.Waiting.from_slices
          walk
        exact Prod.mk.inj (this _ _ lanes lanes)
      obtain ⟨rfl, rfl⟩ := this
      exact cut halves ▸ first_place run₂

/-- **The first packet of a queue that may leave stands at the position that the search returns.** -/
theorem eligible_place {x : State} {node : image.NodeDescriptor} {slot at' : Usize} {u : image.SwitchQueueState} {pfc p n}
    (run : scalar.switch.TransitionState.pfc_first_eligible x node slot at' u pfc = ok (.Ok (some (j, p), n))) : u.queue.contents[j.val]? = some p := by
  have : Agree (fun x _ => Placed u.queue.contents x) (scalar.switch.TransitionState.pfc_first_eligible x node slot at' u pfc) (scalar.switch.TransitionState.pfc_first_eligible x node slot at' u pfc) := by
    unfold scalar.switch.TransitionState.pfc_first_eligible
    walk <;> first | exact open_place ‹_› | nofun
  exact this _ _ run run _ _ _ rfl

end first

/-! ## A packet that goes into service leaves the queue -/

section service
variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-- The packets that wait at the switch `v` waited at `a`, and `p` is not among them any more. -/
def Left (a v : image.SwitchState) (p : Nat) : Prop := ∀ x ∈ lined v, x ∈ lined a ∧ x ≠ p

/-- The packet `p` waited at the port, and it left. Its headers wait beside its data. -/
def Leaves (u : image.SwitchQueueState) (p : event.PayloadId) (u' : image.SwitchQueueState) : Prop :=
  (∀ x ∈ waitingPackets u', x ∈ waitingPackets u) ∧ p ∈ waitingPackets u ∧ ((waitingPackets u).Nodup → p ∉ waitingPackets u')

/-- It left the queue of the data. -/
theorem Took.leaves {u u' : image.SwitchQueueState} (took : Took u.queue p u'.queue) (same : high u'.pfc = high u.pfc := by rfl) : Leaves u p u' := by
  simp only [Leaves, waitingPackets, List.mem_append, same]
  refine ⟨fun x mem => mem.imp_right (took.1 x), .inr took.2.1, fun once mem => ?_⟩
  have ⟨_, one, apart⟩ := List.nodup_append.mp once
  exact mem.elim (fun h => apart _ h _ took.2.1 rfl) (took.2.2 one)

/-- It left the queue of the headers. -/
theorem Took.leaves_high {u u' : image.SwitchQueueState} {v w : Library.Ids} (took : Took v p w) (was : high u.pfc = v.contents) (now : high u'.pfc = w.contents)
    (same : u'.queue = u.queue := by rfl) : Leaves u p u' := by
  simp only [Leaves, waitingPackets, List.mem_append, same, was, now]
  refine ⟨fun x mem => mem.imp_left (took.1 x), .inl took.2.1, fun once mem => ?_⟩
  have ⟨one, _, apart⟩ := List.nodup_append.mp once
  exact mem.elim (took.2.2 one) fun h => apart _ took.2.1 _ h rfl

/-- The packets of the switch after `p` left the queue `i`. No packet waits twice at the switch. -/
theorem lined_take {a v : image.SwitchState} {i : Usize} {u u' c} (once : (lined a).Nodup) (lent : alloc.vec.Vec.index_mut one a.queues i = ok (u, c)) (now : v.queues = c u')
    (took : Leaves u p u') : Left a v p.val := fun x mem => by
  refine ⟨(lined_put (P := fun _ => False) now lent (fun x h => .inl (took.1 x h)) x mem).resolve_right id, fun same => ?_⟩
  subst same
  have ⟨at', put⟩ := SwitchArm.taken lent
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp at'
  have ⟨each, apart⟩ := List.nodup_flatMap.mp once
  simp only [lined, now, put, List.mem_flatMap] at mem
  obtain ⟨y, inside, mem⟩ := mem
  obtain ⟨j, long, rfl⟩ := List.getElem_of_mem inside
  have mine : p.val ∈ (waitingPackets u).map (·.val) := List.mem_map_of_mem took.2.1
  rw [List.getElem_set] at mem
  split at mem
  · have single := each _ (eq ▸ List.getElem_mem fits)
    obtain ⟨q, h, e⟩ := List.mem_map.mp mem
    exact took.2.2 (List.Nodup.of_map _ single) (UScalar.eq_of_val_eq e ▸ h)
  · next other =>
    rw [List.length_set] at long
    rw [← eq] at mine
    rcases Nat.lt_or_gt_of_ne other with less | less
    · exact List.pairwise_iff_getElem.mp apart _ _ fits long less mine mem
    · exact List.pairwise_iff_getElem.mp apart _ _ long fits less mem mine

theorem removed_at {i r} (run : Library.queueOps.remove q i = ok (r, q')) (at' : q.contents[i.val]? = some p) : Took q p q' := by
  have := (removed_queue run).2 p
  simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.remove, alloc.collections.vec_deque.VecDeque.remove, at'] at run
  cases same run; exact this rfl

theorem read_head {r} (run : Library.queueOps.head q = ok r) : q.contents.head? = r := by
  simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head] at run
  obtain ⟨_, one, two⟩ := bound run
  cases same one; cases h : q.contents.head? <;> simp_all [core.option.OptionShared0T.copied]

/-- The head of the queue goes into service. -/
theorem head_took {D : Type} {F : core.ops.function.FnOnce D event.PayloadId (core.result.Result Unit scalar.ExecutionError)} {node busy bytes size d r rest} (head : Library.queueOps.head q = ok (some p))
    (run : scalar.queue.head Library.queueOps F node q busy bytes size d = ok (.Ok r, q', rest)) : Took q p q' := by
  have first := read_head head
  have : Agree (fun x _ => Took q p x.2.1) (scalar.queue.head Library.queueOps F node q busy bytes size d) (scalar.queue.head Library.queueOps F node q busy bytes size d) := by
    unfold scalar.queue.head
    have pops : Agree (fun a b => a = b ∧ Library.queueOps.pop q = ok a) (Library.queueOps.pop q) (Library.queueOps.pop q) := fun a b x y => ⟨same (x.symm.trans y), x⟩
    refine Agree.call pops ?_
    rintro ⟨_, _⟩ _ ⟨rfl, pop⟩
    have took := (popped pop).2 p (by cases same pop; exact first)
    walk
  exact this _ _ run run

/-- An entry that was stored is the one that is read next. -/
theorem Kept.reread {σ α : Type} {look : σ → Nat → Option α} {g l g' : σ} {a c v : α} {b b' d d' : α → σ} (K : Kept n look g l a b b')
    (F : Kept n look g' (b' v) c d d') : c = v :=
  Option.some.inj (F.was.symm.trans (K.put' v))

/-- The call wrote the switch once and reads it again. The queue is the one that it wrote. -/
theorem Kept.twice {gs l' gs' : alloc.vec.Vec image.SwitchState} {s₁ s₂ : image.SwitchState} {u₁ u₂ w : image.SwitchQueueState} {b b' d d' c₁ c₂} {i : Usize} (K : Kept n vec gs l' s₁ b b')
    (R : alloc.vec.Vec.index_mut one s₁.queues i = ok (u₁, c₁)) (K' : Kept n vec gs' (b' { s₁ with queues := c₁ w }) s₂ d d')
    (R' : alloc.vec.Vec.index_mut one s₂.queues i = ok (u₂, c₂)) (same : waitingPackets w = waitingPackets u₁) : lined s₂ = lined s₁ ∧ u₂ = w := by
  cases K.reread K'
  have ⟨at₁, put₁⟩ := SwitchArm.taken R
  have ⟨at₂, _⟩ := SwitchArm.taken R'
  rw [show ({ s₁ with queues := c₁ w } : image.SwitchState).queues.val = s₁.queues.val.set i.val w from put₁ _, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at₁).1] at at₂
  cases at₂
  exact ⟨lined_same rfl R same, rfl⟩

/-- The packet `p` leaves the queue in the second write. -/
theorem Kept.left {gs gs' : alloc.vec.Vec image.SwitchState} {s₁ s₂ v : image.SwitchState} {u₁ u₂ w u' : image.SwitchQueueState} {b b' d d' c₁ c₂} {i : Usize} {ls : alloc.vec.Vec image.SwitchState} (once : ((vec ls 0).elim [] lined).Nodup)
    (K : Kept n vec gs ls s₁ b b') (R : alloc.vec.Vec.index_mut one s₁.queues i = ok (u₁, c₁)) (K' : Kept n vec gs' (b' { s₁ with queues := c₁ w }) s₂ d d')
    (R' : alloc.vec.Vec.index_mut one s₂.queues i = ok (u₂, c₂)) (same : waitingPackets w = waitingPackets u₁) (now : v.queues = c₂ u') (took : Leaves u₂ p u') : Left s₁ v p.val := fun x mem => by
  have ⟨all, _⟩ := K.twice R K' R' same
  rw [K.was] at once
  have := lined_take (all ▸ once) R' now took x mem
  exact ⟨all ▸ this.1, this.2⟩

/-- The packet `p` leaves the queue in the one write. -/
theorem Kept.lose {gs ls : alloc.vec.Vec image.SwitchState} {s v : image.SwitchState} {u u' : image.SwitchQueueState} {b b' c} {i : Usize} (once : ((vec ls 0).elim [] lined).Nodup)
    (K : Kept n vec gs ls s b b') (R : alloc.vec.Vec.index_mut one s.queues i = ok (u, c)) (now : v.queues = c u') (took : Leaves u p u') : Left s v p.val := by
  rw [K.was] at once
  exact lined_take once R now took

theorem removed_some {i r} {E : Type} {e : E} (run : Library.queueOps.remove q i = ok (r, q')) (found : core.option.Option.ok_or r e = ok (.Ok p)) : Took q p q' :=
  (removed_queue run).2 p (taken found)

theorem Left.lined {a v : image.SwitchState} {p : Nat} (L : Left a v p) : Lined l a v := .sub fun x mem => (L x mem).1

/-- After the write the packet `p` does not wait. -/
theorem Left.out {a v s : image.SwitchState} {p : Nat} {gs ls : alloc.vec.Vec image.SwitchState} {b b'} (L : Left a v p) (K : Kept n vec gs ls s b b') {l' : State} (put : l'.switch_states = b' v) : p ∉ queued l' := fun mem => by
  unfold queued at mem
  rw [put, K.put' v] at mem
  exact (L p mem).2 rfl

/-- The packet left the queue in the one write, and the switch did not change after that. -/
theorem Kept.lost {gs ls : alloc.vec.Vec image.SwitchState} {s v : image.SwitchState} {u u' : image.SwitchQueueState} {b b' c} {i : Usize} {l' : State} (once : ((vec ls 0).elim [] lined).Nodup)
    (K : Kept n vec gs ls s b b') (R : alloc.vec.Vec.index_mut one s.queues i = ok (u, c)) (put : l'.switch_states = b' v) (now : v.queues = c u') (took : Leaves u p u') : p.val ∉ queued l' :=
  (K.lose once R now took).out K put

section writes
variable {a : image.SwitchState} {b b' : image.SwitchState → alloc.vec.Vec image.SwitchState}
  {c : alloc.vec.Vec U64} {d d' : alloc.vec.Vec U64 → Slice (alloc.vec.Vec U64)}
  {e : Option Order} {f f' : Option Order → Option scalar.PfcClassOrders} {q : Nat}

@[write] theorem Twin.port_served (T : Twin n (A.serves p.val) o g l) (K : Kept n vec g.switch_states l.switch_states a b b')
    (B : Kept n slice g.switch_queue_bytes l.switch_queue_bytes c d d') (v w) (gone : Left a v p.val) :
    Twin n A o { g with switch_states := b v, switch_queue_bytes := d w } { l with switch_states := b' v, switch_queue_bytes := d' w } :=
  { T with
    steered := { T.steered with }, switches := T.switches.back K v, bytes := T.bytes.back B w
    rests := T.rested K rfl rfl fun x mem => .inl ⟨(gone x mem).1, fun busy => busy.resolve_left (gone x mem).2⟩ }

@[write] theorem Twin.order_served (T : Twin n (A.serves p.val) o g l) (K : Kept n vec g.switch_states l.switch_states a b b')
    (B : Kept n slice g.switch_queue_bytes l.switch_queue_bytes c d d') (O : KeptOrder n q g.switch_pfc_orders l.switch_pfc_orders e f f')
    (v w u) (at' : n.kind = .Switch) (gone : Left a v p.val) :
    Twin n A o { g with switch_states := b v, switch_queue_bytes := d w, switch_pfc_orders := f u }
      { l with switch_states := b' v, switch_queue_bytes := d' w, switch_pfc_orders := f' u } :=
  { T with
    steered := { T.steered with }, switches := T.switches.back K v, bytes := T.bytes.back B w, orders := T.orders.back O at' u
    rests := T.rested K rfl rfl fun x mem => .inl ⟨(gone x mem).1, fun busy => busy.resolve_left (gone x mem).2⟩ }

end writes

/-- The packet is in service and not in the queue any more. -/
theorem Twin.out {p : Nat} (T : Twin n (A.serves p) o g l) (out : p ∉ queued l) : Twin n A o g l :=
  { T with steered := { T.steered with }, rests := fun x mem => (T.rests x mem).imp_left fun busy => busy.resolve_left fun same => out (same ▸ mem) }

/-- A packet of the queue goes into service. -/
theorem Twin.into {p : Nat} (T : Twin n A o g l) : Twin n (A.serves p) o g l :=
  { T with steered := { T.steered with }, rests := fun x mem => (T.rests x mem).imp_left .inr }

end service

end LocalProof
