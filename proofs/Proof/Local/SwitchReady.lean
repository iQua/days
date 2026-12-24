import Proof.Local.SwitchStart

/-! # The start of a transmission at a switch

The handler `switch_tx_ready_with`, for every scheduler, with PFC and credits, without HPCC.

After a service, DRR looks through the queue for another packet of the class, and skips a packet that the
packet table does not have. Both engines still find the same: the choice before it read each packet of the
queue, and a missing one is an error there. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets)
open StoreProof (shippedStore)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {port : scalar.switch.SwitchPort} {q : Usize} {e : event.LinkId} {parent : event.Event}

/-! ## A queue whose packets are all in the packet table -/

section reads
variable {left right : Slice event.PayloadId} {i : Usize} {p : event.PayloadId}

theorem size {total : Usize} (add : Slice.len left + Slice.len right = ok total) : total.val = (left.val ++ right.val).length := by
  have := UScalar.add_equiv (Slice.len left) (Slice.len right)
  rw [add] at this
  simpa using this.2.1

theorem next {j : Usize} (step : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := UScalar.add_equiv i 1#usize
  rw [step] at this
  simpa using this.2.1

/-- The scan for the packets that may leave ends well only if it could read each packet. -/
theorem candidates_read {S U W : Type} {C F K} {sets slots ps} {c : S} {k : W} {found} (i : Usize)
    (run : scalar.pfc.order.candidates_loop (T1 := U) C F K sets c k left right slots ps i = ok (.Ok found)) {j : Nat} (le : i.val ≤ j)
    (at' : (left.val ++ right.val)[j]? = some p) : ∃ a, F.call c p = ok (.Ok a) := by
  rw [scalar.pfc.order.candidates_loop.eq_def] at run
  obtain ⟨total, add, run⟩ := bound run
  have sum := size add
  obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp at'
  rw [ite_eq_left (show i < total from by show i.val < total.val; omega), PfcControl.Switch.at_refines _ _ _ i (by omega), bind_ok] at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err => stopped run
  | Ok a =>
    obtain rfl | less := Nat.eq_or_lt_of_le le
    · exact ⟨a, eq ▸ read⟩
    kept run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok =>
      kept run
      obtain ⟨b, _, run⟩ := bound run
      obtain ⟨⟨_, _⟩, _, run⟩ := bound run
      obtain ⟨j', step, run⟩ := bound run
      exact candidates_read j' run (next step ▸ less) at'
termination_by (left.val ++ right.val).length - i.val
decreasing_by have := next step; omega

/-- The list of the waiting packets is complete only if the packet table has each of them. -/
theorem waiting_read {ps : Packets} {v v'} (i : Usize) (run : scalar.switch.waiting_packets_loop ps left right v i = ok (v', none)) {j : Nat} (le : i.val ≤ j)
    (at' : (left.val ++ right.val)[j]? = some p) : ∃ a, packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
      scalar.ResidentPacket.Insts.CoreMarkerCopy ps p = ok (some a) := by
  rw [scalar.switch.waiting_packets_loop.eq_def] at run
  obtain ⟨total, add, run⟩ := bound run
  have sum := size add
  obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp at'
  rw [ite_eq_left (show i < total from by show i.val < total.val; omega), PfcControl.Switch.at_refines _ _ _ i (by omega), bind_ok] at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | none => cases same run
  | some a =>
    obtain rfl | less := Nat.eq_or_lt_of_le le
    · exact ⟨a, eq ▸ read⟩
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨j', step, run⟩ := bound run
    exact waiting_read j' run (next step ▸ less) at'
termination_by (left.val ++ right.val).length - i.val
decreasing_by have := next step; omega

abbrev found (ps : Packets) (p : event.PayloadId) :=
  packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p

/-- The packet table has the packet. -/
def Has (ps : Packets) (p : event.PayloadId) : Prop := ∃ a, found ps p = ok (some a)

theorem has_read {ps : Packets} {a} (run : scalar.resident_packet ps p = ok (.Ok a)) : Has ps p := by
  obtain ⟨r, get, run⟩ := bound run
  cases r with
  | none => simp [core.option.Option.map, core.option.Option.ok_or] at run
  | some => exact ⟨_, get⟩

/-- Both engines find a packet that the worker has. -/
theorem both_get {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') (has : Has ps' p) :
    Agree (fun a b => ∃ x y, a = some x ∧ b = some y ∧ Near x.descriptor y.descriptor) (found ps p) (found ps' p) := by
  intro a b x y
  obtain ⟨_, has⟩ := has
  cases same (has.symm.trans y)
  cases get_agree T h h' _ _ x y with
  | both near _ => exact ⟨_, _, rfl, rfl, near⟩

/-- Both engines read the flow of a packet that the worker has. -/
theorem flow_has {ps ps' : Packets} {G : core.ops.function.FnOnce Unit scalar.ResidentPacket event.FlowId} (reads : ∀ r, G.call_once () r = ok r.descriptor.flow)
    (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') (has : Has ps' p) :
    Agree Eq (do let r ← found ps p; core.option.Option.map G r ()) (do let r ← found ps' p; core.option.Option.map G r ()) := by
  refine Agree.call (both_get T h h' has) ?_
  rintro _ _ ⟨_, _, rfl, rfl, _, near, _⟩
  simp only [core.option.Option.map, reads, near]
  walk

@[agree] theorem round_flow_has {H S : Bool} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') (has : Has ps' p) : Agree Eq
    (scalar.switch.TransitionState.serve_round_robin.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call (HPCC := H) (SPRAY := S) ps p)
    (scalar.switch.TransitionState.serve_round_robin.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call (HPCC := H) (SPRAY := S) ps' p) :=
  flow_has (fun _ => rfl) T h h' has

@[agree] theorem credit_flow_has {H S : Bool} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') (has : Has ps' p) : Agree Eq
    (scalar.switch.TransitionState.switch_credit_tx_ready.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call (HPCC := H) (SPRAY := S) ps p)
    (scalar.switch.TransitionState.switch_credit_tx_ready.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call (HPCC := H) (SPRAY := S) ps' p) :=
  flow_has (fun _ => rfl) T h h' has

theorem sliced {q : Library.Ids} {left right} (cut : Library.queueOps.slices q = ok (left, right)) (mem : p ∈ q.contents) : p ∈ left.val ++ right.val := by
  change alloc.collections.vec_deque.VecDeque.as_slices q = _ at cut
  unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
  split at cut
  · cases same cut; simpa [Slice.from_val] using mem
  · simp at cut

@[agree] theorem waiting_agree {ps ps' : Packets} {u : image.SwitchQueueState} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Agree (Both fun a b => Nears (Asked n A o l.spray) a.val b.val ∧ ∀ p ∈ u.queue.contents, Has ps' p) (scalar.switch.waiting_packets ps u) (scalar.switch.waiting_packets ps' u) := by
  intro a b x y a b rfl rfl
  obtain ⟨⟨left, right⟩, cut, x⟩ := bound x
  obtain ⟨⟨left', right'⟩, cut', y⟩ := bound y
  cases same (cut.symm.trans cut')
  obtain ⟨⟨v, m⟩, x, x'⟩ := bound x
  obtain ⟨⟨v', m'⟩, y, y'⟩ := bound y
  have reads := waiting_loop_agree T h h' .nil _ _ x y
  cases m <;> cases m' <;> cases same x' <;> cases same y'
  cases reads with | both near =>
  refine ⟨near, fun p mem => ?_⟩
  obtain ⟨j, long, at'⟩ := List.getElem_of_mem (sliced cut mem)
  exact waiting_read 0#usize y (Nat.zero_le j) (List.getElem?_eq_some_iff.mpr ⟨long, at'⟩)

/-- The worker has each packet that waits at queue `q` of its switch. -/
def Whole (l : State) (q : Usize) : Prop :=
  ∀ s u, vec l.switch_states 0 = some s → vec s.queues q.val = some u → ∀ p ∈ u.queue.contents, Has l.packets p

end reads

/-! ## The deficit after a service -/

section drain
variable {T : Type} {F : core.ops.function.Fn T event.PayloadId (Option event.FlowId)} {c c' : T}

theorem member_at {left right : Slice event.PayloadId} {i p} (run : scalar.pfc.at event.PayloadId.Insts.CoreMarkerCopy left right i = ok p) :
    p ∈ left.val ++ right.val := by
  unfold scalar.pfc.at at run
  dsimp only at run
  split at run
  · exact List.mem_append_left _ (member_slice run)
  · obtain ⟨_, _, run⟩ := bound run
    exact List.mem_append_right _ (member_slice run)

theorem drain_loop_agree {v d k left right i} (alike : ∀ p ∈ left.val ++ right.val, Agree Eq (F.call c p) (F.call c' p)) :
    Agree Eq (scalar.round_robin.drain_loop F c v d k left right i) (scalar.round_robin.drain_loop F c' v d k left right i) := by
  refine scalar.round_robin.drain_loop.fixpoint_induct F c v d k left right (fun f => ∀ i, Agree Eq (f i) (scalar.round_robin.drain_loop F c' v d k left right i))
    Agree.loop₁ (fun f ih i => ?_) i
  rw [scalar.round_robin.drain_loop]
  walk; exact member_at ‹_›

@[agree] theorem drain_agree {Fair : Type} {scheduler : model.SchedulerKind Fair} {q : Library.Ids}
    (alike : ∀ d, scheduler = .DeficitRoundRobin d → ∀ p ∈ q.contents, Agree Eq (F.call c p) (F.call c' p)) :
    Agree Eq (scalar.round_robin.drain Library.queueOps F scheduler q c) (scalar.round_robin.drain Library.queueOps F scheduler q c') := by
  unfold scalar.round_robin.drain
  have := @drain_loop_agree _ F c c'
  walk; exact member_slices ‹_› ‹_›

end drain

/-! ## The round-robin schedulers -/

/-- The packets that may leave, up to the congestion bit. -/
abbrev Alikes (K : Packet → Prop) (a b : scalar.pfc.order.Eligible) : Prop := a.slots = b.slots ∧ Nears K a.packets.val b.packets.val

variable {K₀ : Packet → Prop}

theorem candidates_agree {S S' U W : Type} {C F K} {sets left right slots ps ps' i} {c : S} {c' : S'} {k k' : W}
    {F' : core.ops.function.Fn S' event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
    (same : ∀ p, Agree (Both fun a b => Near a b ∧ K₀ b) (F.call c p) (F'.call c' p)) (class' : ∀ p, Agree (Both Eq) (K.call k p) (K.call k' p)) (h : Nears K₀ ps.val ps'.val) :
    Agree (Both (Alikes K₀)) (scalar.pfc.order.candidates_loop (T1 := U) C F K sets c k left right slots ps i)
      (scalar.pfc.order.candidates_loop C F' K sets c' k' left right slots ps' i) := by
  have := scalar.pfc.order.candidates_loop.fixpoint_induct C F K sets c k left right (fun f => ∀ slots ps i ps', Nears K₀ ps.val ps'.val → Agree (Both (Alikes K₀)) (f slots ps i)
    (scalar.pfc.order.candidates_loop C F' K sets c' k' left right slots ps' i)) Agree.loop₃' (fun f ih slots ps i ps' h => ?_) slots ps i ps' h
  · exact this
  rw [scalar.pfc.order.candidates_loop]
  walk

theorem nears_new : Nears K₀ (alloc.vec.Vec.new Packet).val (alloc.vec.Vec.new Packet).val := .nil

@[agree] theorem offered_agree {S S' U W : Type} {C F K} {sets} {q : Library.Ids} {c : S} {c' : S'} {k k' : W}
    {F' : core.ops.function.Fn S' event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
    (near : ∀ p, Agree (Both fun a b => Near a b ∧ K₀ b) (F.call c p) (F'.call c' p)) (class' : ∀ p, Agree (Both Eq) (K.call k p) (K.call k' p)) :
    Agree (Both fun a b => Alikes K₀ a b ∧ ∀ p ∈ q.contents, ∃ a, F'.call c' p = ok (.Ok a))
      (scalar.pfc.order.candidates (T1 := U) Library.queueOps C F K q sets c k) (scalar.pfc.order.candidates Library.queueOps C F' K q sets c' k') := by
  intro a b x y a b rfl rfl
  obtain ⟨⟨left, right⟩, cut, x⟩ := bound x
  obtain ⟨⟨left', right'⟩, cut', y⟩ := bound y
  cases same (cut.symm.trans cut')
  refine ⟨candidates_agree near class' nears_new _ _ x y a b rfl rfl, fun p mem => ?_⟩
  obtain ⟨j, long, at'⟩ := List.getElem_of_mem (sliced cut mem)
  exact candidates_read 0#usize y (Nat.zero_le j) (List.getElem?_eq_some_iff.mpr ⟨long, at'⟩)


inductive Selects (K : Packet → Prop) : scalar.PfcSelection → scalar.PfcSelection → Prop
  | mk {i a b c l} : Near a b → K b → Selects K ⟨i, a, c, l⟩ ⟨i, b, c, l⟩

@[agree] theorem winner_agree {a b rank l} (h : Alikes K₀ a b) : Agree (Selects K₀) (scalar.pfc.order.Eligible.winner a rank l) (scalar.pfc.order.Eligible.winner b rank l) := by
  obtain ⟨h, near⟩ := h
  unfold scalar.pfc.order.Eligible.winner
  rw [h]
  walk

/-- The rows of the schedulers are outside the relation. -/
@[agree] theorem record_agree {α : Type} {parent q before p k} {x : model.SchedulerKind α} {s s' : Slice Packet} :
    Agree (fun _ _ => True) (scalar.round_robin.record parent q before x s p k) (scalar.round_robin.record parent q before x s' p k) :=
  fun _ _ _ _ => trivial

theorem whole {s u} (here : vec l.switch_states 0 = some s) (at' : alloc.vec.Vec.index one s.queues q = ok u)
    (all : ∀ p ∈ u.queue.contents, ∃ a, scalar.resident_packet l.packets p = ok (.Ok a)) : Whole l q := by
  intro s u hs hu p mem
  cases here.symm.trans hs
  cases (vec_get at').symm.trans hu
  exact has_read (all p mem).choose_spec

@[agree] theorem eligible_agree {H : Bool} (T : Twin n A o g l) (once : (queued l).Nodup) :
    Agree (Step fun a b x y => Alikes (Asked n A o y.spray) a b ∧ Twin n A o x y ∧ Whole y q ∧ (queued y).Nodup)
      (scalar.switch.TransitionState.eligible_packets H g ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.eligible_packets H l ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.eligible_packets scalar.switch.unpaused_packets
  walk <;> first | exact whole ‹_› ‹_› ‹_› | assumption

/-! ## The service -/

variable {gs gs' : alloc.vec.Vec image.SwitchState} {s s' : image.SwitchState} {u u' : image.SwitchQueueState} {b b' d d'}

theorem vec_set {α : Type} {v w : alloc.vec.Vec α} {i : Nat} {a x : α} (set : w.val = v.val.set i x) (here : v.val[i]? = some a) : w.val[i]? = some x := by
  rw [set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]

/-- The choice read each packet that is still in the queue after the service. -/
theorem rest_has (W : Whole l q) (K : Kept n vec gs l.switch_states s b b') (R : alloc.vec.Vec.index_mut one s.queues q = ok (u, c)) {sched pending}
    (K' : Kept n vec gs' (b' { s with queues := c { u with scheduler := sched, tx_ready_pending := pending } }) s' d d')
    (R' : alloc.vec.Vec.index_mut one s'.queues q = ok (u', c')) {i o left} (cut : Library.queueOps.remove u'.queue i = ok (o, left)) {p}
    (mem : p ∈ left.contents) : Has l.packets p := by
  cases K.reread K'
  have ⟨here, _⟩ := SwitchArm.taken R
  have ⟨here', put⟩ := SwitchArm.taken R'
  have := (SwitchArm.taken R).2 { u with scheduler := sched, tx_ready_pending := pending }
  rw [vec_set this here] at here'
  cases here'
  exact W _ _ K.was here p (mem_removed cut mem)

@[agree] theorem serve_round_agree {H S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (ready : Ready n A o) (once : (queued l).Nodup) :
    Agree (Step fun a b x y => Served a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve_round_robin H S g n parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve_round_robin H S l n parent ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.serve_round_robin
  walk <;> first
    | exact near_deref ‹_›
    | exact (Kept.left ‹(queued _).Nodup› (by assumption) (by assumption) (by assumption) (by assumption) (by rfl) rfl (removed_some (by assumption) (by assumption))).lined
    | exact (Kept.left ‹(queued _).Nodup› (by assumption) (by assumption) (by assumption) (by assumption) (by rfl) rfl (removed_some (by assumption) (by assumption))).out (by assumption) rfl
    | exact rest_has ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

@[agree] theorem observe_service_agree {p p' : Packet} {plan r r'} (T : Twin n A o g l) (h : Near p p') :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ y.switch_states = l.switch_states) (scalar.switch.TransitionState.observe_service g n parent q p plan r)
      (scalar.switch.TransitionState.observe_service l n parent q p' plan r') := by
  unfold scalar.switch.TransitionState.observe_service
  walk

@[agree] theorem serve_agree {H S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (ready : Ready n A o) (once : (queued l).Nodup) :
    Agree (Step fun a b x y => Served a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve H S g n parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve H S l n parent ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.serve
  walk

variable {children : alloc.vec.Vec event.Event} {out out' : Option Outgoing}

/-- The same for a port with credits, which first lists the waiting packets. -/
theorem trial_has (here : vec l.switch_states 0 = some s) (at' : alloc.vec.Vec.index one s.queues q = ok u) (all : ∀ p ∈ u.queue.contents, Has l.packets p)
    (K : Kept n vec gs l.switch_states s' b b') (R : alloc.vec.Vec.index_mut one s'.queues q = ok (u', c)) {i o left}
    (cut : Library.queueOps.remove u'.queue i = ok (o, left)) {p} (mem : p ∈ left.contents) : Has l.packets p := by
  cases here.symm.trans K.was
  cases (vec_get at').symm.trans (SwitchArm.taken R).1
  exact all p (mem_removed cut mem)

theorem round_not_head (here : vec l.switch_states 0 = some s) (at' : alloc.vec.Vec.index one s.queues q = ok u)
    (head : scalar.scheduler_serves_head u.scheduler = ok true) (K : Kept n vec gs l.switch_states s' b b')
    (R : alloc.vec.Vec.index_mut one s'.queues q = ok (u', c)) {r} (round : u'.scheduler = .DeficitRoundRobin r) : False := by
  cases here.symm.trans K.was
  cases (vec_get at').symm.trans (SwitchArm.taken R).1
  rw [round] at head
  cases same head

set_option maxHeartbeats 1000000 in
@[agree] theorem switch_credit_ready_agree {H S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (ready : Ready n A o) (once : (queued l).Nodup) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2)
      (scalar.switch.TransitionState.switch_credit_tx_ready H S g n parent ⟨home n, q, e⟩ children out)
      (scalar.switch.TransitionState.switch_credit_tx_ready H S l n parent ⟨0#usize, q, e⟩ children out') := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  walk <;> first
    | exact near_deref ‹_›
    | exact trial_has ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    | exact (Kept.lose ‹(queued _).Nodup› (by assumption) (by assumption) rfl (removed_some (by assumption) (by assumption))).lined
    | exact Kept.lost ‹(queued _).Nodup› (by assumption) (by assumption) (by assumption) (by rfl) (removed_some (by assumption) (by assumption))
    | exact (round_not_head (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).elim

variable {S : Bool} {c c' : alloc.vec.Vec event.Event} {m : Node} {g' l' k k' : State}

@[agree] theorem switch_tx_ready_agree {H S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (ready : Ready n A o) (once : (queued l).Nodup) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2)
      (scalar.switch.TransitionState.switch_tx_ready_with H S g n parent children out)
      (scalar.switch.TransitionState.switch_tx_ready_with H S l n parent children out') := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  walk

/-- **The start of a transmission at switch `n` does the same on the state of its worker**: the same
    events, the same records, and the worker's state is still the part of the serial state. `ready`: each packet
    of a sprayed flow at the switch has its path choice. `once`: no packet waits twice at the switch. -/
theorem switch_tx_ready_same (P : Part n g l) (kind : n.kind = .Switch) (ready : Ready n nothing (g, l)) (once : (queued l).Nodup)
    (serial : scalar.switch.TransitionState.switch_tx_ready_with false S g n parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.switch.TransitionState.switch_tx_ready_with false S l n parent children none = ok (.Ok (), l', c', none)) :
    c = c' ∧ Twin n nothing (g, l) g' l' := by
  have ⟨T, e, _⟩ := switch_tx_ready_agree (P.twin nothing fun _ h => h.elim) kind (fun _ => id) ready once .off _ _ serial local' _ _ rfl rfl
  exact ⟨e, T⟩

/-- **A start at another switch keeps the part of `n`.** -/
theorem switch_tx_ready_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (kind : m.kind = .Switch) (ready : Ready m nothing (g, k)) (once : (queued k).Nodup)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (serial : scalar.switch.TransitionState.switch_tx_ready_with false S g m parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.switch.TransitionState.switch_tx_ready_with false S k m parent children none = ok (.Ok (), k', c', none)) :
    Part n g' l :=
  (switch_tx_ready_same Q kind ready once serial local').2.keeps P apart share (fun _ h => h.elim) fun _ h => h.elim

end LocalProof
