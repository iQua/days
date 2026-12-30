import Proof.Local.SwitchStart
import Proof.Dispatch.SwitchLeave

/-! # The start of a transmission at a switch

The handler `switch_tx_ready_with`, for every scheduler, with PFC and credits, without HPCC.

After a service, DRR looks through the queue for another packet of the class, and skips a packet that the
packet table does not have. Both engines still find the same: the choice before it read each packet of the
queue, and a missing one is an error there. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same sink waitingPackets high)
open DispatchProof.SwitchArm (packets saved)
open StoreProof (shippedStore)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {port : scalar.switch.SwitchPort} {q : Usize} {e : event.LinkId} {parent : event.Event}

/-! ## The mark of a packet that leaves -/

/-- In Full observation both engines keep the packet as it is now. -/
theorem observe_full_agree {p p' : Packet} (T : Twin n A o g l) (near : Near p p') (known : packets o.2 p'.id.val ≠ none ∨ packets l p'.id.val ≠ none)
    (full : decide (g.observation_mode.read_discriminant = scalar.ObservationMode.Full.read_discriminant) = true) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ y.switch_states = l.switch_states) (scalar.record.observe sink g p) (scalar.record.observe sink l p') := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have on : ∀ z : State, z.observation_mode = g.observation_mode → (Completion.ledger z).full = true := fun z same => by
    simp only [Completion.ledger, same]
    revert full
    cases g.observation_mode <;>
      simp [scalar.ObservationMode.read_discriminant]
  have wrote : ∀ {z w : State} {d : Packet}, z.observation_mode = g.observation_mode → scalar.record.observe sink z d = ok (.Ok (), w) → Completion.Wrote [.noted d] z w :=
    fun same run => by
      obtain ⟨valid, after⟩ := Completion.observed_ledger run
      exact Completion.noted_wrote (by rw [ite_eq_left (on _ same)]; exact after) fun _ => valid
  have books := T.books.wrote (.noted near) (wrote rfl x) (wrote T.mode y)
  obtain ⟨_, _, _, _, rfl⟩ := Completion.observed x
  obtain ⟨_, _, _, _, rfl⟩ := Completion.observed y
  exact ⟨{ T with books := books (.inr known) fun _ h => h }, rfl⟩

/-- Both engines set the congestion bit of a packet that leaves the queue. -/
theorem record_marked_agree {p p' : Packet} (T : Twin n A o g l) (near : Near p p') (own : ∀ p, ¬A p) (new : A.stamped p'.id.val) :
    Agree (Step fun a b x y => (Near a b ∧ b.id = p'.id ∧ b.kind = p'.kind ∧ packets y b.id.val ≠ none) ∧ Twin n A o x y ∧ x.observation_mode = g.observation_mode ∧
        x.image = g.image ∧ y.switch_states = l.switch_states)
      (scalar.record.marked sink g p.id p) (scalar.record.marked sink l p'.id p') := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have had : packets l p'.id.val ≠ none := fun gone => by
    unfold scalar.record.marked at y
    obtain ⟨⟨o, back⟩, look, y⟩ := bound y
    simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.resident] at look
    obtain ⟨⟨o', back'⟩, get, look⟩ := bound look
    cases same look
    obtain ⟨back, get', _⟩ := StoreProof.packet_store_ops.get_mut l.packets p'.id T.lstore
    cases same (get.symm.trans get')
    rw [show StoreProof.storeView l.packets p'.id.val = none from Option.map_eq_none_iff.mp gone] at y
    cases (Prod.mk.inj (same y)).1
  obtain ⟨rfl, ps, rfl, inv, long, one⟩ := SwitchReady.marked_store T.store x
  obtain ⟨rfl, ps', rfl, inv', long', two⟩ := SwitchReady.marked_store T.lstore y
  have ids : p.id = p'.id := by obtain ⟨_, rfl, _⟩ := near; rfl
  rw [ids] at one
  have before : ∀ (t : StoreSpec.Map Entry) q, SwitchReady.marking t p'.id.val true q = none → t q = none := fun t q h => by
    unfold SwitchReady.marking at h; split at h
    · exact Option.map_eq_none_iff.mp h
    · exact h
  have there : packets { l with packets := ps' } p'.id.val ≠ none := fun h => had (before _ _ ((congrFun two _).symm.trans h))
  refine ⟨⟨by simpa using near.mark true, rfl, rfl, there⟩, T.restore' inv inv' (bare := fun q => by rw [long']; exact T.bare q) (comes := fun q z h => by
      rw [two] at h
      unfold SwitchReady.marking at h
      split at h
      · obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp h; exact .inl ⟨y, was, rfl⟩
      · exact .inl ⟨z, h, rfl⟩) (calm := fun q _ idle => .inr (by
      obtain ⟨y, h, zero⟩ := idle
      rw [two]; unfold SwitchReady.marking
      split
      · rw [h]; exact ⟨_, rfl, zero⟩
      · exact ⟨y, h, zero⟩)) (stay := fun q h => by rw [one] at h; exact before _ _ h) (stay' := fun q h => by rw [two] at h; exact before _ _ h) (cell := fun q H M => by
    rw [one, two, long]
    unfold SwitchReady.marking
    by_cases h : q = p'.id.val
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact leave_cell H M (own _) new true
    · rw [ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩), rfl, rfl, rfl⟩

theorem held_too {s : State} {a b : event.PayloadId} (same : a = b) (known : packets s b.val ≠ none) : packets s a.val ≠ none := same ▸ known

/-- **A port that marks at departure decides the same in both engines.** The packet that leaves had waited at the switch. -/
@[agree] theorem mark_leaving_agree {p p' : Packet} {policy} (T : Twin n A o g l) (near : Near p p') (own : ∀ p, ¬A p) (new : A.stamped p'.id.val) (known : packets o.2 p'.id.val ≠ none) :
    Agree (Step fun a b x y => a = b ∧ ∃ u d v w, x = (u, d) ∧ y = (v, w) ∧ Twin n A o u v ∧ Near d w)
      (scalar.switch.TransitionState.mark_leaving g parent ⟨home n, q, e⟩ p policy) (scalar.switch.TransitionState.mark_leaving l parent ⟨0#usize, q, e⟩ p' policy) := by
  have near' := near
  obtain ⟨_, rfl, _⟩ := near
  unfold scalar.switch.TransitionState.mark_leaving
  have marks := record_marked_agree T near' own new
  have kept := fun (g l : State) p p' (T : Twin n A o g l) near (known : packets o.2 p'.id.val ≠ none) full => @observe_full_agree n A o g l p p' T near (.inl known) full
  walk <;> exact held_too (by assumption) known

/-! ## The queue of the headers -/

/-- The first header leaves its queue. -/
theorem high_left {c : Option image.SwitchLinkControl} {port port' : trim.TrimQueueState} {back size o} {head : event.PayloadId} {u u' : image.SwitchQueueState}
    (was : u.pfc = c) (lent : image.SwitchLinkControl.trim_mut c = ok (some port, back)) (run : trim.take_high port size = ok (o, port')) (first : o = some head)
    (now : u'.pfc = back (some port')) (low : u'.queue = u.queue) : Leaves u head u' := by
  obtain ⟨at', left, _⟩ := SwitchReady.taken_high run ⟨_, first⟩
  have tops : high u.pfc = port.high.contents ∧ high u'.pfc = port'.high.contents := by
    rw [was, now]
    rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> simp only [image.SwitchLinkControl.trim_mut] at lent <;> cases same lent <;> exact ⟨rfl, rfl⟩
  have at₀ : port.high.contents.head? = some head := at'.symm.trans first
  refine Took.leaves_high (v := port.high) (w := port'.high) ⟨fun x mem => List.mem_of_mem_tail (left ▸ mem), List.mem_of_mem_head? at₀, fun once mem => ?_⟩ tops.1 tops.2 low
  rw [left] at mem
  cases all : port.high.contents with
  | nil => rw [all] at at₀; cases at₀
  | cons x xs =>
    rw [all] at at₀ mem once
    cases at₀
    exact (List.nodup_cons.mp once).1 mem

theorem high_fewer {port port' : trim.TrimQueueState} {back size o} {head : event.PayloadId} {u u' : image.SwitchQueueState}
    (lent : image.SwitchLinkControl.trim_mut u.pfc = ok (some port, back)) (run : trim.take_high port size = ok (o, port')) (first : o = some head)
    (now : u'.pfc = back (some port')) (low : u'.queue = u.queue) : ∀ x ∈ waitingPackets u', x ∈ waitingPackets u := (high_left rfl lent run first now low).1

theorem chosen_head {o : Option event.PayloadId} {head : event.PayloadId}
    (run : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption event.PayloadId.Insts.CoreCmpPartialEqPayloadId) o (some head) = ok false) : o = some head := by
  cases o with
  | none => simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at run
  | some p =>
    by_cases eq : p = head
    · rw [eq]
    · have : p.val ≠ head.val := fun h => eq (UScalar.eq_of_val_eq h)
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, this] at run

/-- A header that waits in its queue waits at the port. -/
theorem header_waits {u : image.SwitchQueueState} {port : trim.TrimQueueState} {p : event.PayloadId} (state : u.trim_state = ok (some port)) (head : trim.next_high port = ok (some p)) :
    p ∈ waitingPackets u := by
  have here : high u.pfc = port.high.contents := by
    obtain ⟨_, _, _, _, pfc, _, _, _⟩ := u
    rcases pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;>
      simp only [image.SwitchQueueState.trim_state, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, bind_ok] at state <;> cases same state <;> rfl
  simp only [trim.next_high, alloc.collections.vec_deque.VecDeque.front, bind_ok] at head
  refine List.mem_append_left _ (here ▸ List.mem_of_mem_head? ?_)
  revert head
  cases port.high.contents.head? <;> simp only [core.option.OptionShared0T.copied] <;> intro head
  · cases same head
  · exact same head

variable {K₁ : Packet → Prop}

/-- The header has left its queue, and the bytes of the port stay. -/
@[write] theorem Twin.high_served {p : event.PayloadId} {a : image.SwitchState} {b b' : image.SwitchState → alloc.vec.Vec image.SwitchState} (T : Twin n (A.serves p.val) o g l)
    (K : Kept n vec g.switch_states l.switch_states a b b') (v) (gone : Left a v p.val) : Twin n A o { g with switch_states := b v } { l with switch_states := b' v } :=
  { T with
    steered := { T.steered with }, switches := T.switches.back K v
    rests := T.rested K rfl rfl fun x mem => .inl ⟨(gone x mem).1, fun busy => busy.resolve_left (gone x mem).2⟩ }

@[agree] theorem serve_high_agree {S : Bool} {head : event.PayloadId} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (dry : Dry o) (ready : Ready n A o)
    (once : (queued l).Nodup) (fits : Suits l K₁) (waits : head.val ∈ queued l) :
    Agree (Step fun a b x y => Served K₁ (some a) (some b) ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve_high S g parent ⟨home n, q, e⟩ head)
      (scalar.switch.TransitionState.serve_high S l parent ⟨0#usize, q, e⟩ head) := by
  unfold scalar.switch.TransitionState.serve_high
  have single : ∀ {s b b'}, Kept n vec g.switch_states l.switch_states s b b' → (lined s).Nodup := fun K => by
    unfold queued at once; rw [K.was] at once; exact once
  walk <;> first
    | exact .some (by assumption) (fits _ waits _ (by assumption))
    | (refine lined_take (u := ?_) (c := ?_) (i := ?_) (u' := ?_) (single (by assumption)) ?_ ?_ ?_
       pick_goal 5; assumption; pick_goal 2; rfl; exact high_left rfl (by assumption) (by assumption) (chosen_head (by assumption)) rfl rfl)
    | (refine lined_fewer (u := ?_) (c := ?_) (i := ?_) (u' := ?_) ?_ ?_ ?_
       pick_goal 5; assumption; pick_goal 2; rfl; exact high_fewer (by assumption) (by assumption) (chosen_head (by assumption)) rfl rfl)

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
    Agree (fun a b => ∃ x y, a = some x ∧ b = some y ∧ y.descriptor.flow = x.descriptor.flow) (found ps p) (found ps' p) := by
  intro a b x y
  obtain ⟨_, has⟩ := has
  cases same (has.symm.trans y)
  cases get_agree T h h' _ _ x y with
  | both flow _ _ => exact ⟨_, _, rfl, rfl, flow⟩

/-- Both engines read the flow of a packet that the worker has. -/
theorem flow_has {ps ps' : Packets} {G : core.ops.function.FnOnce Unit scalar.ResidentPacket event.FlowId} (reads : ∀ r, G.call_once () r = ok r.descriptor.flow)
    (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') (has : Has ps' p) :
    Agree Eq (do let r ← found ps p; core.option.Option.map G r ()) (do let r ← found ps' p; core.option.Option.map G r ()) := by
  refine Agree.call (both_get T h h' has) ?_
  rintro _ _ ⟨_, _, rfl, rfl, flow⟩
  simp only [core.option.Option.map, reads, flow]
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

theorem cut_all {q : Library.Ids} {left right} (cut : Library.queueOps.slices q = ok (left, right)) : q.contents = left.val ++ right.val := by
  change alloc.collections.vec_deque.VecDeque.as_slices q = _ at cut
  unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
  split at cut
  · cases same cut; simp [Slice.from_val]
  · simp at cut

@[agree] theorem waiting_agree {ps ps' : Packets} {u : image.SwitchQueueState} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (idle : ∀ p ∈ u.queue.contents, Idle l p.val) :
    Agree (Both fun a b => Nears (Asked n A o l.spray) a.val b.val ∧ ∀ p ∈ u.queue.contents, Has ps' p) (scalar.switch.waiting_packets ps u) (scalar.switch.waiting_packets ps' u) := by
  intro a b x y a b rfl rfl
  obtain ⟨⟨left, right⟩, cut, x⟩ := bound x
  obtain ⟨⟨left', right'⟩, cut', y⟩ := bound y
  cases same (cut.symm.trans cut')
  obtain ⟨⟨v, m⟩, x, x'⟩ := bound x
  obtain ⟨⟨v', m'⟩, y, y'⟩ := bound y
  have reads := waiting_loop_agree T h h' (cut_all cut ▸ idle) .nil _ _ x y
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
    (same : ∀ p ∈ left.val ++ right.val, Agree (Both fun a b => Near a b ∧ K₀ b) (F.call c p) (F'.call c' p)) (class' : ∀ p, Agree (Both Eq) (K.call k p) (K.call k' p)) (h : Nears K₀ ps.val ps'.val) :
    Agree (Both (Alikes K₀)) (scalar.pfc.order.candidates_loop (T1 := U) C F K sets c k left right slots ps i)
      (scalar.pfc.order.candidates_loop C F' K sets c' k' left right slots ps' i) := by
  have := scalar.pfc.order.candidates_loop.fixpoint_induct C F K sets c k left right (fun f => ∀ slots ps i ps', Nears K₀ ps.val ps'.val → Agree (Both (Alikes K₀)) (f slots ps i)
    (scalar.pfc.order.candidates_loop C F' K sets c' k' left right slots ps' i)) Agree.loop₃' (fun f ih slots ps i ps' h => ?_) slots ps i ps' h
  · exact this
  rw [scalar.pfc.order.candidates_loop]
  walk; exact member_at ‹_›

theorem nears_new : Nears K₀ (alloc.vec.Vec.new Packet).val (alloc.vec.Vec.new Packet).val := .nil

@[agree] theorem offered_agree {S S' U W : Type} {C F K} {sets} {q : Library.Ids} {c : S} {c' : S'} {k k' : W}
    {F' : core.ops.function.Fn S' event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
    (near : ∀ p ∈ q.contents, Agree (Both fun a b => Near a b ∧ K₀ b) (F.call c p) (F'.call c' p)) (class' : ∀ p, Agree (Both Eq) (K.call k p) (K.call k' p)) :
    Agree (Both fun a b => Alikes K₀ a b ∧ ∀ p ∈ q.contents, ∃ a, F'.call c' p = ok (.Ok a))
      (scalar.pfc.order.candidates (T1 := U) Library.queueOps C F K q sets c k) (scalar.pfc.order.candidates Library.queueOps C F' K q sets c' k') := by
  intro a b x y a b rfl rfl
  obtain ⟨⟨left, right⟩, cut, x⟩ := bound x
  obtain ⟨⟨left', right'⟩, cut', y⟩ := bound y
  cases same (cut.symm.trans cut')
  refine ⟨candidates_agree (cut_all cut ▸ near) class' nears_new _ _ x y a b rfl rfl, fun p mem => ?_⟩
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

/-- Both engines read a packet that waits at the switch, and find the same. -/
theorem waiting_read_agree {p : event.PayloadId} (T : Twin n A o g l) (free : ∀ p, ¬A.busy p) (fits : Suits l K₁) (waits : p.val ∈ queued l) :
    Agree (Both fun a b => Near a b ∧ Asked n A o l.spray b ∧ K₁ b) (scalar.resident_packet g.packets p) (scalar.resident_packet l.packets p) := by
  intro x y one two a b ea eb
  have ⟨near, _, asked⟩ := read_idle T rfl rfl ((T.rests _ waits).resolve_left (free _)) x y one two a b ea eb
  subst eb
  obtain ⟨z, here, rfl⟩ := read T.lstore two
  exact ⟨near, asked, fits p waits _ ⟨z, here, rfl⟩⟩

theorem stands_in {s : image.SwitchState} {u : image.SwitchQueueState} {p : event.PayloadId} (here : vec l.switch_states 0 = some s) (at' : alloc.vec.Vec.index one s.queues q = ok u)
    (mem : p ∈ waitingPackets u) : p.val ∈ queued l := by
  unfold queued; rw [here]
  exact List.mem_flatMap.mpr ⟨u, List.mem_of_getElem? (vec_get at'), List.mem_map_of_mem mem⟩

@[agree] theorem eligible_agree {H : Bool} (T : Twin n A o g l) (free : ∀ p, ¬A.busy p) (fits : Suits l K₁) (once : (queued l).Nodup) :
    Agree (Step fun a b x y => Alikes (fun d => Asked n A o y.spray d ∧ K₁ d) a b ∧ Twin n A o x y ∧ Whole y q ∧ (queued y).Nodup)
      (scalar.switch.TransitionState.eligible_packets H g ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.eligible_packets H l ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.eligible_packets scalar.switch.unpaused_packets
  have reads := fun p waits => @waiting_read_agree n A o g l K₁ p T free fits waits
  have offers := @offered_agree fun d => Asked n A o l.spray d ∧ K₁ d
  walk <;> first | exact stands_in (by assumption) (by assumption) (data_waits (by assumption)) | exact whole ‹_› ‹_› ‹_› | assumption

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

theorem ingresses_back {H : Bool} {c : Option image.SwitchLinkControl} {z s back} (run : scalar.switch.ingresses_mut H c z = ok (s, back)) {x o r} (now : back x = (o, r)) : high o = high c := by
  unfold scalar.switch.ingresses_mut at run
  obtain ⟨⟨p, back'⟩, lent, run⟩ := bound run
  cases p with
  | none => simp only [lift, bind_ok] at run; cases same run; cases now; exact pfc_back lent _
  | some _ => simp only [lift, bind_ok] at run; cases same run; cases now; exact pfc_back lent _

@[agree] theorem serve_round_agree {H S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (dry : Dry o) (free : ∀ p, ¬A.busy p) (ready : Ready n A o) (once : (queued l).Nodup) (fits : Suits l K₁) :
    Agree (Step fun a b x y => Served K₁ a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve_round_robin H S g n parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve_round_robin H S l n parent ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.serve_round_robin
  walk <;> first
    | exact near_deref ‹_›
    | exact (Kept.left ‹(queued _).Nodup› (by assumption) (by assumption) (by assumption) (by assumption) (by rfl) rfl ((removed_some (by assumption) (by assumption)).leaves (ingresses_back (by assumption) (by assumption)))).lined
    | exact (Kept.left ‹(queued _).Nodup› (by assumption) (by assumption) (by assumption) (by assumption) (by rfl) rfl ((removed_some (by assumption) (by assumption)).leaves (ingresses_back (by assumption) (by assumption)))).out (by assumption) rfl
    | exact rest_has ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

@[agree] theorem observe_service_agree {p p' : Packet} {plan r r'} (T : Twin n A o g l) (h : Near p p') :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ y.switch_states = l.switch_states) (scalar.switch.TransitionState.observe_service g n parent q p plan r)
      (scalar.switch.TransitionState.observe_service l n parent q p' plan r') := by
  unfold scalar.switch.TransitionState.observe_service
  walk

@[agree] theorem serve_agree {H S C : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (dry : Dry o) (free : ∀ p, ¬A.busy p) (ready : Ready n A o) (once : (queued l).Nodup) (fits : Suits l K₁) :
    Agree (Step fun a b x y => Served K₁ a b ∧ Twin n A o x y)
      (scalar.switch.TransitionState.serve H S C g n parent ⟨home n, q, e⟩)
      (scalar.switch.TransitionState.serve H S C l n parent ⟨0#usize, q, e⟩) := by
  unfold scalar.switch.TransitionState.serve
  walk <;> exact stands_in (by assumption) (by assumption) (header_waits (by assumption) (by assumption))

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
@[agree] theorem switch_credit_ready_agree {H S : Bool} (T : Twin n A o g l) (kind : n.kind = .Switch) (own : ∀ p, ¬A p) (dry : Dry o) (free : ∀ p, ¬A.busy p) (ready : Ready n A o) (once : (queued l).Nodup) (fits : Suits l K₁) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2)
      (scalar.switch.TransitionState.switch_credit_tx_ready H S g n parent ⟨home n, q, e⟩ children out)
      (scalar.switch.TransitionState.switch_credit_tx_ready H S l n parent ⟨0#usize, q, e⟩ children out') := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  have reads := fun p waits => @waiting_read_agree n A o g l K₁ p T free fits waits
  walk <;> first
    | exact stands_in (by assumption) (by assumption) (head_waits (by assumption))
    | exact T.at_rest free (by assumption) (by assumption) (data_waits (by assumption))
    | (refine .put (u := ?_) (c := ?_) (i := ?_) (u' := ?_) ?_ ?_ ?_
       pick_goal 6; assumption; pick_goal 2; rfl; exact still_waits rfl (credit_back (by assumption) _))
    | exact near_deref ‹_›
    | exact trial_has ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    | exact (Kept.lose ‹(queued _).Nodup› (by assumption) (by assumption) rfl ((removed_some (by assumption) (by assumption)).leaves (credit_back (by assumption) _))).lined
    | exact Kept.lost ‹(queued _).Nodup› (by assumption) (by assumption) (by assumption) (by rfl) ((removed_some (by assumption) (by assumption)).leaves (credit_back (by assumption) _))
    | exact (round_not_head (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).elim

variable {S : Bool} {c c' : alloc.vec.Vec event.Event} {m : Node} {g' l' k k' : State}

/-- A packet that this call may take into service: it waited at the switch when the call began. -/
abbrev Departs (A : Owned) (o : State × State) (d : Packet) : Prop := A.stamped d.id.val ∧ packets o.2 d.id.val ≠ none

/-- The packet test in the generated switch. Keep the unit constructors
    explicit, since the code returns them together with the SACK bit. -/
def serviceKind (p : Packet) : Result (image.PacketKind × Bool) :=
  match p.kind with
  | .Data => ok (.Data, false)
  | .Feedback => ok (.Feedback, false)
  | .TcpData _ => ok (p.kind, false)
  | .TcpAck _ => ok (p.kind, false)
  | .Pfc _ => ok (p.kind, false)
  | .RoceData _ => ok (p.kind, false)
  | .RoceAck _ => ok (p.kind, false)
  | .RoceNack _ => ok (p.kind, false)
  | .RocePacingTimer => ok (.RocePacingTimer, false)
  | .StageNotify => ok (.StageNotify, false)
  | .CreditReturn _ => ok (p.kind, false)
  | .RoceSelectiveAck _ => ok (p.kind, false)
  | .RoceSelectiveNack _ => ok (p.kind, false)
  | .SwiftData _ => ok (p.kind, false)
  | .SwiftAck _ => ok (p.kind, false)
  | .SwiftNack _ => ok (p.kind, false)
  | .SwiftResourceNack _ => ok (p.kind, false)
  | .SwiftPacingTimer => ok (.SwiftPacingTimer, false)
  | .SwiftDrainTimer => ok (.SwiftDrainTimer, false)
  | .HpccData _ => ok (p.kind, false)
  | .HpccAck _ => ok (p.kind, false)
  | .HpccNack _ => ok (p.kind, false)
  | .HpccPacingTimer => ok (.HpccPacingTimer, false)
  | .RoceTrimmed _ => ok (p.kind, false)
  | .RoceNsccAck _ => ok (p.kind, false)
  | .TcpSackAck _ => ok (p.kind, true)

theorem kind_sort (p : Packet) : serviceKind p = ok (p.kind, HostArm.SackTable.carries p.kind) := by
  rcases p with ⟨_, _, _, _, kind⟩
  cases kind <;> rfl

/-- A start at the switch owns no packet. It may set the congestion bit of a packet that waits there. -/
def leaving (l : State) : Owned := { has := fun _ => False, stamped := fun p => p ∈ queued l }

end LocalProof
