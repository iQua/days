import Proof.Local.RoundRobin
import Proof.Local.SwitchTrim
import Proof.Dispatch.SwitchSteps

/-! # An arrival at a switch

`switch_remote_arrival` at LP `n`: the call on the worker's state does what the serial call does. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink waitingPackets high)
open StoreProof (payloadOf specOf)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-! ## The port -/

@[agree] theorem switch_slot_agree (T : Twin n A o g l) : Agree (Both fun a b => a.1 = home n ∧ b.1 = 0#usize ∧ a.2 = b.2)
    (scalar.TransitionState.switch_slot_and_state g n) (scalar.TransitionState.switch_slot_and_state l n) := by
  unfold scalar.TransitionState.switch_slot_and_state
  walk

@[agree] theorem egress_agree {a b : Packet} {at'} (T : Twin n A o g l) (same : b.id = a.id ∧ b.flow = a.flow ∧ b.kind = a.kind)
    (ready : Ready n A o) (read : Read n A o b.id.val) (available : Available A o b.id.val) (asked : Asked n A o g.spray l.spray b) : Agree Eq
    (scalar.TransitionState.packet_egress_link g a at') (scalar.TransitionState.packet_egress_link l b at') := by
  obtain ⟨_, flow, kind⟩ := same
  unfold scalar.TransitionState.packet_egress_link
  rw [flow, kind]
  walk

/-- The serial packet `a` is the worker's packet `b`, or the header that the next switch made of it while this switch still transmits it. -/
def Kin (a b : Packet) : Prop := b.id = a.id ∧ b.flow = a.flow ∧ (b.kind = a.kind ∨ ∃ h h', a.kind = .RoceTrimmed h ∧ b.kind = .RoceData h')

theorem Copy.kin {s : U32} {a b : Entry} (C : Copy s a b) : Kin a.descriptor b.descriptor := by
  by_cases h : b.resident.transmitters = 0
  · rw [(C.exact h).1]; exact ⟨rfl, rfl, .inl rfl⟩
  · obtain ⟨e, eq, _⟩ := C.sends h
    rw [eq]
    unfold uncut
    split
    · next was =>
      split
      · exact ⟨rfl, rfl, .inl rfl⟩
      · exact ⟨rfl, rfl, .inr ⟨_, _, was, rfl⟩⟩
    · exact ⟨rfl, rfl, .inl rfl⟩

theorem read_kin {p : event.PayloadId} (T : Twin n A o g l) :
    Agree (Both fun a b => Kin a b ∧ b.id.val = p.val ∧ Asked n A o g.spray l.spray b) (scalar.TransitionState.packet g p) (scalar.TransitionState.packet l p) := by
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  cases x.symm.trans h
  exact ⟨C.kin, T.asked y⟩

/-- A header takes the way of its packet. -/
theorem egress_header {x : State} {d : Packet} {h h' at'} (kind : d.kind = .RoceTrimmed h) :
    scalar.TransitionState.packet_egress_link x d at' = scalar.TransitionState.packet_egress_link x { d with kind := .RoceData h' } at' := by
  obtain ⟨_, _, _, _, _⟩ := d
  cases kind
  have way : image.PacketKind.travels_forward (.RoceTrimmed h) = image.PacketKind.travels_forward (.RoceData h') := by
    simp [image.PacketKind.travels_forward, image.PacketKind.is_data]
  have picks : validate.spray.packet_needs_spray_choice (.RoceTrimmed h) = validate.spray.packet_needs_spray_choice (.RoceData h') := by
    simp [validate.spray.packet_needs_spray_choice, image.PacketKind.travels_forward, image.PacketKind.is_data]
  unfold scalar.TransitionState.packet_egress_link scalar.TransitionState.spray_decoded_path
  simp only [way, picks]

theorem egress_kin {a b : Packet} {at'} (T : Twin n A o g l) (kin : Kin a b)
    (ready : Ready n A o) (read : Read n A o b.id.val) (available : Available A o b.id.val) (asked : Asked n A o g.spray l.spray b) : Agree Eq
    (scalar.TransitionState.packet_egress_link g a at') (scalar.TransitionState.packet_egress_link l b at') := by
  obtain ⟨id, flow, kind | ⟨h, h', was, now⟩⟩ := kin
  · exact egress_agree T ⟨id, flow, kind⟩ ready read available asked
  · rw [egress_header (h' := h') was]
    exact egress_agree T ⟨id, flow, now⟩ ready read available asked

@[agree] theorem routed_agree {p : event.PayloadId} (T : Twin n A o g l) (kind : n.kind = .Switch) (ready : Ready n A o) (due : Available A o p.val) : Agree (Both fun a b => a.1 = home n ∧ b.1 = 0#usize ∧ a.2 = b.2)
    (scalar.TransitionState.routed_port g n (home n) p) (scalar.TransitionState.routed_port l n 0#usize p) := by
  unfold scalar.TransitionState.routed_port
  have found := @read_kin n A o g l p T
  have link := fun a (b : Packet) at' kin (id : b.id.val = p.val) asked =>
    @egress_kin n A o g l a b at' T kin ready (.inl kind) (id ▸ due) asked
  walk

@[agree] theorem port_agree {p : event.PayloadId} (T : Twin n A o g l) (kind : n.kind = .Switch) (ready : Ready n A o) (due : Available A o p.val) : Agree (Both fun a b => a.1 = home n ∧ b.1 = 0#usize ∧ a.2 = b.2)
    (scalar.TransitionState.switch_port g n p) (scalar.TransitionState.switch_port l n p) := by
  unfold scalar.TransitionState.switch_port
  walk

/-! ## The place in the queue -/

/-- Both engines know the same value, or one of them knows none. -/
inductive Maybe {α : Type} : Option α → Option α → Prop
  | both {a} : Maybe (some a) (some a)
  | left {b} : Maybe none b
  | right {a} : Maybe a none

variable {T : Type} {F : core.ops.function.Fn T event.PayloadId (Option event.FlowId)} {c c' : T}

@[agree] theorem sp_scan_agree {at' priorities incoming part lo hi} (same : ∀ p, Agree Maybe (F.call c p) (F.call c' p)) :
    Agree (Both Eq) (scalar.sp.scan_loop F at' priorities incoming part c lo hi) (scalar.sp.scan_loop F at' priorities incoming part c' lo hi) := by
  refine scalar.sp.scan_loop.fixpoint_induct F at' priorities incoming part c (fun f => ∀ lo hi, Agree (Both Eq) (f lo hi) _) Agree.loop₂ (fun f ih lo hi => ?_) lo hi
  rw [scalar.sp.scan_loop]
  walk

@[agree] theorem sp_rank_agree {at' priorities incoming left right} (same : ∀ p, Agree Maybe (F.call c p) (F.call c' p)) :
    Agree (Both Eq) (scalar.sp.rank F at' priorities incoming left right c) (scalar.sp.rank F at' priorities incoming left right c') := by
  unfold scalar.sp.rank
  walk

theorem uncut_flow (s : U32) (d : Packet) : (uncut s d).flow = d.flow := by unfold uncut; split <;> [split; skip] <;> rfl

/-- Both engines find the packet, or the worker finds none. The copy is exact while the switch does not transmit the packet. -/
inductive Got (K : Packet → Prop) (idle : Prop) : Option scalar.ResidentPacket → Option scalar.ResidentPacket → Prop
  | both {x y} : y.descriptor.flow = x.descriptor.flow → (idle → x.descriptor = y.descriptor) → K y.descriptor → Got K idle (some x) (some y)
  | right {a} : Got K idle a none

@[agree] theorem get_agree {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Agree (Got (Asked n A o g.spray l.spray) (Idle l p.val)) (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p)
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps' p) := by
  subst h h'
  intro a b x y
  cases same ((StoreProof.store_get _ _ payloadOf StoreProof.reads _ T.store p).symm.trans x)
  cases same ((StoreProof.store_get _ _ payloadOf StoreProof.reads _ T.lstore p).symm.trans y)
  have copy := (T.held p.val).copy
  have view : packets l p.val = (StoreProof.storeMap payloadOf l.packets p.val).map StoreProof.entryOf := by
    simp only [packets, specOf, StoreProof.storeView_eq]
  simp only [packets, specOf, StoreProof.storeView_eq] at copy
  cases i : StoreProof.storeMap payloadOf g.packets p.val <;> cases j : StoreProof.storeMap payloadOf l.packets p.val
  · exact .right
  · rw [i, j] at copy
    obtain ⟨_, e, _⟩ := copy _ rfl
    cases e
  · exact .right
  · rw [i, j] at copy
    rw [j] at view
    obtain ⟨_, e, C⟩ := copy _ rfl
    cases e
    rename_i _ y₀
    refine .both ?_ (fun ⟨z, here, zero⟩ => ?_) (T.asked (p := p.val) (by unfold specOf; rw [StoreProof.storeView_eq, j]; rfl)).2
    · by_cases busy : (StoreProof.entryOf y₀).resident.transmitters = 0
      · exact congrArg image.PacketDescriptor.flow (C.exact busy).1.symm
      · obtain ⟨e, eq, _⟩ := C.sends busy
        exact (congrArg image.PacketDescriptor.flow eq).trans (uncut_flow _ _)
    · change packets l p.val = _ at here
      cases view.symm.trans here
      exact (C.exact zero).1

/-- They find exactly the same packet, or one of them finds none. -/
inductive Exact (K : Packet → Prop) : Option scalar.ResidentPacket → Option scalar.ResidentPacket → Prop
  | both {x y} : Near x.descriptor y.descriptor → K y.descriptor → Exact K (some x) (some y)
  | right {a} : Exact K a none

theorem get_idle {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') (idle : Idle l p.val) :
    Agree (Exact (Asked n A o g.spray l.spray)) (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p)
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps' p) := fun a b x y => by
  cases get_agree T h h' a b x y with
  | right => exact .right
  | both _ same asked => exact .both (same idle ▸ .refl _) asked

/-- They read exactly the same packet, if the worker has it and does not transmit it. -/
theorem read_idle {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') (idle : Idle l p.val) :
    Agree (Both fun a b => Near a b ∧ b.id.val = p.val ∧ Asked n A o g.spray l.spray b) (scalar.resident_packet ps p) (scalar.resident_packet ps' p) := by
  subst h h'
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  cases x.symm.trans h
  obtain ⟨_, e, zero⟩ := idle
  cases (show packets l p.val = _ from y).symm.trans e
  exact ⟨C.idle zero, T.asked y⟩

/-- A packet that waits at the switch is at rest there, if the call has put none into service. -/
theorem Twin.at_rest {p : event.PayloadId} {s : image.SwitchState} {u : image.SwitchQueueState} {q : Usize} (T : Twin n A o g l) (free : ∀ p, ¬A.busy p) (here : vec l.switch_states 0 = some s)
    (at' : alloc.vec.Vec.index one s.queues q = ok u) (mem : p ∈ waitingPackets u) : Idle l p.val :=
  (T.rests p.val (by
    unfold queued; rw [here]
    exact List.mem_flatMap.mpr ⟨u, List.mem_of_getElem? (vec_get at'), List.mem_map_of_mem mem⟩)).resolve_left (free _)

theorem data_waits {u : image.SwitchQueueState} {p : event.PayloadId} (mem : p ∈ u.queue.contents) : p ∈ waitingPackets u := List.mem_append_right _ mem

theorem head_waits {u : image.SwitchQueueState} {p : event.PayloadId} (head : Library.queueOps.head u.queue = ok (some p)) : p ∈ waitingPackets u :=
  data_waits (List.mem_of_mem_head? (read_head head))

@[agree] theorem flow_agree {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') : Agree Maybe
    (scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call ps p)
    (scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call ps' p) := fun a b x y => by
  unfold scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call at x y
  obtain ⟨u, i, x⟩ := bound x
  obtain ⟨v, j, y⟩ := bound y
  cases get_agree T h h' _ _ i j with
  | right => cases same y; exact .right
  | both flow _ _ =>
    simp only [core.option.Option.map, scalar.TransitionState.switch_sp_insertion_position.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4ResidentPacketFlowId.call_once,
      bind_tc_ok] at x y
    cases same x; cases same y
    rw [flow]; exact .both

@[agree] theorem sp_agree {queue priorities flow} (T : Twin n A o g l) : Agree (Both Eq)
    (scalar.TransitionState.switch_sp_insertion_position g n queue priorities flow) (scalar.TransitionState.switch_sp_insertion_position l n queue priorities flow) := by
  unfold scalar.TransitionState.switch_sp_insertion_position
  walk

@[agree] theorem place_agree {queue flow} (T : Twin n A o g l) : Agree (Both Eq)
    (scalar.switch.TransitionState.arrival_place g n queue flow) (scalar.switch.TransitionState.arrival_place l n queue flow) := by
  unfold scalar.switch.TransitionState.arrival_place
  walk

@[agree] theorem ingress_agree {S : Bool} {flow at' egress} {a b : Packet} (T : Twin n A o g l) (same : b.id = a.id ∧ b.flow = a.flow ∧ b.kind = a.kind)
    (ready : Ready n A o) (read : Read n A o b.id.val) (available : Available A o b.id.val) (asked : Asked n A o g.spray l.spray b) : Agree Eq
    (scalar.TransitionState.packet_ingress S g flow a at' egress) (scalar.TransitionState.packet_ingress S l flow b at' egress) := by
  have kind := same.2.2
  unfold scalar.TransitionState.packet_ingress
  rw [kind]
  cases S <;> walk

/-! ## The decision -/

/-- The write of a queue that the packet `p` may have joined. The worker has `p` and does not transmit it. -/
theorem Lined.joined {a v : image.SwitchState} {i : Usize} {u u' c} {p : event.PayloadId} (idle : Idle l p.val) (lent : alloc.vec.Vec.index_mut one a.queues i = ok (u, c)) (now : v.queues = c u')
    (join : ∀ x ∈ waitingPackets u', x ∈ waitingPackets u ∨ x = p) : Lined l a v := .joins now lent fun x mem => (join x mem).imp_right fun h => by subst h; exact idle

/-- The write of a queue that `p` has not joined. -/
theorem gone {l' : State} {a v : image.SwitchState} {b c'} {g₀ : State} {i : Usize} {u u' c} {p : Nat} (K : Kept n vec g₀.switch_states l.switch_states a b c') (put : l'.switch_states = c' v)
    (out : p ∉ queued l) (lent : alloc.vec.Vec.index_mut one a.queues i = ok (u, c)) (now : v.queues = c u') (same : waitingPackets u' = waitingPackets u) : p ∉ queued l' := fun mem => by
  unfold queued at mem out
  rw [put, K.put' v] at mem
  rw [K.was] at out
  exact out ((lined_put (P := fun _ => False) now lent (fun x h => .inl (same ▸ h)) p mem).resolve_right id)

/-- The pause state of a port comes back without a change of the headers that wait. -/
theorem pfc_back {H : Bool} {c : Option image.SwitchLinkControl} {o back} (run : image.SwitchLinkControl.pfc_in_mut H c = ok (o, back)) (x) : high (back x) = high c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;> cases H <;> cases same run <;> cases x <;> rfl

/-- The credits of a port come back without a change of the headers that wait. -/
theorem credit_back {H : Bool} {c : Option image.SwitchLinkControl} {o back} (run : image.SwitchLinkControl.credit_in_mut H c = ok (o, back)) (x) : high (back x) = high c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> cases H <;> cases same run <;> cases x <;> rfl

/-- No port trims and also pauses its neighbours. -/
def Sole (l : State) : Prop := ∀ s, vec l.switch_states 0 = some s → ∀ u ∈ s.queues.val, DispatchProof.SwitchArm.Compatible u.pfc

/-- The queue of a port without pause state keeps a packet that joined the headers. -/
theorem high_kept {K C : Type} {lanes : scalar.pfc.order.Lane K} {ctrl : scalar.pfc.reception.Controllers C} {e id packet flow pol cap seed ing order bytes st pend drops place a r c} {q : Library.Ids}
    (run : scalar.queue.arrive lanes ctrl lineOps e id packet flow none pol cap seed ⟨ing, order, bytes⟩ st pend drops q place (some c) = ok (.Ok a, r)) (up : c = .High ∨ c = .Trim) : a.kept = true := by
  have : Agree (fun x _ => ∀ a, x.1 = .Ok a → a.kept = true)
      (scalar.queue.arrive lanes ctrl lineOps e id packet flow none pol cap seed ⟨ing, order, bytes⟩ st pend drops q place (some c))
      (scalar.queue.arrive lanes ctrl lineOps e id packet flow none pol cap seed ⟨ing, order, bytes⟩ st pend drops q place (some c)) := by
    unfold scalar.queue.arrive scalar.pfc.egress.arrive scalar.pfc.threshold.arrive scalar.pfc.egress.monitor
    rcases up with rfl | rfl <;> walk <;> (rename_i h; cases h; rfl)
  exact this _ _ run run a rfl

/-- The packets at a port after a decision that trims: a packet may join one of its two queues. -/
theorem Asks'.waits {q u u' : image.SwitchQueueState} {p : event.PayloadId} {a} (S : Asks' q p a u) (low : Joins u.queue p u'.queue) (side : high u'.pfc = high u.pfc) :
    ∀ x ∈ waitingPackets u', x ∈ waitingPackets q ∨ x = p := fun x mem => by
  simp only [waitingPackets, List.mem_append, side] at mem ⊢
  rw [S.low] at low
  exact mem.elim (fun h => (S.joins x h).imp_left .inl) fun h => (low x h).imp_left .inr
theorem Asks'.same {q u u' : image.SwitchQueueState} {p : event.PayloadId} {a} (S : Asks' q p a u) (low : u'.queue = u.queue) (side : high u'.pfc = high u.pfc)
    (no : ¬(a = .High ∨ a = .Trim)) : waitingPackets u' = waitingPackets q := by
  simp only [waitingPackets, side, low, S.low, S.stays (fun h => no (.inl h)) (fun h => no (.inr h))]

/-- A port that trims has no pause state, neither before the decision nor after it. -/
theorem Sole.off {H : Bool} {s' : image.SwitchState} {u' u₂ : image.SwitchQueueState} {q : Usize} {y v back p a} {gs : alloc.vec.Vec image.SwitchState} {b b' c} (sole : Sole l)
    (K : Kept n vec gs l.switch_states s' b b') (R : alloc.vec.Vec.index_mut one s'.queues q = ok (u', c))
    (trims : image.SwitchQueueState.trim_state u' = ok y) (on' : core.option.Option.is_some y = true) (S : Asks' u' p a u₂)
    (lent : image.SwitchLinkControl.pfc_in_mut H u₂.pfc = ok (some v, back)) : False := by
  have mix := sole _ K.was u' (List.mem_of_getElem? (SwitchArm.taken R).1)
  cases same (trims.symm.trans (DispatchProof.SwitchReady.trim_read u'))
  have some' : DispatchProof.SwitchArm.trimOf u'.pfc ≠ none := fun h => by rw [h] at on'; cases on'
  have none' : Completion.pfcOf u'.pfc = none := by
    rcases c : u'.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rw [c] at mix some' <;> first | exact absurd rfl some' | rfl | exact (mix some').1
  obtain ⟨_, _, run, _⟩ := DispatchProof.SwitchArrive.pfc_none H (S.pause.trans none')
  cases same (lent.symm.trans run)

/-- A decision that changes neither FIFO of the port. -/
theorem still_waits {u u' : image.SwitchQueueState} (low : u'.queue = u.queue) (side : high u'.pfc = high u.pfc) : waitingPackets u' = waitingPackets u := by
  simp only [waitingPackets, low, side]

set_option maxHeartbeats 1600000 in
@[agree] theorem decide_agree {HPCC S C : Bool} {parent : event.Event} {p : Packet} {q : Usize} (T : Twin n A o g l) (at' : n.kind = .Switch) (sole : Sole l) (mine : A p.id.val)
    (came : Came l p.id p) (small : Small g.image p)
    (ready : Ready n A o) (asked : Asked n A o g.spray l.spray p) (key : p.id = parent.payload) (idle : Idle l p.id.val) (out : p.id.val ∉ queued l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ (a.kept = true ∨ p.id.val ∉ queued y)) (scalar.switch.TransitionState.decide_arrival HPCC S C g n parent p (home n) q)
      (scalar.switch.TransitionState.decide_arrival HPCC S C l n parent p 0#usize q) := by
  unfold scalar.switch.TransitionState.decide_arrival
  walk <;> first
    | exact .joined idle (by assumption) rfl (Joins.waits ((rank_joins (by assumption)).1.after (arrive_joins (by assumption) key).1) ((congrArg high (rank_joins (by assumption)).2).trans (pfc_back (by assumption) _)))
    | exact .joined idle (by assumption) rfl (Joins.waits (arrive_joins (by assumption) key).1 (pfc_back (by assumption) _))
    | exact .joined (by assumption) (by assumption) rfl (Asks'.waits (by assumption) ((rank_joins (by assumption)).1.after (arrive_joins (by assumption) key).1) ((congrArg high (rank_joins (by assumption)).2).trans (pfc_back (by assumption) _)))
    | exact .joined (by assumption) (by assumption) rfl (Asks'.waits (by assumption) (arrive_joins (by assumption) key).1 (pfc_back (by assumption) _))
    | exact Or.inr (gone (by assumption) rfl out (by assumption) rfl (still_waits ((arrive_joins (by assumption) key).2 (by assumption)) (pfc_back (by assumption) _)))
    | exact Or.inr (gone (by assumption) rfl out (by assumption) rfl (Asks'.same (by assumption) ((arrive_joins (by assumption) key).2 (by assumption)) (pfc_back (by assumption) _)
        fun up => absurd (high_kept (by assumption) up) (by assumption)))
    | exact (sole.off (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).elim

/-! ## The events that follow -/

@[agree] theorem deliver_agree {plan channels count parent cursor children} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Agree (Step fun _ _ x y => x.1 = y.1 ∧ Twin n A o { g with packets := x.2.1 } { l with packets := y.2.1 } ∧ x.2.2 = y.2.2)
      (scalar.pfc.threshold.deliver StoreProof.shippedStore plan channels count parent cursor ps children)
      (scalar.pfc.threshold.deliver StoreProof.shippedStore plan channels count parent cursor ps' children) := by
  unfold scalar.pfc.threshold.deliver
  walk

@[agree] theorem publish_agree {parent plan suffix channels count cursor children} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Agree (Step fun _ _ x y => x.1 = y.1 ∧ Twin n A o { g with packets := x.2.1 } { l with packets := y.2.1 } ∧ x.2.2 = y.2.2)
      (scalar.pfc.egress.publish StoreProof.shippedStore parent plan suffix channels count cursor ps children)
      (scalar.pfc.egress.publish StoreProof.shippedStore parent plan suffix channels count cursor ps' children) := by
  unfold scalar.pfc.egress.publish
  walk

@[agree] theorem children_agree {parent plan suffix children} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.publish_switch_children g (home n) parent plan suffix children)
      (scalar.switch.TransitionState.publish_switch_children l 0#usize parent plan suffix children) := by
  unfold scalar.switch.TransitionState.publish_switch_children
  walk

/-! ## An arrival without credits -/

@[agree] theorem ramp_agree {parent q bytes p choice} (T : Twin n A o g l) : Agree (fun x y => Twin n A o x y ∧ y.switch_states = l.switch_states)
    (scalar.switch.TransitionState.observe_ramp g parent (home n) q bytes p choice)
    (scalar.switch.TransitionState.observe_ramp l parent 0#usize q bytes p choice) := by
  unfold scalar.switch.TransitionState.observe_ramp
  walk

@[agree] theorem hpcc_drop_agree {q p} (T : Twin n A o g l) (out : p.id.val ∉ queued l) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ p.id.val ∉ queued y)
      (scalar.switch.TransitionState.switch_hpcc_drop g (home n) q p) (scalar.switch.TransitionState.switch_hpcc_drop l 0#usize q p) := by
  unfold scalar.switch.TransitionState.switch_hpcc_drop
  walk <;> first
    | exact .put rfl (by assumption) (int_queue (by assumption) _)
    | exact gone (by assumption) rfl out (by assumption) rfl (int_queue (by assumption) _)

@[agree] theorem drop_agree {H S C : Bool} {q p} (T : Twin n A o g l) (mine : A p.id.val) (kind : n.kind = .Switch) (out : p.id.val ∉ queued l) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.switch.TransitionState.drop_arrival H S C g (home n) q p)
      (scalar.switch.TransitionState.drop_arrival H S C l 0#usize q p) := by
  unfold scalar.switch.TransitionState.drop_arrival
  walk <;> first
    | (refine Lined.put (u := ?_) (c := ?_) (i := ?_) (u' := ?_) ?_ ?_ ?_
       pick_goal 6; assumption; pick_goal 2; rfl; exact still_waits rfl (by first | rfl | (simp only [*]; done) | (simp only [*]; rfl)))
    | (show p.id.val ∉ queued _
       refine gone (u := ?_) (c := ?_) (i := ?_) (u' := ?_) (by assumption) rfl out ?_ ?_ ?_
       pick_goal 5; assumption; pick_goal 2; rfl; exact still_waits rfl (by first | rfl | (simp only [*]; done) | (simp only [*]; rfl)))

/-! ## An arrival at a port with credits -/

variable {children : alloc.vec.Vec event.Event}

/-- Both engines choose the same packet, or both choose none. -/
inductive Pick : Option Packet → Option Packet → Prop
  | none : Pick none none
  | some {a b} : Near a b → Pick (some a) (some b)

/-- Both engines read the same packets, or one of them misses one. -/
inductive Reads (K : Packet → Prop) : alloc.vec.Vec Packet × Option event.PayloadId → alloc.vec.Vec Packet × Option event.PayloadId → Prop
  | both {v v'} : Nears K v.val v'.val → Reads K (v, .none) (v', .none)
  | left {v p y} : Reads K (v, .some p) y
  | right {v p x} : Reads K x (v, .some p)

theorem waiting_loop_agree {left right i} {v v' : alloc.vec.Vec Packet} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps)
    (h' : l.packets = ps') (idle : ∀ p ∈ left.val ++ right.val, Idle l p.val) (near : Nears (Asked n A o g.spray l.spray) v.val v'.val) : Agree (Reads (Asked n A o g.spray l.spray))
      (scalar.switch.waiting_packets_loop ps left right v i) (scalar.switch.waiting_packets_loop ps' left right v' i) := by
  refine scalar.switch.waiting_packets_loop.fixpoint_induct ps left right (fun f => ∀ v i v', Nears (Asked n A o g.spray l.spray) v.val v'.val →
    Agree (Reads (Asked n A o g.spray l.spray)) (f v i) (scalar.switch.waiting_packets_loop ps' left right v' i))
    Agree.loop₂' (fun f ih v i v' near => ?_) v i v' near
  rw [scalar.switch.waiting_packets_loop]
  refine .both fun total _ => .choice (fun _ => .both fun p place => ?_) fun _ => .ret (.both near)
  have found := get_idle T h h' (idle p (List.mem_of_getElem? (at_place place)))
  walk

/-- The packets of a queue of the switch, read in the order of the queue. -/
@[agree] theorem listed_agree {ps ps' : Packets} {u : image.SwitchQueueState} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (idle : ∀ p ∈ u.queue.contents, Idle l p.val) :
    Agree (Both fun a b => Nears (Asked n A o g.spray l.spray) a.val b.val) (scalar.switch.waiting_packets ps u) (scalar.switch.waiting_packets ps' u) := by
  unfold scalar.switch.waiting_packets
  refine .both fun (left, right) halves => ?_
  have := @waiting_loop_agree n A o g l left right 0#usize (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ps ps' T h h' (cut halves ▸ idle) .nil
  walk

@[agree] theorem trial_agree {queue at'} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (idle : ∀ p ∈ queue.queue.contents, Idle l p.val) :
    Agree (Both Pick) (scalar.switch.credit_trial ps queue at') (scalar.switch.credit_trial ps' queue at') := by
  unfold scalar.switch.credit_trial
  walk <;> first | exact near_deref (by assumption) | exact idle _ (by assumption)

@[agree] theorem claim_agree {parent q} (T : Twin n A o g l) (free : ∀ p, ¬A.busy p) : Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
    (scalar.switch.TransitionState.switch_credit_claim_and_emit g n parent (home n) q children)
    (scalar.switch.TransitionState.switch_credit_claim_and_emit l n parent 0#usize q children) := by
  unfold scalar.switch.TransitionState.switch_credit_claim_and_emit
  have read := fun p i => @read_idle n A o g l p _ _ T rfl rfl i
  walk <;> first
    | exact T.at_rest free (by assumption) (by assumption) (head_waits (by assumption))
    | exact T.at_rest free (by assumption) (by assumption) (data_waits (by assumption))

@[agree] theorem return_agree {parent header s} (T : Twin n A o g l) (mine : A parent.payload.val) (free : ∀ p, ¬A.busy p) (kind : n.kind = .Switch) (out : parent.payload.val ∉ queued l)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_credit_return_arrival g n parent header children)
      (scalar.switch.TransitionState.switch_credit_return_arrival l n parent header children) := by
  unfold scalar.switch.TransitionState.switch_credit_return_arrival
  walk <;> first
    | exact .put rfl (by assumption) (credit_queue (by assumption) _)
    | exact gone (by assumption) rfl out (by assumption) rfl (credit_queue (by assumption) _)

/-- `gone` for a write that Lean cannot name at once: first the loan, then the write. The equation of the waiting packets is left. -/
local macro "stays_out " out:ident : tactic => `(tactic|
  (refine gone (u := ?_) (c := ?_) (i := ?_) (u' := ?_) (by assumption) rfl $out ?_ ?_ ?_
   pick_goal 5; assumption; pick_goal 2; rfl))

@[agree] theorem admit_agree {HPCC S : Bool} {parent p q} (T : Twin n A o g l) (kind : n.kind = .Switch) (ready : Ready n A o) (asked : Asked n A o g.spray l.spray p) (mine : A p.id.val)
    (idle : Idle l p.id.val) (out : p.id.val ∉ queued l) : Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ (a.2.kept = true ∨ p.id.val ∉ queued y))
    (scalar.switch.TransitionState.admit_credit HPCC S g n parent p (home n) q)
    (scalar.switch.TransitionState.admit_credit HPCC S l n parent p 0#usize q) := by
  unfold scalar.switch.TransitionState.admit_credit
  walk <;> first
    | (have J := join_joins ‹scalar.switch.join _ _ _ _ _ _ = _›; exact .joined idle (by assumption) rfl (Joins.waits J.1 ((credit_back (by assumption) _).trans (congrArg high J.2))))
    | exact Or.inr (gone (by assumption) rfl out (by assumption) rfl (still_waits rfl rfl))
    | exact Or.inr (gone (by assumption) rfl out (by assumption) rfl (still_waits rfl (credit_back (by assumption) _)))
    | exact .put rfl (by assumption) (still_waits rfl (credit_back (by assumption) _))
    | exact .put rfl (by assumption) (still_waits rfl rfl)
    | (refine Or.inr ?_; stays_out out; exact still_waits rfl (credit_back (by assumption) _))
    | (refine Lined.put (u := ?_) (c := ?_) (i := ?_) (u' := ?_) ?_ ?_ ?_
       pick_goal 6; assumption; pick_goal 2; rfl; exact still_waits rfl (credit_back (by assumption) _))
    | exact Or.inl (credit_kept (by assumption) (by simp))

@[agree] theorem credited_agree {H S : Bool} {parent : event.Event} {p : Packet} {q} (T : Twin n A o g l) (free : ∀ p, ¬A.busy p) (mine : A parent.payload.val) (mine' : A p.id.val)
    (kind : n.kind = .Switch) (ready : Ready n A o) (asked : Asked n A o g.spray l.spray p) (key : p.id = parent.payload) (idle : Idle l p.id.val) (out : p.id.val ∉ queued l) (on : S = o.1.spray.isSome) : Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_credit_remote_arrival H S g n parent p (home n) q children)
      (scalar.switch.TransitionState.switch_credit_remote_arrival H S l n parent p 0#usize q children) := by
  unfold scalar.switch.TransitionState.switch_credit_remote_arrival
  walk <;> (unfold queued at *; simp_all only [not_false_eq_true])

/-! ## The arrival of a packet with a payload -/

/-- The record of a cut packet. Both engines name the packet that came and the size of the header. -/
@[agree] theorem trimmed_agree {at' : event.NodeId} {p : Packet} {key : event.EventKey} {size : U64} (T : Twin n A o g l) (mine : A p.id.val) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ y.switch_states = l.switch_states) (scalar.record.trimmed sink g at' p key size) (scalar.record.trimmed sink l at' p key size) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have books := T.books.wrote (.cut (.refl _)) (Completion.trimmed_wrote x) (Completion.trimmed_wrote y)
  obtain ⟨_, _, _, _, _, _, rfl⟩ := DispatchProof.SwitchArrive.trimmed_logged x
  obtain ⟨_, _, _, _, _, _, rfl⟩ := DispatchProof.SwitchArrive.trimmed_logged y
  exact ⟨{ T with books := books (.inl mine) fun _ h => h }, rfl⟩


set_option maxHeartbeats 1600000 in
@[agree] theorem queued_agree {H S C : Bool} {parent : event.Event} {p : Packet} (T : Twin n A o g l) (at' : n.kind = .Switch) (free : ∀ p, ¬A.busy p) (sole : Sole l) (mine : A parent.payload.val) (mine' : A p.id.val)
    (came : Came l p.id p) (small : Small g.image p)
    (ready : Ready n A o) (asked : Asked n A o g.spray l.spray p) (key : p.id = parent.payload) (idle : Idle l p.id.val) (out : p.id.val ∉ queued l) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.queued_arrival H S C g n parent p children)
      (scalar.switch.TransitionState.queued_arrival H S C l n parent p children) := by
  unfold scalar.switch.TransitionState.queued_arrival
  walk <;> (unfold queued at *; simp_all only [not_false_eq_true])

end LocalProof
