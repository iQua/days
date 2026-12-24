import Proof.Local.RoundRobin

/-! # An arrival at a switch

`switch_remote_arrival` at LP `n`: the call on the worker's state does what the serial call does. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)
open StoreProof (payloadOf specOf)

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State}

/-! ## The port -/

@[agree] theorem switch_slot_agree (T : Twin n A o g l) : Agree (Both fun a b => a.1 = home n ∧ b.1 = 0#usize ∧ a.2 = b.2)
    (scalar.TransitionState.switch_slot_and_state g n) (scalar.TransitionState.switch_slot_and_state l n) := by
  unfold scalar.TransitionState.switch_slot_and_state
  walk

@[agree] theorem path_agree {p : Packet} (T : Twin n A o g l) : Agree Eq
    (scalar.TransitionState.spray_decoded_data_path g p) (scalar.TransitionState.spray_decoded_data_path l p) := by
  unfold scalar.TransitionState.spray_decoded_data_path
  walk

@[agree] theorem egress_agree {p : Packet} {at'} (T : Twin n A o g l) : Agree Eq
    (scalar.TransitionState.packet_egress_link g p at') (scalar.TransitionState.packet_egress_link l p at') := by
  unfold scalar.TransitionState.packet_egress_link
  walk

@[agree] theorem routed_agree {p : event.PayloadId} (T : Twin n A o g l) : Agree (Both fun a b => a.1 = home n ∧ b.1 = 0#usize ∧ a.2 = b.2)
    (scalar.TransitionState.routed_port g n (home n) p) (scalar.TransitionState.routed_port l n 0#usize p) := by
  unfold scalar.TransitionState.routed_port scalar.TransitionState.packet
  walk

@[agree] theorem port_agree {p : event.PayloadId} (T : Twin n A o g l) : Agree (Both fun a b => a.1 = home n ∧ b.1 = 0#usize ∧ a.2 = b.2)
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

/-- Both engines find the same packet, up to its congestion bit, or the worker finds none. -/
inductive Got : Option scalar.ResidentPacket → Option scalar.ResidentPacket → Prop
  | both {x y} : Near x.descriptor y.descriptor → Got (some x) (some y)
  | right {a} : Got a none

@[agree] theorem get_agree {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Agree Got (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p)
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps' p) := by
  subst h h'
  intro a b x y
  cases same ((StoreProof.store_get _ _ payloadOf StoreProof.reads _ T.store p).symm.trans x)
  cases same ((StoreProof.store_get _ _ payloadOf StoreProof.reads _ T.lstore p).symm.trans y)
  have copy := (T.held p.val).copy
  simp only [packets, specOf, StoreProof.storeView_eq] at copy
  cases i : StoreProof.storeMap payloadOf g.packets p.val <;> cases j : StoreProof.storeMap payloadOf l.packets p.val
  · exact .right
  · rw [i, j] at copy
    obtain ⟨_, e, _⟩ := copy _ rfl
    cases e
  · exact .right
  · rw [i, j] at copy
    obtain ⟨_, e, C⟩ := copy _ rfl
    cases e; exact .both C.near

@[agree] theorem flow_agree {p : event.PayloadId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') : Agree Maybe
    (scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call ps p)
    (scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call ps' p) := fun a b x y => by
  unfold scalar.TransitionState.switch_sp_insertion_position.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionFlowId.call at x y
  obtain ⟨u, i, x⟩ := bound x
  obtain ⟨v, j, y⟩ := bound y
  cases get_agree T h h' _ _ i j with
  | right => cases same y; exact .right
  | both near =>
    simp only [core.option.Option.map, scalar.TransitionState.switch_sp_insertion_position.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4ResidentPacketFlowId.call_once,
      bind_tc_ok] at x y
    cases same x; cases same y
    obtain ⟨_, e, _⟩ := near
    rw [e]; exact .both

@[agree] theorem sp_agree {queue priorities flow} (T : Twin n A o g l) : Agree (Both Eq)
    (scalar.TransitionState.switch_sp_insertion_position g n queue priorities flow) (scalar.TransitionState.switch_sp_insertion_position l n queue priorities flow) := by
  unfold scalar.TransitionState.switch_sp_insertion_position
  walk

@[agree] theorem place_agree {queue flow} (T : Twin n A o g l) : Agree (Both Eq)
    (scalar.switch.TransitionState.arrival_place g n queue flow) (scalar.switch.TransitionState.arrival_place l n queue flow) := by
  unfold scalar.switch.TransitionState.arrival_place
  walk

@[agree] theorem ingress_agree {flow p at' egress} (T : Twin n A o g l) : Agree Eq
    (scalar.TransitionState.packet_ingress false g flow p at' egress) (scalar.TransitionState.packet_ingress false l flow p at' egress) := by
  unfold scalar.TransitionState.packet_ingress
  walk

/-! ## The decision -/

@[agree] theorem decide_agree {HPCC : Bool} {parent : event.Event} {p : Packet} {q : Usize} (T : Twin n A o g l) (at' : n.kind = .Switch) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y) (scalar.switch.TransitionState.decide_arrival HPCC false g n parent p (home n) q)
      (scalar.switch.TransitionState.decide_arrival HPCC false l n parent p 0#usize q) := by
  unfold scalar.switch.TransitionState.decide_arrival
  walk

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

@[agree] theorem ramp_agree {parent q bytes p choice} (T : Twin n A o g l) : Agree (Twin n A o)
    (scalar.switch.TransitionState.observe_ramp g parent (home n) q bytes p choice)
    (scalar.switch.TransitionState.observe_ramp l parent 0#usize q bytes p choice) := by
  unfold scalar.switch.TransitionState.observe_ramp
  walk

@[agree] theorem drop_agree {q p} (T : Twin n A o g l) (mine : A p.id.val) (kind : n.kind = .Switch) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.switch.TransitionState.drop_arrival false false g (home n) q p)
      (scalar.switch.TransitionState.drop_arrival false false l 0#usize q p) := by
  unfold scalar.switch.TransitionState.drop_arrival scalar.TransitionState.mark_terminal_mode
  walk

/-! ## An arrival at a port with credits -/

variable {children : alloc.vec.Vec event.Event}

/-- Both engines choose the same packet, or both choose none. -/
inductive Pick : Option Packet → Option Packet → Prop
  | none : Pick none none
  | some {a b} : Near a b → Pick (some a) (some b)

/-- Both engines read the same packets, or one of them misses one. -/
inductive Reads : alloc.vec.Vec Packet × Option event.PayloadId → alloc.vec.Vec Packet × Option event.PayloadId → Prop
  | both {v v'} : Nears v.val v'.val → Reads (v, .none) (v', .none)
  | left {v p y} : Reads (v, .some p) y
  | right {v p x} : Reads x (v, .some p)

@[agree] theorem waiting_loop_agree {left right i} {v v' : alloc.vec.Vec Packet} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps)
    (h' : l.packets = ps') (near : Nears v.val v'.val) : Agree Reads
      (scalar.switch.waiting_packets_loop ps left right v i) (scalar.switch.waiting_packets_loop ps' left right v' i) := by
  refine scalar.switch.waiting_packets_loop.fixpoint_induct ps left right (fun f => ∀ v i v', Nears v.val v'.val →
    Agree Reads (f v i) (scalar.switch.waiting_packets_loop ps' left right v' i))
    Agree.loop₂' (fun f ih v i v' near => ?_) v i v' near
  rw [scalar.switch.waiting_packets_loop]
  walk

@[agree] theorem trial_agree {queue at'} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Agree (Both Pick) (scalar.switch.credit_trial ps queue at') (scalar.switch.credit_trial ps' queue at') := by
  unfold scalar.switch.credit_trial scalar.switch.waiting_packets
  walk
  · exact near_deref (by assumption)
  · exact .nil

@[agree] theorem claim_agree {parent q} (T : Twin n A o g l) : Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
    (scalar.switch.TransitionState.switch_credit_claim_and_emit g n parent (home n) q children)
    (scalar.switch.TransitionState.switch_credit_claim_and_emit l n parent 0#usize q children) := by
  unfold scalar.switch.TransitionState.switch_credit_claim_and_emit
  walk

@[agree] theorem return_agree {parent header} (T : Twin n A o g l) (mine : A parent.payload.val) (kind : n.kind = .Switch) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_credit_return_arrival g n parent header children)
      (scalar.switch.TransitionState.switch_credit_return_arrival l n parent header children) := by
  unfold scalar.switch.TransitionState.switch_credit_return_arrival
  walk

@[agree] theorem admit_agree {HPCC : Bool} {parent p q} (T : Twin n A o g l) : Agree (Step fun a b x y => a = b ∧ Twin n A o x y)
    (scalar.switch.TransitionState.admit_credit HPCC false g n parent p (home n) q)
    (scalar.switch.TransitionState.admit_credit HPCC false l n parent p 0#usize q) := by
  unfold scalar.switch.TransitionState.admit_credit
  walk

@[agree] theorem credited_agree {parent : event.Event} {p : Packet} {q} (T : Twin n A o g l) (mine : A parent.payload.val) (mine' : A p.id.val)
    (kind : n.kind = .Switch) : Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_credit_remote_arrival false false g n parent p (home n) q children)
      (scalar.switch.TransitionState.switch_credit_remote_arrival false false l n parent p 0#usize q children) := by
  unfold scalar.switch.TransitionState.switch_credit_remote_arrival
  walk

/-! ## The arrival of a packet with a payload -/

@[agree] theorem queued_agree {parent : event.Event} {p : Packet} (T : Twin n A o g l) (at' : n.kind = .Switch) (mine : A parent.payload.val) (mine' : A p.id.val) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.queued_arrival false false g n parent p children)
      (scalar.switch.TransitionState.queued_arrival false false l n parent p children) := by
  unfold scalar.switch.TransitionState.queued_arrival
  walk

end LocalProof
