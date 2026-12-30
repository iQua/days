import Proof.Local.HostSeat
import Proof.Local.HostComplete
import Proof.Dispatch.SourceStore
import Proof.Dispatch.HostReply

/-! # A packet that joins the queue of a host

A host puts a new packet behind the packets that go before it. It compares source times, which both
engines know for each packet that waits at the host. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)
open StoreProof (StoreInv payloadOf storeView specOf)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-! ## The place in the queue -/

/-- Both packet tables have the packet, with the same fields and the same source time. -/
def Waits (ps ps' : Packets) (p : event.PayloadId) : Prop :=
  Agree (fun a b => ∃ x y, a = some x ∧ b = some y ∧ x.descriptor = y.descriptor ∧ x.source_time_ns = y.source_time_ns)
    (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p)
    (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps' p)

theorem waits_queue {ps ps' : Packets} {R : Type} {q like queue} {h h' : R → scalar.HostStore} (T : Twin n A o g l) (e : g.packets = ps) (e' : l.packets = ps') (B : Borrow n g.hosts l.hosts q like queue h h') :
    ∀ p ∈ q.contents, Waits ps ps' p := by
  subst e e'
  obtain ⟨s, i, _, b, _, F, rfl, _⟩ := B
  intro p mem a b x y
  cases same ((StoreProof.store_get _ _ payloadOf StoreProof.reads _ T.store p).symm.trans x)
  cases same ((StoreProof.store_get _ _ payloadOf StoreProof.reads _ T.lstore p).symm.trans y)
  clear x y
  obtain ⟨u, v, x, y, idle, time⟩ := (T.held p.val).waits (waiting_entered F ▸ List.mem_map_of_mem mem)
  obtain ⟨_, e, C⟩ := (T.held p.val).copy v y
  cases x.symm.trans e
  have fields := (C.exact idle).1
  simp only [packets, specOf, StoreProof.storeView_eq] at x y
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp x
  obtain ⟨r', j, rfl⟩ := Option.map_eq_some_iff.mp y
  refine ⟨r, r', i, j, fields, ?_⟩
  simp only [StoreProof.entryOf] at time
  cases i : r.source_time_ns <;> cases j : r'.source_time_ns <;> simp_all
  exact UScalar.eq_of_val_eq time

section place
variable {ps ps' : Packets} {front back : Slice event.PayloadId} {time : U64} {flow : event.FlowId} {id : event.PayloadId}

theorem place_at {i p} (run : scalar.source.at front back i = ok p) : p ∈ front.val ++ back.val := by
  unfold scalar.source.at at run
  dsimp only at run
  split at run
  · exact List.mem_append_left _ (member_slice run)
  · obtain ⟨_, _, run⟩ := bound run; exact List.mem_append_right _ (member_slice run)

@[agree] theorem control_agree {p} (alike : Waits ps ps' p) : Agree Eq (scalar.source.control_before ps p time flow id) (scalar.source.control_before ps' p time flow id) := by
  unfold scalar.source.control_before
  refine Agree.call alike ?_
  rintro _ _ ⟨r, r', rfl, rfl, d, t⟩
  unfold scalar.source.not_after
  simp only [d, t]; walk

@[agree] theorem data_agree {p} (alike : Waits ps ps' p) : Agree Eq (scalar.source.data_before ps p time flow id) (scalar.source.data_before ps' p time flow id) := by
  unfold scalar.source.data_before
  refine Agree.call alike ?_
  rintro _ _ ⟨r, r', rfl, rfl, d, t⟩
  unfold scalar.source.not_after
  simp only [d, t]; walk

@[agree] theorem forward_agree {length i} (alike : ∀ p ∈ front.val ++ back.val, Waits ps ps' p) :
    Agree Eq (scalar.source.position_loop0 ps time front back length flow id i) (scalar.source.position_loop0 ps' time front back length flow id i) := by
  refine scalar.source.position_loop0.fixpoint_induct ps time front back length flow id (fun f => ∀ i, Agree Eq (f i) _) Agree.loop₁ (fun f ih i => ?_) i
  rw [scalar.source.position_loop0]
  walk; exact alike _ (place_at ‹_›)

@[agree] theorem backward_agree {i} (alike : ∀ p ∈ front.val ++ back.val, Waits ps ps' p) :
    Agree Eq (scalar.source.position_loop1 ps time front back flow id i) (scalar.source.position_loop1 ps' time front back flow id i) := by
  refine scalar.source.position_loop1.fixpoint_induct ps time front back flow id (fun f => ∀ i, Agree Eq (f i) _) Agree.loop₁ (fun f ih i => ?_) i
  rw [scalar.source.position_loop1]
  walk; exact alike _ (place_at ‹_›)

theorem joined {q q' : Library.Ids} {packet : Packet} (run : scalar.host.enqueue q ps packet time = ok q') : Joined q packet.id q' := by
  unfold scalar.host.enqueue at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  intro p mem
  split at run
  · unfold alloc.collections.vec_deque.VecDeque.insert at run
    split at run <;> simp at run
    subst run
    exact (List.mem_insertIdx (by omega)).mp mem |>.symm
  · cases same run; simpa using mem

/-- **Both engines put a packet at the same place of the queue.** -/
@[agree] theorem enqueue_agree {packet : Packet} {R : Type} {q like queue} {h h' : R → scalar.HostStore} (T : Twin n A o g l) (e : g.packets = ps) (e' : l.packets = ps')
    (B : Borrow n g.hosts l.hosts q like queue h h') :
    Agree (fun a b => a = b ∧ Joined q packet.id b) (scalar.host.enqueue q ps packet time) (scalar.host.enqueue q ps' packet time) := by
  suffices Agree Eq (scalar.host.enqueue q ps packet time) (scalar.host.enqueue q ps' packet time) from
    fun a b x y => ⟨this a b x y, joined y⟩
  have := waits_queue T e e' B
  unfold scalar.host.enqueue scalar.source.position
  walk <;> exact this _ (member_slices ‹_› (by first | assumption | exact place_at ‹_›))

end place

/-! ## The records of a host -/

/-- `record::sourced` writes the same record. -/
@[agree] theorem sourced_agree {at' : event.NodeId} {p : Packet} (T : Twin n A o g l) (new : New g.packets l.packets p.id) :
    Agree (Step fun _ _ x y => ∃ s b d m s' b' d' m', x = { g with summary := s, observed_packets := b, departures := d, mechanism_transitions := m } ∧
      y = { l with summary := s', observed_packets := b', departures := d', mechanism_transitions := m' } ∧ Twin n A o x y)
      (scalar.record.sourced sink g at' p) (scalar.record.sourced sink l at' p) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have books := T.books.wrote (.sourced (.refl p)) (Completion.sourced_wrote x) (Completion.sourced_wrote y)
  obtain ⟨_, _, _, _, rfl⟩ := SourceTick.recorded x
  obtain ⟨_, _, _, _, rfl⟩ := SourceTick.recorded y
  exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, { T with books := books (.inr (.inr (by obtain ⟨_, _, _, here, _⟩ := new.waits trivial; exact fun gone => nomatch here.symm.trans gone))) fun _ h => h }⟩

/-- An arrival at a host is recorded as a delivery, as feedback, or as the header of a packet that a switch cut. -/
abbrev Ends (d : scalar.ArrivalDisposition) : Prop := d = .Delivered ∨ d = .Feedback ∨ d = .Trimmed

theorem noted_ends {x y : State} {at' : event.NodeId} {p : Packet} {key} {d : scalar.ArrivalDisposition} (ends : Ends d)
    (run : scalar.record.arrival sink x at' p key d = ok (.Ok (), y)) : HostReply.Noted x y := by
  obtain ⟨w, ⟨_, _, _, _, rfl⟩, rfl | ⟨_, last⟩⟩ := DispatchProof.Completion.arrival_recorded run
  · exact .of ⟨_, _, _, _, rfl⟩
  · unfold scalar.record.arrived at last
    obtain ⟨z, push, last⟩ := bound last
    simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.arrived] at push
    obtain ⟨rows, _, push⟩ := bound push
    cases same push
    rcases ends with rfl | rfl | rfl <;> (cases same last; exact ⟨rows, _, _, _, _, rfl⟩)

/-- `record::arrival` writes the same record of a packet that ends here. -/
@[agree] theorem arrival_agree {at' : event.NodeId} {p : Packet} {key} {d : scalar.ArrivalDisposition} (T : Twin n A o g l) (mine : A p.id.val) (ends : Ends d) :
    Agree (Step fun _ _ x y => ∃ a s b e m a' s' b' e' m',
      x = { g with arrivals := a, summary := s, observed_packets := b, departures := e, mechanism_transitions := m } ∧
      y = { l with arrivals := a', summary := s', observed_packets := b', departures := e', mechanism_transitions := m' } ∧ Twin n A o x y)
      (scalar.record.arrival sink g at' p key d) (scalar.record.arrival sink l at' p key d) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have books := T.books.wrote (.arrived (.refl p)) (Completion.arrival_wrote x) (Completion.arrival_wrote y)
  obtain ⟨_, _, _, _, _, rfl⟩ := noted_ends ends x
  obtain ⟨_, _, _, _, _, rfl⟩ := noted_ends ends y
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, { T with books := books (.inl mine) fun _ h => h }⟩

/-- A host records a delivery or feedback and gives up the packet, which arrived and does not wait. -/
@[agree] theorem delivered_agree {S : Bool} {at' : event.NodeId} {parent : event.Event} {p : Packet} {d : scalar.ArrivalDisposition} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val)
    (ends : Ends d) (out : p.id.val ∉ waiting l) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.host.TransitionState.deliver S g at' parent p d) (scalar.host.TransitionState.deliver S l at' parent p d) := by
  unfold scalar.host.TransitionState.deliver
  have := fun (g l : State) S p (T : Twin n A o g l) mine out => host_terminal_agree (S := S) (p := p) T mine out host
  walk; exact out

variable {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-- A host answers a packet: the reply takes the path choice of the packet and joins the queue. -/
@[agree] theorem send_reply_agree {S : Bool} {reply : Packet} {echoed ready} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.send_reply S g n parent reply echoed ready children)
      (scalar.host.TransitionState.send_reply S l n parent reply echoed ready children) := by
  unfold scalar.host.TransitionState.send_reply
  walk

end LocalProof
