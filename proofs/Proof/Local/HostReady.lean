import Proof.Local.HostComplete
import Proof.Local.HostSeat
import Proof.Local.SwitchReady

/-! # The start of a transmission at a host

A host takes the next packet that it may send out of its queue, counts one transmission of it, and schedules its
arrival at the next LP and its completion. The queue loses this packet, so it no longer waits, and its two copies may differ
in a congestion bit from now on. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open StoreProof (shippedStore)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {parent : event.Event} {children : alloc.vec.Vec event.Event} {q q' : Library.Ids} {p : event.PayloadId}

/-- The queue `q'` is `q` without some packets. -/
def Within (q q' : Library.Ids) : Prop := ∀ p ∈ q'.contents, p ∈ q.contents
/-- `p` waited in `q`. If no packet waits twice, it no longer waits. -/
def Took (q : Library.Ids) (p : event.PayloadId) (q' : Library.Ids) : Prop := Within q q' ∧ p ∈ q.contents ∧ (q.contents.Nodup → p ∉ q'.contents)

/-- `P` holds of the packet that the host serves, if there is one. -/
def Picks (r : Option (event.LinkId × event.PayloadId)) (P : event.PayloadId → Prop) : Prop := ∀ e p, r = some (e, p) → P p

theorem popped {r} (run : Library.queueOps.pop q = ok (r, q')) : Within q q' ∧ ∀ p, r = some p → Took q p q' := by
  have sub : Within q q' := by cases same run; exact fun _ => List.mem_of_mem_tail
  refine ⟨sub, fun p first => ⟨sub, ?_⟩⟩
  cases same run
  refine ⟨List.mem_of_mem_head? first, fun once => ?_⟩
  obtain ⟨_ | ⟨p', rest⟩, w⟩ := q
  · cases first
  · cases first; exact (List.nodup_cons.mp once).1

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

variable {F : core.ops.function.Fn (packet_store.PacketStore scalar.ResidentPacket) event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
  {C : Type} {G : core.ops.function.Fn C (event.FlowId × image.PacketKind) Fetch} {t t' : packet_store.PacketStore scalar.ResidentPacket}

/-- The service of a host takes the same packet out of the queue, or none. -/
@[agree] theorem host_ready_agree {at' link busy pending sets credit} {c : C} (same : ∀ p ∈ q.contents, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Step fun a b x y => a = b ∧ x = y ∧ Within q x.1 ∧ Picks a (Took q · x.1))
      (scalar.pfc.host.ready Library.queueOps alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G at' link q busy pending sets credit t c)
      (scalar.pfc.host.ready Library.queueOps alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G at' link q busy pending sets credit t' c) := by
  unfold scalar.pfc.host.ready
  walk <;> first
    | exact (popped ‹_›).1
    | exact (removed_queue ‹_›).1
    | exact fun _ => id
    | (intro _ _ h; cases h; done)
    | (intro _ _ h; cases h; first | exact (popped ‹_›).2 _ rfl | exact (popped ‹_›).2 _ (taken ‹_›) | exact (removed_queue ‹_›).2 _ (taken ‹_›))

/-- The packet that the host serves waits no longer. -/
theorem served_out {s i b v j} (once : (waiting l).Nodup) (F : HostArm.Entered l.hosts 0#usize s i b) (took : Took s.queue p v.queue) {l' : State}
    (put : l'.hosts = b (some (v, j))) : p.val ∉ waiting l' := by
  rw [waiting_entered F] at once
  have gone := took.2.2 once.of_map
  unfold waiting
  rw [put, (seat_stored F v j 0).trans (ite_eq_left rfl)]
  exact fun mem => by
    obtain ⟨_, h, e⟩ := List.mem_map.mp mem
    exact gone (UScalar.eq_of_val_eq e ▸ h)

/-- The call may read the path of a packet that waits when it begins. -/
theorem waited {s i b} (T : Twin n A o g l) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (own : ∀ p, ¬A p) (F : HostArm.Entered l.hosts 0#usize s i b)
    (mem : p ∈ s.queue.contents) : Read n A o p.val := by
  have here : p.val ∈ waiting l := waiting_entered F ▸ List.mem_map_of_mem mem
  obtain ⟨_, y, _, at', idle, _⟩ := (T.held p.val).waits here
  exact .inr ⟨own _, by unfold waiting at here ⊢; rwa [first.1] at here, y, by unfold packets at at' ⊢; rwa [first.2] at at', idle⟩

@[agree] theorem host_service_agree (T : Twin n A o g l) (once : (waiting l).Nodup) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ Picks a (·.val ∉ waiting y) ∧ Picks a (Read n A o ·.val))
      (scalar.host.TransitionState.host_service false g n (home n)) (scalar.host.TransitionState.host_service false l n 0#usize) := by
  unfold scalar.host.TransitionState.host_service
  walk
  · exact .inl (‹Within _ _› _ ‹_›)
  · exact fun _ _ h => served_out once ‹_› (‹Picks _ _› _ _ h) rfl
  · exact fun _ _ h => waited T first own ‹_› (‹Picks _ (Took _ · _)› _ _ h).2.1
  · exact .inl (‹Within _ _› _ ‹_›)
  · exact fun _ _ h => served_out once ‹_› (‹Picks _ _› _ _ h) rfl
  · exact fun _ _ h => waited T first own ‹_› (‹Picks _ (Took _ · _)› _ _ h).2.1

@[agree] theorem host_tx_ready_agree {S : Bool} {out} (T : Twin n A o g l) (own : ∀ p, ¬A p) (once : (waiting l).Nodup)
    (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.host_tx_ready false S g n parent children out) (scalar.host.TransitionState.host_tx_ready false S l n parent children out) := by
  unfold scalar.host.TransitionState.host_tx_ready scalar.TransitionState.start_transmission scalar.host.TransitionState.send_host_int
  have := @begins_agree n A o
  walk
  · exact ‹Picks _ (Read _ _ _ ·.val)› _ _ rfl
  · exact ‹Picks _ (·.val ∉ _)› _ _ rfl

/-- **A start at host `n` does the same on the state of its worker**: the same events, the same records, and the
    worker's state is still the part of the serial state. `once`: no packet waits twice at the host. `ready`: each
    waiting packet of a sprayed flow has its path choice. -/
theorem host_tx_ready_same {S : Bool} {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (once : (waiting l).Nodup) (ready : Ready n nothing (g, l))
    (serial : scalar.host.TransitionState.host_tx_ready false S g n parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S l n parent children none = ok (.Ok (), l', c', none)) :
    c = c' ∧ Twin n nothing (g, l) g' l' := by
  have ⟨T, e⟩ := host_tx_ready_agree (P.twin nothing fun _ h => h.elim) (fun _ => id) once ⟨rfl, rfl⟩ ready _ _ serial local' _ _ rfl rfl
  exact ⟨congrArg Prod.fst e, T⟩

/-- **A start at another host keeps the part of `n`.** -/
theorem host_tx_ready_elsewhere {S : Bool} {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p)) (once : (waiting k).Nodup) (ready : Ready m nothing (g, k))
    (serial : scalar.host.TransitionState.host_tx_ready false S g m parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S k m parent children none = ok (.Ok (), k', c', none)) :
    Part n g' l :=
  (host_tx_ready_same Q once ready serial local').2.keeps P apart share (fun _ h => h.elim) fun _ h => h.elim

end LocalProof
