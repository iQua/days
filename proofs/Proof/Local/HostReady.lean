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

/-- `P` holds of the packet that the host serves, if there is one. -/
def Picks (r : Option (event.LinkId × event.PayloadId)) (P : event.PayloadId → Prop) : Prop := ∀ e p, r = some (e, p) → P p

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

@[agree] theorem host_service_agree {H : Bool} (T : Twin n A o g l) (once : (waiting l).Nodup) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ Picks a (·.val ∉ waiting y) ∧ Picks a (Read n A o ·.val))
      (scalar.host.TransitionState.host_service H g n (home n)) (scalar.host.TransitionState.host_service H l n 0#usize) := by
  unfold scalar.host.TransitionState.host_service
  walk
  · exact .inl (‹Within _ _› _ ‹_›)
  · exact fun _ _ h => served_out once ‹_› (‹Picks _ _› _ _ h) rfl
  · exact fun _ _ h => waited T first own ‹_› (‹Picks _ (Took _ · _)› _ _ h).2.1
  · exact .inl (‹Within _ _› _ ‹_›)
  · exact fun _ _ h => served_out once ‹_› (‹Picks _ _› _ _ h) rfl
  · exact fun _ _ h => waited T first own ‹_› (‹Picks _ (Took _ · _)› _ _ h).2.1

/-- An event that the handler schedules carries the packet of its proposal to the target of the proposal. -/
theorem emitted {op : scalar.ChildEmission} {origin cursor last} {c c' : alloc.vec.Vec event.Event}
    (run : scalar.switch.ChildEmission.emit op origin cursor parent c = ok (.Ok (), last, c')) : ∃ e, c'.val = c.val ++ [e] ∧ e.payload = op.payload ∧ e.target = op.target ∧ e.kind = op.kind := by
  unfold scalar.switch.ChildEmission.emit at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  swap
  · simp at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, push, run⟩ := bound run
  cases same run
  unfold scalar.TransitionState.insert_child at push
  obtain ⟨b, _, push⟩ := bound push
  cases b
  · obtain ⟨_, push, more⟩ := bound push
    cases same more
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · cases same push; exact ⟨_, by simp; rfl, rfl, rfl, rfl⟩
    · simp at push
  · cases same push

/-- The first event of a service carries the packet that is served. -/
theorem serviced {payload leaves lands target cursor last} {c c' : alloc.vec.Vec event.Event}
    (run : scalar.pfc.egress.Suffix.emit (.Service payload leaves lands target) parent cursor c = ok (.Ok (), last, c')) : ∀ e, c'.val[c.length]? = some e → e.payload = payload := by
  unfold scalar.pfc.egress.Suffix.emit at run
  obtain ⟨⟨r, _, _⟩, one, run⟩ := bound run
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  cases target with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, h, named⟩ := emitted one
  obtain ⟨_, h', _⟩ := emitted run
  intro e at'
  simp only [h', h, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at'
  cases at'; exact named.1

theorem purse_queue {s : image.HostState} {u b} (run : image.HostState.hpcc_state_mut s = ok (u, b)) (v) : (b v).queue = s.queue := by
  cases s with
  | mk link waiting serving wake f1 f2 f3 f4 f5 f6 f7 pfc f8 f9 f10 f11 f12 =>
  rcases pfc with _ | ⟨a, b, _ | (_ | _ | _)⟩ <;> simp only [image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, bind_ok] at run <;> cases same run <;> rfl

/-- The telemetry record of a reply leaves the table of the host. -/
@[agree] theorem take_host_int_agree {p : event.PayloadId} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y) (scalar.host.TransitionState.take_host_int g n p) (scalar.host.TransitionState.take_host_int l n p) := by
  unfold scalar.host.TransitionState.take_host_int
  walk <;> exact .inl ((purse_queue ‹_› _) ▸ ‹_›)

theorem send_host_int_agree {H : Bool} {s : core.result.Result event.NodeId scalar.ExecutionError} {a b : Packet} {out out'} (T : Twin n A o g l) (near : Near a b) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ Boxed H out out' x.2 y.2)
      (scalar.host.TransitionState.send_host_int H g n s a out) (scalar.host.TransitionState.send_host_int H l n s b out') := by
  have near' := near
  obtain ⟨_, rfl, _⟩ := near
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int
  cases H
  · walk
  · obtain ⟨_, _, rfl, rfl⟩ := boxes rfl
    walk

/-- Also: the first event that the call schedules carries a packet that waited at the host when the call began. -/
theorem host_start_agree {H S : Bool} {out out'} (T : Twin n A o g l) (host : n.kind = .Host) (own : ∀ p, ¬A p) (once : (waiting l).Nodup)
    (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2 ∧ ∀ e, y.2.1.val[children.length]? = some e → Read n A o e.payload.val)
      (scalar.host.TransitionState.host_tx_ready H S g n parent children out) (scalar.host.TransitionState.host_tx_ready H S l n parent children out') := by
  unfold scalar.host.TransitionState.host_tx_ready scalar.TransitionState.start_transmission
  have := fun (g l : State) at' p ps ps' (T : Twin n A o g l) h h' out => begins_agree (at' := at') (p := p) (ps := ps) (ps' := ps') T h h' out (fun mem => absurd mem (T.free host _))
  have := fun (g l : State) s (a b : Packet) (T : Twin n A o g l) (near : Near a b) => send_host_int_agree (H := H) (s := s) T near boxes
  walk <;> first
    | (rename_i none'; simp at none'; done)
    | (rw [serviced ‹_› _ ‹_›]; exact ‹Picks _ (Read _ _ _ ·.val)› _ _ rfl)
    | exact ‹Picks _ (Read _ _ _ ·.val)› _ _ rfl
    | exact ‹Picks _ (·.val ∉ _)› _ _ rfl

@[agree] theorem host_tx_ready_agree {S : Bool} {out} (T : Twin n A o g l) (host : n.kind = .Host) (own : ∀ p, ¬A p) (once : (waiting l).Nodup)
    (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2 ∧ ∀ e, y.2.1.val[children.length]? = some e → Read n A o e.payload.val)
      (scalar.host.TransitionState.host_tx_ready false S g n parent children out) (scalar.host.TransitionState.host_tx_ready false S l n parent children out) :=
  (host_start_agree T host own once first ready .off).mono fun _ _ step a b x y =>
    have ⟨T, c, box, reads⟩ := step a b x y
    ⟨T, Prod.ext c box.off, reads⟩

/-- **A start at host `n` does the same on the state of its worker**: the same events, the same records, and the
    worker's state is still the part of the serial state. `once`: no packet waits twice at the host. `ready`: each
    waiting packet of a sprayed flow has its path choice. -/
theorem host_tx_ready_same {S : Bool} {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (ready : Ready n nothing (g, l))
    (serial : scalar.host.TransitionState.host_tx_ready false S g n parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S l n parent children none = ok (.Ok (), l', c', none)) :
    c = c' ∧ Twin n nothing (g, l) g' l' := by
  have ⟨T, e, _⟩ := host_tx_ready_agree (P.twin nothing fun _ h => h.elim) host (fun _ => id) once ⟨rfl, rfl⟩ ready _ _ serial local' _ _ rfl rfl
  exact ⟨congrArg Prod.fst e, T⟩

/-- **A start at another host keeps the part of `n`.** -/
theorem host_tx_ready_elsewhere {S : Bool} {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (apart : Apart m n) (host : m.kind = .Host) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p)) (once : (waiting k).Nodup) (ready : Ready m nothing (g, k))
    (serial : scalar.host.TransitionState.host_tx_ready false S g m parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S k m parent children none = ok (.Ok (), k', c', none)) :
    Part n g' l :=
  (host_tx_ready_same Q host once ready serial local').2.keeps P apart share (fun _ h => h.elim) fun _ h => h.elim

end LocalProof
