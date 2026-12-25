import Proof.Local.HostFrame
import Proof.Local.SwitchReady
import Proof.Dispatch.HostReady

/-! # The start of a transmission at a host

A host asks its card what goes next. The card takes a packet out of the queue, or it builds the next frame of a sender, which then stands at
the front of the queue. The host counts one transmission of the packet, and schedules its arrival at the next LP and its completion. The queue
loses this packet, so it no longer waits, and its two copies may differ in a congestion bit from now on. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (sprays)
open DispatchProof.Completion (bound same choiceOf choiceInst choiceCopy choice_reads)
open StoreProof (shippedStore specOf storeView StoreInv)

variable {n : Node} {A : Owned} {o : State × State} {g l x y : State} {parent : event.Event} {children : alloc.vec.Vec event.Event} {q q' : Library.Ids} {p : event.PayloadId}

/-! ## The choice -/

/-- The host has this packet in service, or none. -/
def Serves (h : scalar.HostStore) (r : Option event.PayloadId) : Prop := ∃ s i, seats h 0 = some (s, i) ∧ s.in_service = r

theorem vacant {α : Type} {r : Option α} (no : ¬core.option.Option.is_some r = true) : r = none := by cases r <;> simp_all [core.option.Option.is_some]

/-- What the choice of the card leaves as it was. -/
structure Asks (g l x y : State) : Prop where
  line : waiting y = waiting l
  table : packets x = packets g ∧ packets y = packets l
  still : (x.image = g.image ∧ x.spray = g.spray) ∧ y.image = l.image ∧ y.spray = l.spray
  roots : ∀ net n, Roots net n l.hosts → Roots net n y.hosts
  free : Serves y.hosts none

theorem seat_now {h : scalar.HostStore} {s i back} (F : HostArm.Entered h 0#usize s i back) (v j) : seats (back (some (v, j))) 0 = some (v, j) :=
  (seat_stored F v j 0).trans (ite_eq_left rfl)

/-- The host stored its queue as it was. -/
theorem waiting_kept {s v i j b} (F : HostArm.Entered l.hosts 0#usize s i b) (put : y.hosts = b (some (v, j))) (queue : v.queue = s.queue) : waiting y = waiting l := by
  rw [waiting_entered F]; unfold waiting; rw [put, seat_now F]
  show v.queue.contents.map (·.val) = _
  rw [queue]

theorem Roots.kept {net} {h : scalar.HostStore} {s v i j b} (F : HostArm.Entered h 0#usize s i b) (senders : v.generators = s.generators) (R : Roots net n h) :
    Roots net n (b (some (v, j))) := fun _ _ seat w mem => by
  cases (seat_now F v j).symm.trans seat
  exact R _ _ (seat_entered F) w (senders ▸ mem)

/-- **The card chooses the same in both engines.** -/
@[agree] theorem host_choice_agree (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ Asks g l x y) (scalar.host.TransitionState.host_choice g n (home n)) (scalar.host.TransitionState.host_choice l n 0#usize) := by
  unfold scalar.host.TransitionState.host_choice
  walk
  · apply waiting_kept ‹_› <;> rfl
  · apply Roots.kept ‹_› _ ‹_›; rfl
  · exact ⟨_, _, seat_now ‹_› _ _, vacant ‹_›⟩

/-- A packet of the queue that is no control packet ends the round of the senders. -/
@[agree] theorem next_round_agree (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ waiting y = waiting l ∧ (packets x = packets g ∧ packets y = packets l) ∧ (x.image = g.image ∧ x.spray = g.spray) ∧ y.image = l.image ∧ y.spray = l.spray) (scalar.host.TransitionState.next_round g n (home n) p) (scalar.host.TransitionState.next_round l n 0#usize p) := by
  unfold scalar.host.TransitionState.next_round
  walk <;> (apply waiting_kept ‹_› <;> rfl)

/-! ## The service -/

/-- The packet leaves the queue. -/
theorem take_took {i r} (run : scalar.host.take q i = ok (r, q')) : Within q q' ∧ ∀ p, r = some p → Took q p q' := by
  unfold scalar.host.take at run
  split at run
  · exact popped run
  · exact removed_queue run

/-- The packet that the host serves waits no longer. -/
theorem served_out {s i b v j} (once : (waiting l).Nodup) (F : HostArm.Entered l.hosts 0#usize s i b) (took : Took s.queue p v.queue) {l' : State}
    (put : l'.hosts = b (some (v, j))) : p.val ∉ waiting l' := by
  rw [waiting_entered F] at once
  have gone := took.2.2 once.of_map
  unfold waiting
  rw [put, seat_now F]
  exact fun mem => by
    obtain ⟨_, h, e⟩ := List.mem_map.mp mem
    exact gone (UScalar.eq_of_val_eq e ▸ h)

@[agree] theorem host_service_agree {position} (T : Twin n A o g l) (once : (waiting l).Nodup) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ (b.2.val ∈ waiting l ∧ b.2.val ∉ waiting y) ∧ Serves y.hosts (some b.2) ∧ packets y = packets l ∧ y.image = l.image ∧ y.spray = l.spray)
      (scalar.host.TransitionState.host_service g n (home n) position) (scalar.host.TransitionState.host_service l n 0#usize position) := by
  unfold scalar.host.TransitionState.host_service
  walk <;> first
    | exact .inl ((take_took ‹_›).1 _ ‹_›)
    | exact waiting_entered ‹_› ▸ List.mem_map_of_mem ((take_took ‹_›).2 _ rfl).2.1
    | exact served_out once ‹_› ((take_took ‹_›).2 _ rfl) rfl
    | exact ⟨_, _, seat_now ‹_› _ _, rfl⟩

theorem _root_.DispatchProof.HostArm.Entered.serves {h : scalar.HostStore} {s v i j b r} (F : HostArm.Entered h 0#usize s i b) (same' : v.in_service = s.in_service) (S : Serves h r) : Serves (b (some (v, j))) r := by
  obtain ⟨s', i', seat, is⟩ := S
  cases (seat_entered F).symm.trans seat
  exact ⟨_, _, seat_now F _ _, same'.trans is⟩

theorem purse_queue {s : image.HostState} {u b} (run : image.HostState.hpcc_state_mut s = ok (u, b)) (v) : (b v).queue = s.queue ∧ (b v).in_service = s.in_service := by
  cases s with
  | mk link waiting serving wake f1 f2 f3 f4 f5 f6 f7 pfc f8 f9 f10 f11 f12 =>
  rcases pfc with _ | ⟨a, b, _ | (_ | _ | _)⟩ <;> simp only [image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, bind_ok] at run <;> cases same run <;> exact ⟨rfl, rfl⟩

theorem Serves.same {h h' : scalar.HostStore} {r} (eq : h' = h) (S : Serves h r) : Serves h' r := eq ▸ S

/-- The telemetry record of a reply leaves the table of the host. -/
@[agree] theorem take_host_int_agree {p : event.PayloadId} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ y.packets = l.packets ∧ ∀ r, Serves l.hosts r → Serves y.hosts r) (scalar.host.TransitionState.take_host_int g n p) (scalar.host.TransitionState.take_host_int l n p) := by
  unfold scalar.host.TransitionState.take_host_int
  walk <;> first
    | exact .inl ((purse_queue ‹_› _).1 ▸ ‹_›)
    | exact (‹HostArm.Entered _ 0#usize _ _ _›).serves (purse_queue ‹_› _).2 ‹_›

theorem send_host_int_agree {H : Bool} {s : core.result.Result event.NodeId scalar.ExecutionError} {a b : Packet} {out out'} (T : Twin n A o g l) (near : Near a b) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ Boxed H out out' x.2 y.2 ∧ y.1.packets = l.packets ∧ ∀ r, Serves l.hosts r → Serves y.1.hosts r)
      (scalar.host.TransitionState.send_host_int H g n s a out) (scalar.host.TransitionState.send_host_int H l n s b out') := by
  have near' := near
  obtain ⟨_, rfl, _⟩ := near
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int
  cases H
  · walk
  · obtain ⟨_, _, rfl, rfl⟩ := boxes rfl
    walk <;> first
      | exact Serves.same ‹_› (‹∀ r, Serves _ r → Serves _ r› _ ‹_›)
      | exact (‹(Prod.fst (_ : State × Option Outgoing)).packets = _›).trans ‹scalar.TransitionState.packets _ = scalar.TransitionState.packets _›


/-! ## The transmission -/

/-- After the start both tables have the packet, with the path choice that it had. -/
theorem begins_held {S : Bool} {at' : event.NodeId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (out : p.val ∉ waiting l) (settled : S = true → Settled l p.val) (host : n.kind = .Host) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => (Near a b ∧ b.id = p ∧ specOf storeView y b.id.val ≠ none ∧ (S = true → sprays l.image b = true → l.spray.isSome = true → picked l.spray b.id.val ≠ none)) ∧
      Twin n A o { g with packets := x } { l with packets := y })
      (scalar.residency.start shippedStore ps at' p) (scalar.residency.start shippedStore ps' at' p) := by
  rintro ⟨_, x⟩ ⟨_, y⟩ one two _ _ rfl rfl
  have ⟨⟨near, id, _⟩, T'⟩ := begins_agree T h h' out (fun mem => absurd mem (T.free host _)) own _ _ one two _ _ rfl rfl
  obtain ⟨_, _, rfl, two⟩ := stepped (StoreProof.shipped_start _ (h' ▸ T.lstore) at' p) two
  obtain ⟨e, here, its, y⟩ := started two
  refine ⟨⟨near, id, ?_, fun yes => ?_⟩, T'⟩
  · rw [id, y, ite_eq_left rfl]; nofun
  · rw [id, its]; exact settled yes e (show specOf storeView l.packets p.val = _ from h'.symm ▸ here)

/-- What a start leaves at the host: a packet is in service that waited in `l`, or that is new. Or the host sends nothing. -/
def OnWay (g l y : State) : Prop :=
  ∃ r, Serves y.hosts r ∧ ∀ p, r = some p → packets y p.val ≠ none ∧ (p.val ∈ waiting l ∨ packets g p.val = none ∧ packets l p.val = none)

theorem Settled.same {p : Nat} (S : Settled l p) (table : packets y = packets l) (net : y.image = l.image) (spray : y.spray = l.spray) : Settled y p := by
  unfold Settled; rw [table, net, spray]; exact S

theorem host_serve_agree {H S : Bool} {out out'} {position} (T : Twin n A o x y) (host : n.kind = .Host) (own : ∀ p, ¬A p) (line : InLine g l y)
    (ripe : S = true → ∀ p ∈ waiting y, Settled y p) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2 ∧ OnWay g l y.1)
      (HostArm.serve H S x n parent (home n) position children out) (HostArm.serve H S y n parent 0#usize position children out') := by
  have once := line.1
  unfold HostArm.serve scalar.TransitionState.start_transmission
  have := fun (g l : State) at' p ps ps' (T : Twin n A o g l) h h' out settled => begins_held (S := S) (at' := at') (p := p) (ps := ps) (ps' := ps') T h h' out settled host own
  have := fun (g l : State) a b e => @settled_target_agree n A o g l S a b e
  have := fun (g l : State) s (a b : Packet) (T : Twin n A o g l) (near : Near a b) => send_host_int_agree (H := H) (s := s) T near boxes
  walk <;> first
    | (have kept := ‹∀ r, Serves _ r → Serves _ r›
       have F := ‹HostArm.Entered _ 0#usize _ _ _›
       have there := ‹specOf storeView _ _ ≠ none›
       exact ⟨_, F.serves rfl (kept _ ‹_›), fun _ h => by
         cases h; exact ⟨there, line.2 _ ‹_›⟩⟩)
    | exact ‹S = true → sprays _ _ = true → _ = true → picked _ _ ≠ none› ‹_› ‹_› ‹_›
    | exact (ripe ‹_› _ ‹_›).same ‹_› ‹_› ‹_›

/-! ## The start -/

/-- `host_tx_ready` in short: the card chooses, a sender builds its frame, and the packet at a position of the queue leaves. -/
def startOf (HPCC SPRAY : Bool) (x : State) (node : Node) (parent : event.Event) (children : alloc.vec.Vec event.Event) (out : Option Outgoing) :
    Result (core.result.Result Unit scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing) := do
  let r ← scalar.TransitionState.local_state_slot x node
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue slot =>
    let (r, x) ← scalar.host.TransitionState.host_choice x node slot
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue choice =>
      match choice with
      | none => ok (.Ok (), x, children, out)
      | some choice =>
        match choice with
        | .Queue position payload =>
          let (r, x) ← scalar.host.TransitionState.next_round x node slot payload
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => HostArm.serve HPCC SPRAY x node parent slot position children out
          | core.ops.control_flow.ControlFlow.Break e =>
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
            ok (r, x, children, out)
        | .Sender place kind =>
          let (r, x, children) ← scalar.host.pair.TransitionState.host_frame SPRAY x node parent place kind children
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => HostArm.serve HPCC SPRAY x node parent slot 0#usize children out
          | core.ops.control_flow.ControlFlow.Break e =>
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
            ok (r, x, children, out)
    | core.ops.control_flow.ControlFlow.Break e =>
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
      ok (r, x, children, out)
  | core.ops.control_flow.ControlFlow.Break e =>
    let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
    ok (r, x, children, out)

theorem starts_as {H S : Bool} {x : State} {out} : scalar.host.TransitionState.host_tx_ready H S x n parent children out = startOf H S x n parent children out := by
  unfold scalar.host.TransitionState.host_tx_ready startOf HostArm.serve
  rfl

/-- The packets of the queue have their path choice when the host starts to send. -/
theorem ripe {S : Bool} (T : Twin n A o g l) (T' : Twin n A o x y) (own : ∀ p, ¬A p) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o)
    (steered : S = true → DispatchProof.Completion.Steered g) (R : Ripens S g l y) : S = true → ∀ p ∈ waiting y, Settled y p := fun yes p mem => by
  rcases R yes (steered yes) p mem with ⟨old, table⟩ | done
  swap
  · exact done
  intro z here needs on
  obtain ⟨_, e, _, at', idle, _⟩ := (T.held p).waits old
  have was : packets o.2 p = some e := by rw [← at']; exact congrArg (specOf storeView · p) first.2.symm
  have read : Read n A o p := .inr ⟨own p, by unfold waiting at old ⊢; rw [← first.1]; exact old, e, was, idle⟩
  rw [T'.pick (by rw [here]; nofun)]
  exact T'.steered.ready ready p z here read (T'.still.1 ▸ T'.net ▸ needs)

theorem Ripens.refl {S : Bool} (waits : waiting y = waiting l) (table : packets y = packets l) : Ripens S g l y := fun _ _ _ mem => .inl ⟨waits ▸ mem, by rw [table]⟩

theorem Asks.line' (K : Asks g l x y) (once : (waiting l).Nodup) : InLine g l y := by unfold InLine; rw [K.line]; exact InLine.refl once

theorem Asks.ripens {S : Bool} {z : State} (K : Asks g l x y) (R : Ripens S x y z) : Ripens S g l z := fun yes steered p mem =>
  (R yes (steered.of K.still.1.1 K.still.1.2) p mem).imp_left fun ⟨old, same'⟩ => ⟨K.line ▸ old, by rw [same', K.table.2]⟩

/-- **The start of a transmission at a host**, also with HPCC. A packet that goes out waited at the host when the call began, or the host has just built it. -/
theorem host_start_agree {H S : Bool} {out out'} (T : Twin n A o g l) (host : n.kind = .Host) (own : ∀ p, ¬A p) (once : (waiting l).Nodup) (roots : Roots o.1.image n l.hosts)
    (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o) (steered : S = true → DispatchProof.Completion.Steered g) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2 ∧ OnWay g l y.1)
      (scalar.host.TransitionState.host_tx_ready H S g n parent children out) (scalar.host.TransitionState.host_tx_ready H S l n parent children out') := by
  rw [starts_as, starts_as]
  unfold startOf
  have := fun (x y : State) position children (T : Twin n A o x y) line ripe => host_serve_agree (g := g) (l := l) (H := H) (S := S) (parent := parent) (position := position) (children := children) T host own line ripe boxes
  walk
  all_goals have K := ‹Asks _ _ _ _›
  · exact ⟨none, K.free, nofun⟩
  · unfold InLine; rw [‹waiting _ = _›]; exact K.line' once
  · exact ripe T ‹_› own first ready steered (.refl (‹waiting _ = _›.trans K.line) (‹packets _ = packets _›.trans K.table.2)) ‹_› _ ‹_›
  · exact (K.line' once).trans ‹InLine _ _ _› K.table.1 K.table.2
  · exact ripe T ‹_› own first ready steered (K.ripens ‹Ripens _ _ _ _›) ‹_› _ ‹_›
  · exact K.roots _ _ roots
  · rw [K.line]; exact once

/-- The start of a transmission at a host, without HPCC. -/
@[agree] theorem host_tx_ready_agree {S : Bool} {out} (T : Twin n A o g l) (host : n.kind = .Host) (own : ∀ p, ¬A p) (once : (waiting l).Nodup) (roots : Roots o.1.image n l.hosts)
    (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o) (steered : S = true → DispatchProof.Completion.Steered g) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.host_tx_ready false S g n parent children out) (scalar.host.TransitionState.host_tx_ready false S l n parent children out) :=
  (host_start_agree T host own once roots first ready steered .off).mono fun _ _ step a b x y =>
    have ⟨T, same', boxed, _⟩ := step a b x y
    ⟨T, Prod.ext same' boxed.off⟩

/-- **A start at host `n` does the same on the state of its worker**: the same events, the same records, and the
    worker's state is still the part of the serial state. `once`: no packet waits twice at the host. `roots`: each flow of
    the host starts there. `ready`: each waiting packet of a sprayed flow has its path choice. `steered`: the sprayer
    knows the flows of the image. -/
theorem host_tx_ready_same {S : Bool} {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup)
    (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l)) (steered : S = true → DispatchProof.Completion.Steered g)
    (serial : scalar.host.TransitionState.host_tx_ready false S g n parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S l n parent children none = ok (.Ok (), l', c', none)) :
    c = c' ∧ Twin n nothing (g, l) g' l' := by
  have ⟨T, e⟩ := host_tx_ready_agree (P.twin nothing fun _ h => h.elim) host (fun _ => id) once roots ⟨rfl, rfl⟩ ready steered _ _ serial local' _ _ rfl rfl
  exact ⟨congrArg Prod.fst e, T⟩

/-- **A start at another host keeps the part of `n`.** -/
theorem host_tx_ready_elsewhere {S : Bool} {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (apart : Apart m n) (host : m.kind = .Host) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p)) (once : (waiting k).Nodup)
    (roots : Roots g.image m k.hosts) (ready : Ready m nothing (g, k)) (steered : S = true → DispatchProof.Completion.Steered g)
    (serial : scalar.host.TransitionState.host_tx_ready false S g m parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S k m parent children none = ok (.Ok (), k', c', none)) :
    Part n g' l :=
  (host_tx_ready_same Q host once roots ready steered serial local').2.keeps P apart share (fun _ h => h.elim) fun _ h => h.elim

end LocalProof
