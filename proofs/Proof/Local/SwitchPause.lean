import Proof.Local.HostComplete
import Proof.Local.SwitchArrival

/-! # A pause or resume frame at a switch

`pfc::reception::switch` reads and writes one port through the trait `SwitchStore`. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)
open scalar.pfc.reception

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-! ## The class orders -/

abbrev compare' := (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp
abbrev Keys := List ((Usize × Usize) × Order)

theorem compared (i a q b : Usize) : compare' (i, q) (a, b) = ok ((compare i.val a.val).then (compare q.val b.val)) := by
  simp only [compare', Pair.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp, bind_ok]
  cases compare i.val a.val <;> rfl

theorem equal {i a q b : Usize} : (compare i.val a.val).then (compare q.val b.val) = .eq ↔ a.val = i.val ∧ b.val = q.val := by
  rw [Ordering.then_eq_eq, Nat.compare_eq_eq, Nat.compare_eq_eq]; exact and_congr eq_comm eq_comm

/-- A look-up finds the order of the queue. -/
theorem found_order {i q : Usize} : ∀ {es : Keys} {r}, Entries.find (core.borrow.Borrow.Blanket (Usize × Usize)).borrow compare' (i, q) es = ok r →
    (es.find? fun e => decide (e.1.1.val = i.val ∧ e.1.2.val = q.val)).map (·.2) = r
  | [], r, run => same run
  | ((a, b), v) :: es, r, run => by
    unfold Entries.find at run
    rw [show (core.borrow.Borrow.Blanket (Usize × Usize)).borrow (a, b) = ok (a, b) from rfl, bind_ok, compared, bind_ok] at run
    by_cases h : a.val = i.val ∧ b.val = q.val
    · rw [equal.mpr h] at run
      rw [List.find?_cons_of_pos (by simpa using h)]; exact same run
    · rw [List.find?_cons_of_neg (by simpa using h)]
      refine found_order ?_
      cases c : (compare i.val a.val).then (compare q.val b.val) with
      | eq => exact absurd (equal.mp c) h
      | _ => rwa [c] at run

@[agree] theorem order_read_agree {q : Usize} (T : Twin n A o g l) (at' : n.kind = .Switch) :
    Agree Eq (scalar.TransitionState.pfc_order g (home n) q) (scalar.TransitionState.pfc_order l 0#usize q) := by
  have get : ∀ {x : State} {i r}, scalar.TransitionState.pfc_order x i q = ok r → order x.switch_pfc_orders i.val q.val = r := fun {x i r} run => by
    unfold scalar.TransitionState.pfc_order at run
    cases e : x.switch_pfc_orders <;> rw [e] at run
    · exact same run
    · exact found_order run
  exact fun _ _ x y => (get x).symm.trans ((T.orders.mine at' q.val).trans (get y))

theorem placed {k v} : ∀ {es es' : Keys}, Entries.place compare' k v es = ok es' → ∃ a b, es = a ++ b ∧ es' = a ++ (k, v) :: b
  | [], _, run => ⟨[], [], rfl, (same run).symm⟩
  | e :: es, es', run => by
    unfold Entries.place at run
    obtain ⟨c, _, run⟩ := bound run
    cases c with
    | lt => exact ⟨[], e :: es, rfl, (same run).symm⟩
    | _ =>
      obtain ⟨tail, rest, run⟩ := bound run
      obtain ⟨a, b, rfl, rfl⟩ := placed rest
      exact ⟨e :: a, b, rfl, (same run).symm⟩

/-- `install` stores the order of one queue. -/
theorem installed {x y : State} {i q : Usize} {v}
    (run : scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install x i q v = ok y) :
    ∃ t, y = { x with switch_pfc_orders := t } ∧ ∀ i' j, order t i' j = if i' = i.val ∧ j = q.val then some v else order x.switch_pfc_orders i' j := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install at run
  obtain ⟨t, which, run⟩ := bound run
  have ⟨m, some', old⟩ : ∃ m, t = some m ∧ order t = order x.switch_pfc_orders := by
    cases e : x.switch_pfc_orders <;> rw [e] at which
    · obtain ⟨m, make, which⟩ := bound which
      cases same make; cases same which
      exact ⟨_, rfl, rfl⟩
    · cases same which; exact ⟨_, rfl, rfl⟩
  subst some'
  rw [← old]
  obtain ⟨⟨_, bm⟩, insert, run⟩ := bound run
  cases same run
  refine ⟨_, rfl, fun i' j => ?_⟩
  unfold alloc.collections.btree.map.BTreeMap.insert at insert
  obtain ⟨⟨_, es⟩, i₁, e⟩ := bound insert
  cases same e
  unfold Entries.insert at i₁
  obtain ⟨found, i₂, i₃⟩ := bound i₁
  have parts := SwitchReady.split_at (es := m.entries) i₂
  cases found with
  | some e =>
    obtain ⟨front, k, w, rest⟩ := e
    cases same i₃
    obtain ⟨whole, one, two, skip⟩ := parts
    simp only [order, Option.bind_some, whole, find_order one two skip]
    split <;> rfl
  | none =>
    obtain ⟨es', place, e⟩ := bound i₃
    cases same e
    obtain ⟨front, rest, whole, rfl⟩ := placed place
    simp only [order, Option.bind_some, whole, find_order (i := i) (q := q) (k := (i, q)) rfl rfl fun e mem => parts e (whole ▸ List.mem_append_left _ mem)]
    split
    · rfl
    · rw [List.find?_append]

@[agree] theorem install_agree {q v s w} (T : Twin n A o g l) (at' : n.kind = .Switch) (now : g.spray = s) (still : queued l = w) : Agree (fun x y => Twin n A o x y ∧ x.spray = s ∧ queued y = w)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install g (home n) q v)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install l 0#usize q v) := fun a b x y => by
  obtain ⟨t, rfl, one⟩ := installed x
  obtain ⟨t', rfl, two⟩ := installed y
  exact ⟨{ T with orders := ⟨fun k j => (one _ _).trans ((two _ _).trans (by rw [T.orders.mine k j]; simp)).symm,
    fun i j away => by rw [one, ite_eq_right fun h => away.resolve_right (fun h => h at') h.1, T.orders.other i j away]⟩ }, now, still⟩

/-! ## The port -/

abbrev store := scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global

@[agree] theorem port_read_agree {q} (T : Twin n A o g l) : Agree Eq
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read g (home n) q)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read l 0#usize q) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read
  walk

@[agree] theorem locate_agree {at' link q} (T : Twin n A o g l) :
    Agree (Both Eq) (locate_loop store g (home n) at' link q) (locate_loop store l 0#usize at' link q) := by
  refine locate_loop.fixpoint_induct store g (home n) at' link (fun f => ∀ q, Agree (Both Eq) (f q) (locate_loop store l 0#usize at' link q))
    Agree.loop₁ (fun f ih q => ?_) q
  rw [locate_loop]
  walk

/-- A header has the priority of its packet. -/
theorem priority_kin {f : image.FlowDescriptor} {a b : Packet} (kin : Kin a b) : Agree Eq (f.packet_priority a.kind) (f.packet_priority b.kind) := by
  obtain ⟨_, _, same | ⟨_, _, was, now⟩⟩ := kin
  · rw [same]; exact fun _ _ x y => DispatchProof.Completion.same (x.symm.trans y)
  · rw [was, now]; exact fun _ _ x y => (DispatchProof.Completion.same x).symm.trans (DispatchProof.Completion.same y)

@[agree] theorem class_agree {p} (T : Twin n A o g l) : Agree (Both Eq) (packet_class store g p) (packet_class store l p) := by
  unfold packet_class
  refine Agree.attempt (read_kin T) ?_ (by intros; walk) (by intros; walk)
  rintro a b ⟨kin, _, _⟩
  have order := fun f => @priority_kin f a b kin
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, show a.flow = b.flow from kin.2.1.symm]
  walk

/-- The rows about services are outside the relation. -/
@[write] theorem Twin.probe (T : Twin n A o g l) (v w) : Twin n A o { g with pfc_service_probe := v } { l with pfc_service_probe := w } := { T with }

@[agree] theorem note_agree {at' q r s w} (T : Twin n A o g l) (now : g.spray = s) (still : queued l = w) : Agree (fun x y => Twin n A o x y ∧ x.spray = s ∧ queued y = w)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note g at' (home n) q r)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note l at' 0#usize q r) := fun _ _ x y => by
  obtain ⟨_, _, x⟩ := bound x; obtain ⟨_, _, x⟩ := bound x; cases same x
  obtain ⟨_, _, y⟩ := bound y; obtain ⟨_, _, y⟩ := bound y; cases same y
  exact ⟨T.probe _ _, now, still⟩

/-- The port that both engines lend: they take back the same port. -/
@[agree] theorem write_agree {q s w} (T : Twin n A o g l) (now : g.spray = s) (still : queued l = w) : Agree (fun x y => x.1 = y.1 ∧ ∀ v, Twin n A o (x.2 v) (y.2 v) ∧ (x.2 v).spray = s ∧ queued (y.2 v) = w)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write g (home n) q)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write l 0#usize q) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write
  subst still
  walk <;> first
    | (refine Lined.put (u := ?_) (c := ?_) (i := ?_) (u' := ?_) ?_ ?_ ?_
       pick_goal 6; assumption; pick_goal 2; rfl; exact still_waits rfl (pfc_back (by assumption) _))
    | (refine queued_same (v := ?_) (u := ?_) (c₁ := ?_) (i := ?_) (u' := ?_) (by assumption) ?_ ?_ ?_ ?_
       pick_goal 7; assumption; pick_goal 3; rfl; pick_goal 2; rfl; exact still_waits rfl (pfc_back (by assumption) _))

/-! ## The next packet -/

variable {S : Type} {F : core.ops.function.Fn S event.PayloadId (core.result.Result Usize scalar.ExecutionError)} {c c' : S}

/-- The step ends the frame that arrived. -/
@[agree] theorem receive_agree {port : scalar.pfc.Port} {parent header waiting children s} {w : List Nat} (same : ∀ p, Agree (Both Eq) (F.call c p) (F.call c' p)) (mine : A parent.payload.val)
    (bare : picked s parent.payload.val = none) (out : parent.payload.val ∉ w) :
    Agree (Step fun a b x y => a = b ∧ (A a.terminal.val ∧ picked s a.terminal.val = none ∧ a.terminal.val ∉ w) ∧ x = y)
      (scalar.pfc.Port.receive F port parent header waiting c children) (scalar.pfc.Port.receive F port parent header waiting c' children) := by
  unfold scalar.pfc.Port.receive scalar.pfc.Waiting.first
  walk

@[agree] theorem build_agree {left right t i} (same : ∀ p, Agree (Both Eq) (F.call c p) (F.call c' p)) : Agree (Both Eq)
    (scalar.pfc.order.PfcClassOrder.build_loop alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane F left right c t i)
    (scalar.pfc.order.PfcClassOrder.build_loop alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane F left right c' t i) := by
  refine scalar.pfc.order.PfcClassOrder.build_loop.fixpoint_induct _ F left right c (fun f => ∀ t i, Agree (Both Eq) (f t i)
    (scalar.pfc.order.PfcClassOrder.build_loop alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane F left right c' t i))
    Agree.loop₂ (fun f ih t i => ?_) t i
  rw [scalar.pfc.order.PfcClassOrder.build_loop]
  walk

/-! ## The reception -/

@[agree] theorem ensure_agree {q s w} (T : Twin n A o g l) (at' : n.kind = .Switch) (now : g.spray = s) (still : queued l = w) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ x.spray = s ∧ queued y = w) (ensure store g (home n) q) (ensure store l 0#usize q) := by
  unfold ensure
  walk

@[agree] theorem prepare_agree {parent header children s} {w : List Nat} (T : Twin n A o g l) (at' : n.kind = .Switch) (mine : A parent.payload.val) (bare : picked s parent.payload.val = none) (out : parent.payload.val ∉ w) :
    Agree (Step fun a b x y => a = b ∧ (A a.2.terminal.val ∧ picked s a.2.terminal.val = none ∧ a.2.terminal.val ∉ w) ∧ x = y)
      (scalar.pfc.reception.prepare store g (home n) n parent header children) (scalar.pfc.reception.prepare store l 0#usize n parent header children) := by
  unfold scalar.pfc.reception.prepare wake_order
  walk

@[agree] theorem pause_agree {parent header children s w} (T : Twin n A o g l) (at' : n.kind = .Switch) (mine : A parent.payload.val)
    (bare : picked s parent.payload.val = none) (now : g.spray = s) (still : queued l = w) (out : parent.payload.val ∉ w) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_pfc_remote_arrival g n parent header children)
      (scalar.switch.TransitionState.switch_pfc_remote_arrival l n parent header children) := by
  unfold scalar.switch.TransitionState.switch_pfc_remote_arrival scalar.pfc.reception.switch Receipt.finish
  walk <;> (simp only [queued] at *; simp_all only [not_false_eq_true])

/-! ## The handler -/

@[agree] theorem switch_remote_arrival_agree {H S C : Bool} {parent : event.Event} {children} (T : Twin n A o g l) (at' : n.kind = .Switch) (free : ∀ p, ¬A.busy p) (sole : Sole l)
    (small : ∀ y, packets l parent.payload.val = some y → Small g.image y.descriptor) (mine : A parent.payload.val) (out : parent.payload.val ∉ queued l)
    (ready : Ready n A o) (plain : Plain g l parent.payload) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.switch.TransitionState.switch_remote_arrival H S C g n parent children)
      (scalar.switch.TransitionState.switch_remote_arrival H S C l n parent children) := by
  unfold scalar.switch.TransitionState.switch_remote_arrival scalar.TransitionState.packet
  refine Agree.attempt (read_arrived T rfl rfl mine) ?_ (by intros; walk) (by intros; walk)
  rintro p _ ⟨rfl, mine', ⟨y, here, rfl⟩, _, asked⟩
  have bare := plain y here
  have key : y.descriptor.id = parent.payload := UScalar.eq_of_val_eq (T.asked here).1
  have idle : Idle l y.descriptor.id.val := key ▸ ⟨y, here, (T.moved _).idle mine y here⟩
  cases kind : y.descriptor.kind <;> rw [kind] at bare <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, kind] <;> first
      | exact queued_agree T at' free sole mine mine' ⟨y, key ▸ here, rfl⟩ (small y here) ready asked key idle (key ▸ out) on
      | exact pause_agree T at' mine (bare rfl) rfl rfl out
      | exact return_agree T mine free at' out (bare rfl) rfl

section
variable {S C : Bool} {parent : event.Event} {children c c' : alloc.vec.Vec event.Event} {m : Node} {g' l' k k' : State}

/-- **An arrival at switch `n` does the same on the state of its worker**: the same events, the same
    records, and the worker's state is still the part of the serial state. `fresh`: the switch does not
    transmit the packet that arrives. `out`: that packet does not wait at the switch. `ready`: each packet of a sprayed flow at the switch has its path choice.
    `plain`: a pause or credit return has none. `sole`: no port trims and also pauses its neighbours. `small`: a data packet that a port
    may cut has a size between 0 and 2^32. -/
theorem switch_remote_arrival_same (P : Part n g l) (on : S = g.spray.isSome) (at' : n.kind = .Switch) (sole : Sole l)
    (small : ∀ y, packets l parent.payload.val = some y → Small g.image y.descriptor)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ queued l)
    (ready : Ready n (arrival parent.payload) (g, l)) (plain : Plain g l parent.payload)
    (serial : scalar.switch.TransitionState.switch_remote_arrival false S C g n parent children = ok (.Ok (), g', c))
    (local' : scalar.switch.TransitionState.switch_remote_arrival false S C l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' :=
  (switch_remote_arrival_agree (P.twin (arrival parent.payload) fun _ h => h ▸ fresh) at' (fun _ h => h) sole small rfl out ready plain on _ _ serial local' _ _ rfl rfl).symm

/-- **An arrival at another switch keeps the part of `n`**, also when `n` still transmits the packet that
    arrives. `share`: the serial count of the transmissions of a packet covers those of both LPs.
    `away`: `n` has the packet only while it transmits it. -/
theorem switch_remote_arrival_elsewhere (P : Part n g l) (Q : Part m g k) (on : S = g.spray.isSome) (apart : Apart m n) (at' : m.kind = .Switch) (sole : Sole k)
    (small : ∀ y, packets k parent.payload.val = some y → Small g.image y.descriptor)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ queued k)
    (ready : Ready m (arrival parent.payload) (g, k)) (plain : Plain g k parent.payload)
    (single : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → sent (packets g p) = 1) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters ≠ 0)
    (serial : scalar.switch.TransitionState.switch_remote_arrival false S C g m parent children = ok (.Ok (), g', c))
    (local' : scalar.switch.TransitionState.switch_remote_arrival false S C k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (switch_remote_arrival_same Q on at' sole small fresh out ready plain serial local').2.keeps P apart share (fun _ h => h ▸ away) (fun _ h => h.elim) single

end

end LocalProof
