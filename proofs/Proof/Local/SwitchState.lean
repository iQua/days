import Proof.Local.State
import Proof.Dispatch.SwitchPause
import Proof.Dispatch.SwitchAdmit

/-! # Reads and writes at a switch

The switch, its byte counts, its class orders, and the packets that a switch makes, marks and drops. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.Completion (bound same sink waitingPackets)
open StoreProof (StoreInv payloadOf storeView specOf Refines)
open DispatchProof.HostArm (sprays)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

abbrev Packets := packet_store.PacketStore scalar.ResidentPacket

/-! ## The switch and its byte counts -/

section tables
variable {σ α : Type} {look : σ → Nat → Option α} {g₀ l₀ gt lt : σ}

/-- Both tables lend the entry `a` of `n`, and take back what is stored. -/
structure Kept (n : Node) (look : σ → Nat → Option α) (gt lt : σ) (a : α) (b b' : α → σ) : Prop where
  was : look lt 0 = some a
  put : ∀ v j, look (b v) j = if j = (home n).val then some v else look gt j
  put' : ∀ v, look (b' v) 0 = some v
  mine : ∀ v, Mine n look (b v) (b' v)

inductive Lend (n : Node) (look : σ → Nat → Option α) (gt lt : σ) : α × (α → σ) → α × (α → σ) → Prop
  | mk {a b b'} : Kept n look gt lt a b b' → Lend n look gt lt (a, b) (a, b')

theorem Table.back {a : α} {b b' : α → σ} (T : Table n look g₀ l₀ gt lt) (K : Kept n look gt lt a b b') (v : α) : Table n look g₀ l₀ (b v) (b' v) :=
  T.put K.was (K.put v) (K.put' v)

theorem lend {x y : α × (α → σ)} (M : Mine n look gt lt) (one : look gt (home n).val = some x.1 ∧ ∀ v j, look (x.2 v) j = if j = (home n).val then some v else look gt j)
    (two : look lt 0 = some y.1 ∧ ∀ v j, look (y.2 v) j = if j = 0 then some v else look lt j) : Lend n look gt lt x y := by
  obtain ⟨x, b⟩ := x; obtain ⟨y, b'⟩ := y
  cases (M _ two.1).symm.trans one.1
  exact .mk ⟨two.1, one.2, fun v => (two.2 v 0).trans (ite_eq_left rfl), fun v a h => by simp_all⟩

theorem set_look {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) (v : α) (j : Nat) :
    (l.set i v)[j]? = if j = i then some v else l[j]? := by
  rw [List.getElem?_set]
  have := (List.getElem?_eq_some_iff.mp h).1
  by_cases e : i = j
  · subst e; simp [this]
  · simp [e, Ne.symm e]

@[agree] theorem index_mut_agree {v v' : alloc.vec.Vec α} (M : Mine n vec v v') :
    Agree (Lend n vec v v') (alloc.vec.Vec.index_mut one v (home n)) (alloc.vec.Vec.index_mut one v' 0#usize) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y
  have ⟨x, bx⟩ := SwitchArm.taken x
  have ⟨y, by'⟩ := SwitchArm.taken y
  refine lend M ⟨x, fun v j => ?_⟩ ⟨y, fun v j => ?_⟩
  · simp only [vec, bx]; exact set_look x v j
  · simp only [vec, by']; exact set_look y v j

theorem slice_get {v : Slice α} {i : Usize} {a} (h : Slice.index_usize v i = ok a) : v.val[i.val]? = some a := by
  unfold Slice.index_usize at h
  cases e : v.val[i.val]? <;> simp_all

@[agree] theorem slice_index_agree {v v' : Slice α} (M : Mine n slice v v') :
    Agree Eq (Slice.index_usize v (home n)) (Slice.index_usize v' 0#usize) := fun _ _ x y =>
  Option.some.inj ((slice_get x).symm.trans (M _ (slice_get y)))

@[agree] theorem slice_index_mut_agree {v v' : Slice α} (M : Mine n slice v v') :
    Agree (Lend n slice v v') (Slice.index_mut_usize v (home n)) (Slice.index_mut_usize v' 0#usize) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y
  unfold Slice.index_mut_usize at x y
  obtain ⟨_, i, e⟩ := bound x; cases same e
  obtain ⟨_, j, e⟩ := bound y; cases same e
  have x := slice_get i
  have y := slice_get j
  refine lend M ⟨x, fun v j => ?_⟩ ⟨y, fun v j => ?_⟩
  · simp only [slice, Slice.set_val_eq]; exact set_look x v j
  · simp only [slice, Slice.set_val_eq]; exact set_look y v j

end tables

/-! ## The class orders -/

/-- Both tables lend the order of queue `q`, and take back an order, if there was one. -/
structure KeptOrder (n : Node) (q : Nat) (gt lt : Option scalar.PfcClassOrders) (a : Option Order)
    (b b' : Option Order → Option scalar.PfcClassOrders) : Prop where
  was : order lt 0 q = a
  put : ∀ v i j, order (b v) i j = if (i = (home n).val ∧ j = q) ∧ v.isSome ∧ a.isSome then v else order gt i j
  put' : ∀ v i j, order (b' v) i j = if (i = 0 ∧ j = q) ∧ v.isSome ∧ a.isSome then v else order lt i j

inductive LendOrder (n : Node) (q : Nat) (gt lt : Option scalar.PfcClassOrders) :
    Option Order × (Option Order → Option scalar.PfcClassOrders) → Option Order × (Option Order → Option scalar.PfcClassOrders) → Prop
  | mk {a b b'} : KeptOrder n q gt lt a b b' → LendOrder n q gt lt (a, b) (a, b')

/-- A look-up in a list with the entry of queue `q` at slot `i`. -/
theorem find_order {front rest : List ((Usize × Usize) × Order)} {k : Usize × Usize} {v : Order} {i q : Usize} (one : k.1.val = i.val) (two : k.2.val = q.val)
    (skip : ∀ e ∈ front, ¬(e.1.1.val = i.val ∧ e.1.2.val = q.val)) {i' j : Nat} :
    (front ++ (k, v) :: rest).find? (fun e => decide (e.1.1.val = i' ∧ e.1.2.val = j)) = if i' = i.val ∧ j = q.val then some (k, v) else
      (front.find? fun e => decide (e.1.1.val = i' ∧ e.1.2.val = j)).or (rest.find? fun e => decide (e.1.1.val = i' ∧ e.1.2.val = j)) := by
  rw [List.find?_append]
  split
  · next h =>
    rw [h.1, h.2, List.find?_eq_none.mpr (fun e mem => by simpa using skip e mem), Option.none_or, List.find?_cons_of_pos (by simp [one, two])]
  · next h =>
    rw [List.find?_cons_of_neg (by simp only [decide_eq_true_eq, one, two]; exact fun e => h ⟨e.1.symm, e.2.symm⟩)]

/-- `entry_mut` lends the order of one queue and stores what comes back. -/
theorem lent_order {t : Option scalar.PfcClassOrders} {i q : Usize} {a back} (run : scalar.PfcClassOrders.entry_mut t i q = ok (a, back)) :
    order t i.val q.val = a ∧ ∀ v i' j, order (back v) i' j = if (i' = i.val ∧ j = q.val) ∧ v.isSome ∧ a.isSome then v else order t i' j := by
  unfold scalar.PfcClassOrders.entry_mut at run
  cases t with
  | none =>
    cases same run
    exact ⟨rfl, fun v i' j => by simp [order]⟩
  | some map =>
    dsimp only at run
    obtain ⟨⟨o1, back1⟩, get, run⟩ := bound run
    cases same run
    unfold alloc.collections.btree.map.BTreeMap.get_mut at get
    obtain ⟨found, split, get⟩ := bound get
    have parts := SwitchReady.split_at split
    cases found with
    | none =>
      cases same get
      have absent : order (some map) i.val q.val = none := by
        simp only [order, Option.bind_some, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
        exact parts
      exact ⟨absent, fun v i' j => by simp⟩
    | some e =>
      obtain ⟨front, k, v, rest⟩ := e
      cases same get
      obtain ⟨whole, one, two, skip⟩ := parts
      refine ⟨by simp only [order, Option.bind_some, whole, find_order one two skip]; simp, fun v i' j => ?_⟩
      cases v with
      | none => simp
      | some v => simp only [order, Option.bind_some, whole, find_order one two skip, Option.isSome_some, and_true]; split <;> rfl

@[agree] theorem order_agree {t t' : Option scalar.PfcClassOrders} {t₀} {q : Usize} (T : Orders n t₀ t t') (at' : n.kind = .Switch) :
    Agree (LendOrder n q.val t t') (scalar.PfcClassOrders.entry_mut t (home n) q) (scalar.PfcClassOrders.entry_mut t' 0#usize q) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ x y
  obtain ⟨one, x⟩ := lent_order x
  obtain ⟨two, y⟩ := lent_order y
  cases two.symm.trans ((T.mine at' q.val).symm.trans one)
  exact .mk ⟨two, x, y⟩

theorem Orders.back {t₀ t t' : Option scalar.PfcClassOrders} {q a b b'} (T : Orders n t₀ t t') (K : KeptOrder n q t t' a b b') (at' : n.kind = .Switch)
    (v : Option Order) : Orders n t₀ (b v) (b' v) where
  mine k j := by rw [K.put, K.put', T.mine k j]; simp
  other i j away := by
    have ne := away.resolve_right fun h => h at'
    rw [K.put, ite_eq_right fun h => ne h.1.1, T.other i j away]

/-! ## Writes -/

/-- The packets that wait at the switch `v` waited at `a`, or the worker has them and does not transmit them. -/
inductive Lined (l : State) (a v : image.SwitchState) : Prop
  | same : v.queues = a.queues → Lined l a v
  | put {i : Usize} {u u' c} : v.queues = c u' → alloc.vec.Vec.index_mut one a.queues i = ok (u, c) → waitingPackets u' = waitingPackets u → Lined l a v
  | joins {i : Usize} {u u' c} : v.queues = c u' → alloc.vec.Vec.index_mut one a.queues i = ok (u, c) →
      (∀ p ∈ waitingPackets u', p ∈ waitingPackets u ∨ Idle l p.val) → Lined l a v
  | sub : (∀ p ∈ lined v, p ∈ lined a) → Lined l a v

/-- The packets of the queue that is stored come from its old content, or have the property `P`. -/
theorem lined_put {a v : image.SwitchState} {i : Usize} {u u' : image.SwitchQueueState} {c} {P : Nat → Prop} (now : v.queues = c u')
    (lent : alloc.vec.Vec.index_mut one a.queues i = ok (u, c)) (sub : ∀ p ∈ waitingPackets u', p ∈ waitingPackets u ∨ P p.val) : ∀ p ∈ lined v, p ∈ lined a ∨ P p := fun p mem => by
  have ⟨at', put⟩ := SwitchArm.taken lent
  simp only [lined, now, put, List.mem_flatMap, List.mem_map] at mem ⊢
  obtain ⟨x, inside, p, mem, rfl⟩ := mem
  rcases List.mem_or_eq_of_mem_set inside with old | rfl
  · exact .inl ⟨x, old, p, mem, rfl⟩
  · exact (sub p mem).imp_left fun h => ⟨u, List.mem_of_getElem? at', p, h, rfl⟩

theorem lined_same {a v : image.SwitchState} {i : Usize} {u u' : image.SwitchQueueState} {c} (now : v.queues = c u')
    (lent : alloc.vec.Vec.index_mut one a.queues i = ok (u, c)) (same : waitingPackets u' = waitingPackets u) : lined v = lined a := by
  have ⟨at', put⟩ := SwitchArm.taken lent
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp at'
  simp only [lined, now, put, List.flatMap_def, List.map_set, same, ← eq]
  rw [← List.getElem_map (f := fun q : image.SwitchQueueState => (waitingPackets q).map (·.val)) (h := by simpa using fits), List.set_getElem_self]

theorem Lined.within {a v : image.SwitchState} (L : Lined l a v) : ∀ p ∈ lined v, p ∈ lined a ∨ Idle l p := fun p mem => by
  cases L with
  | same h => rw [lined, h] at mem; exact .inl mem
  | put h lent keep => exact lined_put h lent (fun p h => .inl (keep ▸ h)) p mem
  | joins h lent sub => exact lined_put h lent sub p mem
  | sub h => exact .inl (h p mem)

section writes
variable {a : image.SwitchState} {b b' : image.SwitchState → alloc.vec.Vec image.SwitchState}
  {c : alloc.vec.Vec U64} {d d' : alloc.vec.Vec U64 → Slice (alloc.vec.Vec U64)}
  {e : Option Order} {f f' : Option Order → Option scalar.PfcClassOrders} {q : Nat}

/-- A write that keeps the packets that wait. -/
theorem queued_same {g₀ l' : State} {v} {i : Usize} {u u' c₁} (K : Kept n vec g₀.switch_states l.switch_states a b b') (put : l'.switch_states = b' v)
    (lent : alloc.vec.Vec.index_mut one a.queues i = ok (u, c₁)) (now : v.queues = c₁ u') (same : waitingPackets u' = waitingPackets u) : queued l' = queued l := by
  unfold queued
  rw [put, K.put' v, K.was]; exact lined_same now lent same

/-- The clause after a write of the switch. Each packet that waits now did so before, or the worker has it and does not transmit it. -/
theorem Twin.rested {A' : Owned} {l' : State} {v} (T : Twin n A' o g l) (K : Kept n vec g.switch_states l.switch_states a b b') (put : l'.switch_states = b' v) (same : l'.packets = l.packets)
    (queue : ∀ p ∈ lined v, (p ∈ lined a ∧ (A'.busy p → A.busy p)) ∨ Idle l p) : ∀ p ∈ queued l', A.busy p ∨ Idle l' p := fun p mem => by
  have idle : Idle l' p ↔ Idle l p := by unfold Idle packets; rw [same]
  rw [idle]
  unfold queued at mem
  rw [put, K.put' v] at mem
  rcases queue p mem with ⟨old, free⟩ | h
  · exact (T.rests p (by unfold queued; rw [K.was]; exact old)).imp_left free
  · exact .inr h

@[write] theorem Twin.switch (T : Twin n A o g l) (K : Kept n vec g.switch_states l.switch_states a b b') (v) (L : Lined l a v) :
    Twin n A o { g with switch_states := b v } { l with switch_states := b' v } :=
  { T with switches := T.switches.back K v, rests := T.rested K rfl rfl fun p mem => (L.within p mem).imp_left (⟨·, id⟩) }

@[write] theorem Twin.bytes_back (T : Twin n A o g l) (K : Kept n slice g.switch_queue_bytes l.switch_queue_bytes c d d') (v) :
    Twin n A o { g with switch_queue_bytes := d v } { l with switch_queue_bytes := d' v } :=
  { T with bytes := T.bytes.back K v }

@[write] theorem Twin.port (T : Twin n A o g l) (K : Kept n vec g.switch_states l.switch_states a b b')
    (B : Kept n slice g.switch_queue_bytes l.switch_queue_bytes c d d') (v w) (L : Lined l a v) :
    Twin n A o { g with switch_states := b v, switch_queue_bytes := d w } { l with switch_states := b' v, switch_queue_bytes := d' w } :=
  { T with switches := T.switches.back K v, bytes := T.bytes.back B w, rests := T.rested K rfl rfl fun p mem => (L.within p mem).imp_left (⟨·, id⟩) }

@[write] theorem Twin.port_order (T : Twin n A o g l) (K : Kept n vec g.switch_states l.switch_states a b b')
    (B : Kept n slice g.switch_queue_bytes l.switch_queue_bytes c d d') (O : KeptOrder n q g.switch_pfc_orders l.switch_pfc_orders e f f')
    (v w u) (at' : n.kind = .Switch) (L : Lined l a v) :
    Twin n A o { g with switch_states := b v, switch_queue_bytes := d w, switch_pfc_orders := f u }
      { l with switch_states := b' v, switch_queue_bytes := d' w, switch_pfc_orders := f' u } :=
  { T with switches := T.switches.back K v, bytes := T.bytes.back B w, orders := T.orders.back O at' u, rests := T.rested K rfl rfl fun p mem => (L.within p mem).imp_left (⟨·, id⟩) }

/-- The rows about queues and mechanisms are outside the relation. -/
@[write] theorem Twin.aqm (T : Twin n A o g l) (v w) : Twin n A o { g with aqm_transitions := v } { l with aqm_transitions := w } := { T with }
@[write] theorem Twin.mechanism (T : Twin n A o g l) (v w) :
    Twin n A o { g with mechanism_transitions := v } { l with mechanism_transitions := w } := { T with }

/-- The stores as they are. -/
@[write] theorem Twin.stored {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps') :
    Twin n A o { g with packets := ps } { l with packets := ps' } := by
  subst h h'; exact T

end writes

/-! ## Packets -/

theorem saved_none {t : Packets} {p : Nat} (none' : storeView t p = none) : saved t p = 0#u32 := by unfold saved; rw [none']; rfl

/-- Both engines store a new packet. -/
theorem new_cell {owned st en w : Prop} {s₀ s : U32} {a₀ b₀ : Option Entry} {d : Packet} {t : Option Nat} (M : Moved owned st en s₀ s a₀ b₀ none none) :
    Held w s (some ⟨d, t, 0, false⟩) (some ⟨d, t, 0, false⟩) ∧ Moved owned st en s₀ s a₀ b₀ (some ⟨d, t, 0, false⟩) (some ⟨d, t, 0, false⟩) := by
  have count := M.count
  refine ⟨⟨fun _ h => ⟨_, rfl, by cases h; exact ⟨fun z => absurd rfl z, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩⟩, fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩⟩, count, fun h x₀ e => .inl ?_, fun _ _ _ => .inl ?_, fun _ _ h => by cases h; rfl,
    fun h y₀ e z => (by obtain ⟨_, no, _⟩ := M.stays h y₀ e z; cases no), fun _ _ _ h => (by cases h; exact ⟨_, rfl, rfl⟩), fun h x₀ e live => ?_, fun _ _ _ _ _ => nofun, M.length,
    fun h y₀ e z => (by obtain ⟨_, no, _⟩ := M.stays h y₀ e z; cases no)⟩
  · rcases M.other h x₀ e with old | ⟨_, no, _⟩
    · exact old
    · cases no
  · simp only [sent, Option.elim_none] at count ⊢; omega
  · rcases M.other h x₀ e with ⟨_, _, dead⟩ | ⟨_, no, _⟩
    · cases live.symm.trans dead
    · cases no

/-- Both packet tables have the packet, and nobody transmits it. -/
def New (ps ps' : Packets) (p : event.PayloadId) : Prop := Held True (saved ps p.val) (specOf storeView ps p.val) (specOf storeView ps' p.val)

/-- The packet starts at this host, or it was in no table when the call began. So the call may choose its path. -/
def Fresh (A : Owned) (o : State × State) (p : Nat) : Prop := A.first p ∨ ∀ x, packets o.1 p = some x → Alone (A p) (packets o.1 p) (packets o.2 p)

/-- `plain`: at a switch, no data packet comes into the table during a call. -/
@[agree] theorem enter_agree {ps ps' : Packets} {packet time} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (plain : n.kind = .Host ∨ sprays o.1.image packet = false) :
    Agree (Step fun _ _ x y => Twin n A o { g with packets := x } { l with packets := y } ∧ New x y packet.id ∧ Fresh A o packet.id.val)
      (scalar.residency.enter StoreProof.shippedStore ps packet time) (scalar.residency.enter StoreProof.shippedStore ps' packet time) := by
  subst h h'
  rintro ⟨_, ps⟩ ⟨_, ps'⟩ x y _ _ rfl rfl
  obtain ⟨inv, _, _, one⟩ := stepped (StoreProof.shipped_enter_returned _ T.store packet time n.id x) x
  obtain ⟨inv', _, _, two⟩ := stepped (StoreProof.shipped_enter_returned _ T.lstore packet time n.id y) y
  have put : ∀ {m m' : StoreSpec.Map Entry} {k d t u}, (StoreSpec.enter m k d t).map (fun m => ((), m)) = .ok (u, m') →
      m k = none ∧ ∀ p, m' p = if p = k then some ⟨d, t, 0, false⟩ else m p := fun {m m' k d t u} h => by
    unfold StoreSpec.enter at h
    cases e : m k <;> rw [e] at h <;> cases h
    exact ⟨rfl, fun p => rfl⟩
  have ⟨gone, x⟩ := put one
  have ⟨gone', y⟩ := put two
  have M := T.moved packet.id.val
  have lengths := SwitchArm.enter_saved T.store ‹scalar.residency.enter _ g.packets _ _ = _›
  have lengths' := SwitchArm.enter_saved T.lstore ‹scalar.residency.enter _ l.packets _ _ = _›
  refine ⟨T.restore' inv inv' (fun q H M => ?_) (fun q => by rw [lengths']; exact T.bare q) (fun q z h => ?_)
    (.at' (fun ⟨_, _, h, _⟩ => by cases h.symm.trans gone') fun q h => (y q).trans (ite_eq_right h)) (fun q h => ?_) (fun q h => ?_), ?_, .inr fun x₀ was => ?_⟩
  · rw [x, y, lengths]
    by_cases h : q = packet.id.val
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [show packets g _ = _ from gone, show packets l _ = _ from gone'] at M
      exact new_cell M
    · rw [ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩
  · rw [y] at h
    split at h
    · subst q; cases h; exact .inr ⟨gone, gone', fun at' => plain.resolve_left (by rw [at']; nofun)⟩
    · exact .inl ⟨z, h, rfl, rfl, id⟩
  · rw [x] at h; split at h <;> first | exact h | cases h
  · rw [y] at h; split at h <;> first | exact h | cases h
  · unfold New; rw [x, y, ite_eq_left rfl, ite_eq_left rfl]
    exact (new_cell (owned := True) (st := False) (en := False) (s₀ := saved ps packet.id.val) (b₀ := none) (a₀ := none)
      ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun h => (h trivial).elim, nofun⟩).1
  · by_cases mine : A packet.id.val
    · exact ⟨(M.mine mine x₀ was).elim id fun ⟨_, some', _⟩ => (by cases gone.symm.trans some'), .inl mine⟩
    · exact (M.other mine x₀ was).elim (fun h => ⟨h.2.1, .inr ⟨x₀, was, h.2.2⟩⟩) fun ⟨_, some', _⟩ => (by cases gone.symm.trans some')

/-- No packet waits at the switch of a host. -/
theorem Twin.free (T : Twin n A o g l) (kind : n.kind = .Host) (p : Nat) : p ∉ queued l := by
  have := T.role
  simp only [Role, kind] at this
  simp [queued, T.switches.same.mpr this.1]

/-- Both engines drop or deliver a packet that arrived and does not wait here. -/
theorem terminal_shed {p : event.PayloadId} (T : Twin n A o g l) (mine : A p.val) (out : p.val ∉ waiting l) (out' : n.kind = .Host ∨ p.val ∉ queued l) :
    Agree (Step fun _ _ x y => Shed n A o p.val x y ∧ x.spray = g.spray ∧ y.spray = l.spray) (scalar.TransitionState.mark_terminal g p) (scalar.TransitionState.mark_terminal l p) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  unfold scalar.TransitionState.mark_terminal at x y
  obtain ⟨⟨_, ps⟩, i, e⟩ := bound x; cases same e
  obtain ⟨⟨_, ps'⟩, j, e⟩ := bound y; cases same e
  obtain ⟨inv, _, _, one⟩ := stepped (StoreProof.shipped_terminal _ T.store n.id p false) i
  obtain ⟨inv', _, _, two⟩ := stepped (StoreProof.shipped_terminal _ T.lstore n.id p true) j
  have gone : ∀ {m m' : StoreSpec.Map Entry} {k alone u}, (StoreSpec.drop m k alone).map (fun m => ((), m)) = .ok (u, m') →
      ∃ e, m k = some e ∧ ∀ p, m' p = if p = k then
        (if e.resident.drop.released alone then none else some { e with resident := e.resident.drop }) else m p := fun {m m' k alone u} h => by
    unfold StoreSpec.drop at h
    cases e : m k <;> rw [e] at h <;> cases h
    refine ⟨_, rfl, fun p => ?_⟩
    unfold StoreSpec.settle
    by_cases at' : p = k <;> split <;> simp_all [StoreSpec.Map.erase, StoreSpec.Map.put]
  obtain ⟨a, hereG, x⟩ := gone one
  obtain ⟨b, hereL, y⟩ := gone two
  have lengths := SwitchArm.terminal_saved T.store i
  have lengths' := SwitchArm.terminal_saved T.lstore j
  refine ⟨T.shed inv inv' (fun q H M => ?_) (fun q => ?_) (.at' hereL (fun z h => ?_) fun q h => (y q).trans (ite_eq_right h)) (.at' (fun h => out'.elim (fun kind => T.free kind _ h.1) (· h.1)) fun q h => (y q).trans (ite_eq_right h))
    (fun q h => (x q).trans (ite_eq_right h)) (fun q h => (y q).trans (ite_eq_right h)) (.inl mine), rfl, rfl⟩
  rotate_left
  · by_cases h : specOf storeView ps' q = none
    · exact saved_none (Option.map_eq_none_iff.mp h)
    · rw [lengths' q fun n => h (by unfold specOf; rw [n]; rfl)]; exact T.bare q
  · rw [y, ite_eq_left rfl] at h; split at h <;> cases h; exact ⟨rfl, id⟩
  by_cases h : q = p.val
  · subst h
    have kept := lengths p.val
    have kept' : specOf storeView ps p.val ≠ none → saved ps p.val = saved g.packets p.val := fun here => kept fun n => here (by unfold specOf; rw [n]; rfl)
    rw [x, y] at *
    rw [ite_eq_left rfl] at kept'
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [show packets g p.val = _ from hereG, show packets l p.val = _ from hereL] at M
    have zero := M.idle mine b rfl
    exact drop_cell M mine out (by unfold QueueSpec.Resident.released QueueSpec.Resident.drop; split <;> simp_all) (by simp [QueueSpec.Resident.released, QueueSpec.Resident.drop, zero]) kept'
  · -- The entry of another packet stays, and so does its saved length.
    have still : saved ps q = saved g.packets q := by
      by_cases here : specOf storeView ps q = none
      · rw [saved_none (Option.map_eq_none_iff.mp here), saved_none (Option.map_eq_none_iff.mp ((((x q).trans (ite_eq_right h)).symm.trans here)))]
      · exact lengths q fun n => here (by unfold specOf; rw [n]; rfl)
    rw [still, x, y, ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩

/-- A packet that has no choice, for example a pause. -/
theorem terminal_bare {p : event.PayloadId} {s} (T : Twin n A o g l) (mine : A p.val) (out : p.val ∉ waiting l) (out' : n.kind = .Host ∨ p.val ∉ queued l) (bare : picked s p.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.mark_terminal g p) (scalar.TransitionState.mark_terminal l p) := by
  subst now
  intro a b x y v w i j
  obtain ⟨S, e, f⟩ := terminal_shed T mine out out' a b x y v w i j
  exact S.bare (e ▸ bare) (by rw [f]; exact (T.sprays.same _).missing bare)

theorem terminal_agree {S : Bool} {p : event.PayloadId} (T : Twin n A o g l) (mine : A p.val) (out : p.val ∉ waiting l) (out' : n.kind = .Host ∨ p.val ∉ queued l) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.mark_terminal_mode S g p) (scalar.TransitionState.mark_terminal_mode S l p) := by
  unfold scalar.TransitionState.mark_terminal_mode
  refine Agree.call (terminal_shed T mine out out') ?_
  rintro ⟨r, x⟩ ⟨r', y⟩ both ⟨_, _⟩ ⟨_, _⟩ one two _ _ rfl rfl
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one
  | Ok _ =>
  cases r' with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at two
  | Ok _ =>
  have ⟨D, _⟩ := both _ _ rfl rfl
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at one two
  obtain ⟨_, s, rfl, t⟩ := settle_tidy D.store D.choices D.rest (on.trans D.on.symm) one
  obtain ⟨_, s', rfl, t'⟩ := settle_tidy D.lstore D.lchoices D.lrest (on.trans D.lon.symm) two
  exact D.goes _ _ t t'

/-- No packet waits at the host of a switch. -/
theorem Twin.quiet (T : Twin n A o g l) (kind : n.kind = .Switch) (p : Nat) : p ∉ waiting l := by
  have := T.role
  simp only [Role, kind] at this
  simp [waiting, T.hosts.same.mpr this]

@[agree] theorem dropped_agree {S : Bool} {p : event.PayloadId} (T : Twin n A o g l) (mine : A p.val) (kind : n.kind = .Switch) (out : p.val ∉ queued l) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.mark_terminal_mode S g p) (scalar.TransitionState.mark_terminal_mode S l p) :=
  terminal_agree T mine (T.quiet kind _) (.inr out) on

@[agree] theorem dropped_bare {p : event.PayloadId} {s} (T : Twin n A o g l) (mine : A p.val) (kind : n.kind = .Switch) {w} (still : queued l = w) (out : p.val ∉ w) (bare : picked s p.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.mark_terminal g p) (scalar.TransitionState.mark_terminal l p) :=
  terminal_bare T mine (T.quiet kind _) (.inr (still ▸ out)) bare now

/-- A host has no switch, so no packet waits at one. -/
theorem host_terminal_bare {p : event.PayloadId} {s} (T : Twin n A o g l) (mine : A p.val) (out : p.val ∉ waiting l) (host : n.kind = .Host) (bare : picked s p.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.mark_terminal g p) (scalar.TransitionState.mark_terminal l p) :=
  terminal_bare T mine out (.inl host) bare now

theorem host_terminal_agree {S : Bool} {p : event.PayloadId} (T : Twin n A o g l) (mine : A p.val) (out : p.val ∉ waiting l) (host : n.kind = .Host) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.TransitionState.mark_terminal_mode S g p) (scalar.TransitionState.mark_terminal_mode S l p) :=
  terminal_agree T mine out (.inl host) on

/-- `record::decided` marks the packet that arrived and writes the same record. The queues stay. -/
@[agree] theorem decided_agree {at' : event.NodeId} {parent : event.Event} {p : Packet} {kept mark : Bool} (T : Twin n A o g l) (mine : A parent.payload.val) (named : p.id = parent.payload) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ y.switch_states = l.switch_states) (scalar.record.decided sink g at' parent p kept mark) (scalar.record.decided sink l at' parent p kept mark) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have books := T.books.wrote (.arrived (.refl _)) (Completion.decided_wrote x) (Completion.decided_wrote y)
  obtain ⟨ps, ⟨_, _, _, _, _, _, rfl⟩, inv, one, lengths⟩ := SwitchArrive.decided T.store x
  obtain ⟨ps', ⟨_, _, _, _, _, _, rfl⟩, inv', two, lengths'⟩ := SwitchArrive.decided T.lstore y
  have before : ∀ (t : StoreSpec.Map Entry) q, SwitchReady.marking t parent.payload.val mark q = none → t q = none := fun t q h => by
    unfold SwitchReady.marking at h; split at h
    · exact Option.map_eq_none_iff.mp h
    · exact h
  have marked : (if mark then { p with ecn_marked := true } else p).id = parent.payload := by split <;> exact named
  have S := T.restore' inv inv' (bare := fun q => by rw [lengths']; exact T.bare q) (comes := fun q z h => by
      rw [two] at h
      unfold SwitchReady.marking at h
      split at h
      · obtain ⟨y, was, rfl⟩ := Option.map_eq_some_iff.mp h; exact .inl ⟨y, was, rfl, rfl, id⟩
      · exact .inl ⟨z, h, rfl, rfl, id⟩) (calm := fun q _ idle => .inr (by
      obtain ⟨y, h, zero⟩ := idle
      rw [two]; unfold SwitchReady.marking
      split
      · rw [h]; exact ⟨_, rfl, zero⟩
      · exact ⟨y, h, zero⟩)) (stay := fun q h => by rw [one] at h; exact before _ _ h) (stay' := fun q h => by rw [two] at h; exact before _ _ h) (cell := fun q H M => by
    rw [one, two, lengths]
    unfold SwitchReady.marking
    by_cases h : q = parent.payload.val
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact mark_cell H M mine mark
    · rw [ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩)
  exact ⟨{ S with books := books (.inl (by simpa only [Change.packet, marked] using mine)) fun q h => before _ _ ((congrFun two q).symm.trans h) }, rfl⟩

end LocalProof
