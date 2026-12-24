import Proof.Local.Part
import Proof.PacketStore.Shipped2
import Proof.Dispatch.HostTable

/-! # Reads and writes of the two states

One lemma for each way in which a handler reads or writes the part of the state that differs between
the serial engine and a worker: the slot, the host, the packet store and the records. All handlers
share them. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)
open StoreProof (StoreInv payloadOf storeView specOf Refines)

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State}

/-- A row pushed to a table that is outside the relation. -/
@[agree] theorem push_agree {α : Type} {v w : alloc.vec.Vec α} {a b : α} : Agree (fun _ _ => True) (alloc.vec.Vec.push v a) (alloc.vec.Vec.push w b) :=
  fun _ _ _ _ => trivial

/-! ## The slot -/

@[agree] theorem slot_agree (T : Twin n A o g l) : Agree (Both fun a b => a = home n ∧ b = 0#usize)
    (scalar.TransitionState.local_state_slot g n) (scalar.TransitionState.local_state_slot l n) := fun a b x y => by
  unfold scalar.TransitionState.local_state_slot at x y
  rw [T.whole] at x
  rw [T.mine, local_slot_self] at y
  cases same y
  simp only [scalar.state_slot, lift, bind_ok] at x
  cases same x
  intro _ _ i j; cases i; cases j; exact ⟨rfl, rfl⟩

/-! ## Tables -/

section tables
variable {σ α : Type} {look : σ → Nat → Option α} {g₀ l₀ g₁ l₁ g₂ l₂ : σ}

/-- A write at the slot of `n` keeps a table. -/
theorem Table.put {a b : α} (T : Table n look g₀ l₀ g₁ l₁) (was : look l₁ 0 = some a)
    (putG : ∀ j, look g₂ j = if j = (home n).val then some b else look g₁ j) (putL : look l₂ 0 = some b) :
    Table n look g₀ l₀ g₂ l₂ where
  mine _ h := by cases putL.symm.trans h; exact (putG _).trans (ite_eq_left rfl)
  other i away := (putG i).trans ((ite_eq_right (away.resolve_right fun none => by
    cases (T.same.mpr none).symm.trans was)).trans (T.other i away))
  same := .intro (fun none => by cases none.symm.trans putL) fun none => by cases (T.same.mpr none).symm.trans was

abbrev one {α : Type} := core.slice.index.SliceIndexUsizeSlice α

theorem vec_get {v : alloc.vec.Vec α} {i : Usize} {c : α} (h : alloc.vec.Vec.index one v i = ok c) : v.val[i.val]? = some c := by
  change alloc.vec.Vec.index_usize v i = _ at h
  unfold alloc.vec.Vec.index_usize at h
  cases e : v.val[i.val]? <;> simp_all

/-- Both engines read the same entry of a table. -/
@[agree] theorem index_agree {v v' : alloc.vec.Vec α} (M : Mine n vec v v') :
    Agree (fun a b => a = b ∧ vec v' 0 = some b) (alloc.vec.Vec.index one v (home n)) (alloc.vec.Vec.index one v' 0#usize) := fun _ _ x y =>
  ⟨Option.some.inj ((vec_get x).symm.trans (M _ (vec_get y))), vec_get y⟩

end tables

/-! ## The host -/

abbrev Lent := Option Host × (Option Host → scalar.HostStore)

/-- Storing the host that was read changes nothing. -/
theorem entry_same {hs : scalar.HostStore} {k : Usize} {s i b} (run : scalar.HostStore.entry_mut hs k = ok (some (s, i), b)) : b (some (s, i)) = hs := by
  cases table : tableOf hs with
  | some t => exact (table_entry table run).2.2.1
  | none =>
    cases hs <;> simp only [tableOf, reduceCtorEq] at table <;> simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    · cases same run
    all_goals
      split at run <;> cases same run
      rfl

/-- Both stores lend the same host, and take back what is stored. Or a store has no host there. -/
inductive Seat (n : Node) (g l : scalar.HostStore) : Lent → Lent → Prop
  | host {s i b b'} : HostArm.Entered g (home n) s i b → HostArm.Entered l 0#usize s i b' → b (some (s, i)) = g → b' (some (s, i)) = l → Seat n g l (some (s, i), b) (some (s, i), b')
  | left {b y} : Seat n g l (none, b) y
  | right {b x} : Seat n g l x (none, b)

theorem seat_entered {h : scalar.HostStore} {k : Usize} {s i back} (E : HostArm.Entered h k s i back) : seats h k.val = some (s, i) := by
  simp [seats, E.state, E.index]

theorem seat_stored {h : scalar.HostStore} {k : Usize} {s i back} (E : HostArm.Entered h k s i back) (s' i') (j : Nat) :
    seats (back (some (s', i'))) j = if j = k.val then some (s', i') else seats h j := by
  have a := (List.getElem?_eq_some_iff.mp E.state).1
  have b := (List.getElem?_eq_some_iff.mp E.index).1
  by_cases h : j = k.val
  · subst h; simp [seats, E.stored, E.indexed, a, b]
  · simp [seats, E.stored, E.indexed, h, Ne.symm h]

@[agree] theorem host_agree {hs hs' : scalar.HostStore} {g₀ l₀} (T : Table n seats g₀ l₀ hs hs') :
    Agree (Seat n hs hs') (scalar.HostStore.entry_mut hs (home n)) (scalar.HostStore.entry_mut hs' 0#usize) := by
  rintro ⟨_ | ⟨s, i⟩, b⟩ ⟨_ | ⟨s', i'⟩, b'⟩ x y
  · exact .left
  · exact .left
  · exact .right
  · have E := HostArm.entered x
    have F := HostArm.entered y
    cases (T.mine _ (seat_entered F)).symm.trans (seat_entered E)
    exact .host E F (entry_same x) (entry_same y)

theorem waiting_entered {s i b} (F : HostArm.Entered l.hosts 0#usize s i b) : waiting l = s.queue.contents.map (·.val) := by
  unfold waiting; rw [show seats l.hosts 0 = _ from seat_entered F]; rfl

variable {s v : image.HostState} {i j : stage_index.HostStageSlot} {b b' : Option Host → scalar.HostStore}

/-- A stored host leaves the Swift tables as they are. -/
theorem swifts_stored {h : scalar.HostStore} {k : Usize} {s i back} (E : HostArm.Entered h k s i back) (s' i') :
    swifts (back (some (s', i'))) = swifts h := by
  have same : HostArm.swiftTables (back (some (s', i'))) = HostArm.swiftTables h := congrArg Prod.snd (E.formed s' i')
  unfold swifts; rw [same]

/-- **Both engines store the same host.** The packets that now wait there did so before, or both engines
    have them. The index finds the same flows. The rows of mechanisms are outside the relation. -/
@[write] theorem Twin.host {r r'} (T : Twin n A o g l) (E : HostArm.Entered g.hosts (home n) s i b) (F : HostArm.Entered l.hosts 0#usize s i b')
    (keep : j.index.generators_by_flow = i.index.generators_by_flow) (queue : ∀ p ∈ v.queue.contents, p ∈ s.queue.contents ∨ Held True (packets g p.val) (packets l p.val)) :
    Twin n A o { g with hosts := b (some (v, j)), mechanism_transitions := r } { l with hosts := b' (some (v, j)), mechanism_transitions := r' } :=
  have now := (seat_stored F v j 0).trans (ite_eq_left rfl)
  { T with
    hosts := T.hosts.put (seat_entered F) (seat_stored E v j) now
    finds := fun _ _ h f p => by cases now.symm.trans h; rw [keep]; exact T.finds s i (seat_entered F) f p
    level := by
      have fits := (List.getElem?_eq_some_iff.mp F.state).1
      unfold Level; rw [now, F.stored]
      simpa using List.getElem?_set_self fits
    scales := fun host => by rw [swifts_stored E, swifts_stored F]; exact T.scales host
    scaled := (swifts_stored E v j).trans T.scaled
    held := fun p => ⟨(T.held p).copy, fun h => by
      simp only [waiting, now, Option.elim_some, List.mem_map] at h
      obtain ⟨q, mem, rfl⟩ := h
      exact (queue q mem).elim (fun h => (T.held _).waits (waiting_entered F ▸ List.mem_map_of_mem h)) fun H => H.waits trivial⟩ }

/-- The same for a write that keeps the queue. -/
@[write] theorem Twin.host' {r r'} (T : Twin n A o g l) (E : HostArm.Entered g.hosts (home n) s i b) (F : HostArm.Entered l.hosts 0#usize s i b')
    (keep : j.index.generators_by_flow = i.index.generators_by_flow) (queue : v.queue = s.queue) :
    Twin n A o { g with hosts := b (some (v, j)), mechanism_transitions := r } { l with hosts := b' (some (v, j)), mechanism_transitions := r' } :=
  T.host E F keep fun _ mem => .inl (queue ▸ mem)

/-! ## The packet store -/

/-- A call on the store that returned took the step of its specification. -/
theorem stepped {t t' : packet_store.PacketStore scalar.ResidentPacket} {at' p α β} {out : α → β} {spec run b}
    (h : Refines storeView (StoreInv payloadOf) at' p t out spec run) (eq : run = ok (.Ok b, t')) :
    StoreInv payloadOf t' ∧ ∃ a, b = out a ∧ spec = .ok (a, specOf storeView t') := by
  cases spec with
  | error e => obtain ⟨_, ran, _⟩ := h; cases same (eq.symm.trans ran)
  | ok v => obtain ⟨_, ran, inv, view⟩ := h; cases same (eq.symm.trans ran); exact ⟨inv, _, rfl, view ▸ rfl⟩

/-- Both engines change their stores, and each packet stays related. -/
theorem Twin.restore {ps ps'} (T : Twin n A o g l) (inv : StoreInv payloadOf ps) (inv' : StoreInv payloadOf ps')
    (cell : ∀ p, Held (p ∈ waiting l) (packets g p) (packets l p) → Moved (A p) (packets o.1 p) (packets o.2 p) (packets g p) (packets l p) →
      Held (p ∈ waiting l) (specOf storeView ps p) (specOf storeView ps' p) ∧
      Moved (A p) (packets o.1 p) (packets o.2 p) (specOf storeView ps p) (specOf storeView ps' p)) :
    Twin n A o { g with packets := ps } { l with packets := ps' } :=
  { T with store := inv, lstore := inv', held := fun p => (cell p (T.held p) (T.moved p)).1, moved := fun p => (cell p (T.held p) (T.moved p)).2 }

/-- A read of a packet returns the descriptor of its entry. -/
theorem read {t : packet_store.PacketStore scalar.ResidentPacket} {p : event.PayloadId} {d} (inv : StoreInv payloadOf t)
    (run : scalar.resident_packet t p = ok (.Ok d)) : ∃ e, specOf storeView t p.val = some e ∧ d = e.descriptor := by
  unfold scalar.resident_packet at run
  rw [show packet_store.PacketStore.get _ _ t p = ok (storeView t p.val) from
    (StoreProof.store_get _ _ payloadOf StoreProof.reads t inv p).trans (by rw [StoreProof.storeView_eq])] at run
  unfold specOf
  cases h : storeView t p.val <;> rw [h] at run <;>
    simp [core.option.Option.map, core.option.Option.ok_or,
      scalar.resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once] at run
  · exact ⟨_, rfl, run.symm⟩

/-- Both engines read the same packet, up to a congestion bit that only the serial copy has. -/
@[agree] theorem read_near {p : event.PayloadId} {t t'} (T : Twin n A o g l) (h : g.packets = t) (h' : l.packets = t') :
    Agree (Both Near) (scalar.resident_packet t p) (scalar.resident_packet t' p) := by
  subst h h'
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  cases x.symm.trans h; exact C.near

/-- They read exactly the same packet, if it waits at the host. -/
@[agree] theorem read_waiting {p : event.PayloadId} {t t'} (T : Twin n A o g l) (h : g.packets = t) (h' : l.packets = t')
    (F : HostArm.Entered l.hosts 0#usize s i b) (waits : p ∈ s.queue.contents) :
    Agree (Both Eq) (scalar.resident_packet t p) (scalar.resident_packet t' p) := by
  subst h h'
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  obtain ⟨_, _, _, e, idle, _⟩ := (T.held p.val).waits (waiting_entered F ▸ List.mem_map_of_mem waits)
  cases x.symm.trans h; cases y.symm.trans e; exact (C.exact idle).1

/-- They read exactly the same packet, if it arrived. -/
@[agree] theorem read_arrived {p : event.PayloadId} {t t'} (T : Twin n A o g l) (h : g.packets = t) (h' : l.packets = t') (mine : A p.val) :
    Agree (Both fun a b => a = b ∧ A a.id.val) (scalar.resident_packet t p) (scalar.resident_packet t' p) := by
  subst h h'
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  cases x.symm.trans h
  refine ⟨(C.exact ((T.moved p.val).idle mine b y)).1, ?_⟩
  unfold specOf at x
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp x
  exact StoreProof.packet_store_ops.keys _ T.store _ r i ▸ mine

/-- One transmission less. The packet leaves with its last one, if it is terminal or the owner is partitioned. -/
def less (alone : Bool) (e : Entry) : Option Entry :=
  if e.resident.transmitters = 1 ∧ (e.resident.terminal = true ∨ alone = true) then none
  else some { e with resident := { e.resident with transmitters := e.resident.transmitters - 1 } }

theorem finished {m m' : StoreSpec.Map Entry} {k alone d} (h : StoreSpec.finish m k alone = .ok (d, m')) :
    ∃ e, m k = some e ∧ d = e.descriptor ∧ 0 < e.resident.transmitters ∧ ∀ p, m' p = if p = k then less alone e else m p := by
  unfold StoreSpec.finish QueueSpec.Resident.finish at h
  split at h
  · cases h
  rename_i e here
  by_cases idle : e.resident.transmitters = 0
  · simp [idle] at h
  simp only [idle, ite_false] at h
  cases h
  refine ⟨e, here, rfl, Nat.pos_of_ne_zero idle, fun p => ?_⟩
  have one : e.resident.transmitters - 1 = 0 ↔ e.resident.transmitters = 1 := by omega
  by_cases at' : p = k <;> by_cases last : e.resident.transmitters = 1 <;> cases h : e.resident.terminal <;> cases alone <;>
    simp [StoreSpec.settle, QueueSpec.Resident.released, less, StoreSpec.Map.erase, StoreSpec.Map.put, at', one, last, h]

/-- Both engines end one transmission of a packet, which was under way when the call began. -/
theorem less_cell {owned w : Prop} {a₀ b₀ : Option Entry} {x y : Entry} (H : Held w (some x) (some y)) (M : Moved owned a₀ b₀ (some x) (some y)) (was : b₀ = some y)
    (busy : 0 < x.resident.transmitters) (busy' : 0 < y.resident.transmitters) :
    Held w (less false x) (less true y) ∧ Moved owned a₀ b₀ (less false x) (less true y) := by
  obtain ⟨_, eq, C⟩ := H.copy y rfl
  cases eq
  have count := M.count
  have fewer := C.fewer
  have idle : w → False := fun h => by obtain ⟨_, _, _, e, idle, _⟩ := H.waits h; cases e; omega
  simp only [sent, Option.elim_some] at count
  have gone : sent (less false x) = x.resident.transmitters - 1 := by unfold less; split <;> simp [sent, *]
  have gone' : sent (less true y) = y.resident.transmitters - 1 := by unfold less; split <;> simp [sent, *]
  refine ⟨⟨fun z h => ?_, fun h => (idle h).elim⟩, by rw [gone, gone']; simp only [sent]; omega, fun h x₀ e => ?_, fun h => absurd (M.idle h y rfl) (by omega), fun h => absurd (M.idle h y rfl) (by omega),
    fun _ y₀ e zero => by cases was.symm.trans e; omega⟩
  · unfold less at h; split at h
    · cases h
    · cases h
      refine ⟨_, ite_eq_right fun h => ?_, C.near, by simp only; omega, fun z => ?_⟩ <;> simp at * <;> omega
  · rcases M.other h x₀ e with no | ⟨_, eq, d, t, r⟩
    · exact .inl no
    · cases eq; unfold less; split
      · next h => exact .inl ⟨by simp only [sent] at *; omega, r ▸ by simpa using h.2⟩
      · exact .inr ⟨_, rfl, d, t, r⟩

/-- `finish_transmission` returns the packet, and the serial copy may have a congestion bit more. The call
    has not changed the packets before. -/
@[agree] theorem finish_agree {at' : event.NodeId} {p : event.PayloadId} (T : Twin n A o g l) (first : l.packets = o.2.packets) :
    Agree (Step fun a b x y => Near a b ∧ Twin n A o x y)
      (scalar.TransitionState.finish_transmission g at' p) (scalar.TransitionState.finish_transmission l at' p) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  unfold scalar.TransitionState.finish_transmission at x y
  obtain ⟨⟨_, ps⟩, one, x⟩ := bound x; cases same x
  obtain ⟨⟨_, ps'⟩, two, y⟩ := bound y; cases same y
  rw [T.whole] at one; rw [T.mine] at two
  obtain ⟨inv, _, rfl, one⟩ := stepped (StoreProof.shipped_finish _ T.store at' p _) one
  obtain ⟨inv', _, rfl, two⟩ := stepped (StoreProof.shipped_finish _ T.lstore at' p _) two
  obtain ⟨a, hereG, rfl, busy, x⟩ := finished one
  obtain ⟨b, hereL, rfl, busy', y⟩ := finished two
  refine ⟨?_, T.restore inv inv' fun q H M => ?_⟩
  · obtain ⟨_, h, C⟩ := (T.held p.val).copy b hereL
    cases hereG.symm.trans h; exact C.near
  · rw [x, y]
    by_cases h : q = p.val
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [show packets g p.val = _ from hereG, show packets l p.val = _ from hereL] at H M
      exact less_cell H M (by rw [show packets o.2 = packets l by unfold packets; rw [first]]; exact hereL) busy busy'
    · rw [ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩


/-- Both engines drop or deliver a packet that arrived. The serial entry stays while its sender transmits it. -/
theorem drop_cell {owned w : Prop} {a₀ b₀ : Option Entry} {x y : Entry} (M : Moved owned a₀ b₀ (some x) (some y))
    (mine : owned) (out : ¬w) {a b : Option Entry}
    (one : a = none ∧ x.resident.transmitters = 0 ∨ a = some { x with resident := x.resident.drop }) (two : b = none) :
    Held w a b ∧ Moved owned a₀ b₀ a b := by
  subst two
  have idle := M.idle mine y rfl
  have count := M.count
  have gone : sent a = x.resident.transmitters := by
    rcases one with ⟨rfl, h⟩ | rfl
    · exact h.symm
    · rfl
  simp only [sent, Option.elim_some, idle] at count
  refine ⟨⟨nofun, fun h => (out h).elim⟩, by rw [gone]; simpa [sent] using count, fun h => (h mine).elim, fun _ x₀ e => ?_, nofun, fun h => (h mine).elim⟩
  rcases one with ⟨rfl, h⟩ | rfl
  · exact .inl (by simp only [sent, h] at *; omega)
  · rcases M.mine mine x₀ e with no | ⟨_, eq, near⟩
    · exact .inl no
    · cases eq; exact .inr ⟨_, rfl, near⟩

/-- Both engines set the congestion bit of a packet that arrived, or neither does. -/
theorem mark_cell {owned w : Prop} {a₀ b₀ a b : Option Entry} (H : Held w a b) (M : Moved owned a₀ b₀ a b) (mine : owned) (m : Bool) :
    let mark := Option.map fun e : Entry => { e with descriptor := { e.descriptor with ecn_marked := e.descriptor.ecn_marked || m } }
    Held w (mark a) (mark b) ∧ Moved owned a₀ b₀ (mark a) (mark b) := by
  have keep : ∀ (e : Option Entry) (f : Entry → Entry), (∀ e, (f e).resident = e.resident) → sent (e.map f) = sent e := fun e f h => by
    cases e <;> simp [sent, h]
  refine ⟨⟨fun y h => ?_, fun h => ?_⟩, by rw [keep, keep]; exacts [M.count, fun _ => rfl, fun _ => rfl], fun h => (h mine).elim, fun _ x₀ e => ?_, fun _ y h => ?_, fun h => (h mine).elim⟩
  · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, rfl, C⟩ := H.copy y rfl
    obtain ⟨e, d, h⟩ := C.near
    exact ⟨_, rfl, ⟨e || m, by simp [d], fun t => by cases m <;> simp_all⟩, C.fewer, fun z => ⟨by simp [(C.exact z).1], (C.exact z).2⟩⟩
  · obtain ⟨_, _, rfl, rfl, same⟩ := H.waits h; exact ⟨_, _, rfl, rfl, same⟩
  · refine (M.mine mine x₀ e).imp id ?_
    rintro ⟨_, rfl, f, d, h⟩
    exact ⟨_, rfl, f, by simp [d], fun t => by simp [h t]⟩
  · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact M.idle mine y rfl

/-! ## The records -/

theorem Books.wrote {g' l' : State} {r r' : Record} (B : Books o g l) (same : Alike r r') (x : Completion.Wrote [r] g g')
    (y : Completion.Wrote [r'] l l') : Books o g' l' :=
  have ⟨_, _, all, a, b⟩ := B
  ⟨_, _, List.rel_append all (.cons same .nil), a.trans x, b.trans y⟩

/-- `record::departure` writes the same record. -/
@[agree] theorem departure_agree {at' : event.NodeId} {p q : Packet} {key : event.EventKey} (T : Twin n A o g l) (near : Near p q) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.record.departure sink g at' p key) (scalar.record.departure sink l at' q key) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have books := T.books.wrote (.departed near) (Completion.departure_wrote x) (Completion.departure_wrote y)
  obtain ⟨_, _, _, _, rfl⟩ := Completion.departure x
  obtain ⟨_, _, _, _, rfl⟩ := Completion.departure y
  exact { T with books }

end LocalProof
