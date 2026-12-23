import Proof.Local.Part
import Proof.PacketStore.Shipped2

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

/-! ## The host -/

/-- Both stores lend the host of `n`, and take back what is stored. -/
def Seat (n : Node) (g l : scalar.HostStore)
    (x y : Option (image.HostState × stage_index.HostStageSlot) × (Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore)) : Prop :=
  ∀ s i s' i', x.1 = some (s, i) → y.1 = some (s', i') →
    HostArm.Entered g (home n) s i x.2 ∧ HostArm.Entered l 0#usize s' i' y.2

@[agree] theorem host_agree {hs hs' : scalar.HostStore} : Agree (Seat n hs hs')
    (scalar.HostStore.entry_mut hs (home n)) (scalar.HostStore.entry_mut hs' 0#usize) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ _ _ rfl rfl; exact ⟨HostArm.entered x, HostArm.entered y⟩

theorem hosts_entered {x : State} {k : Usize} {s i back} (E : HostArm.Entered x.hosts k s i back) : hosts x k.val = some (s, i) := by
  simp [hosts, E.state, E.index]

theorem hosts_stored {x : State} {k : Usize} {s i back} (E : HostArm.Entered x.hosts k s i back) (s' i') (j : Nat) :
    hosts { x with hosts := back (some (s', i')) } j = if j = k.val then some (s', i') else hosts x j := by
  have a := (List.getElem?_eq_some_iff.mp E.state).1
  have b := (List.getElem?_eq_some_iff.mp E.index).1
  by_cases h : j = k.val
  · subst h; simp [hosts, E.stored, E.indexed, a, b]
  · simp [hosts, E.stored, E.indexed, h, Ne.symm h]

/-- Both engines lend the same host. -/
theorem Twin.seat {s i s' i' b b'} (T : Twin n A o g l) (E : Seat n g.hosts l.hosts (some (s, i), b) (some (s', i'), b')) :
    s = s' ∧ i = i' ∧ waiting l = s'.queue.contents.map (·.val) := by
  obtain ⟨E, F⟩ := E _ _ _ _ rfl rfl
  have here := hosts_entered F
  cases (T.hosts _ here).symm.trans (hosts_entered E)
  exact ⟨rfl, rfl, by unfold waiting; rw [show hosts l 0 = _ from here]; rfl⟩

/-- **Both engines store the same host.** The packets that now wait there did so before, or they are
    not being transmitted and their source times agree. -/
theorem Twin.host {s i b b'} (T : Twin n A o g l) (E : Seat n g.hosts l.hosts (some (s, i), b) (some (s, i), b')) (v : image.HostState)
    (j : stage_index.HostStageSlot) (queue : ∀ p ∈ v.queue.contents, p.val ∈ waiting l ∨ Held True (packets g p.val) (packets l p.val)) :
    Twin n A o { g with hosts := b (some (v, j)) } { l with hosts := b' (some (v, j)) } := by
  obtain ⟨E, F⟩ := E _ _ _ _ rfl rfl
  have putG := hosts_stored E v j
  have putL := hosts_stored F v j
  have now : hosts { l with hosts := b' (some (v, j)) } 0 = some (v, j) := (putL 0).trans (ite_eq_left rfl)
  have was : hosts l 0 = some (s, i) := hosts_entered F
  exact { T with
    hosts := fun _ h => by cases now.symm.trans h; exact (putG _).trans (ite_eq_left rfl)
    held := fun p => ⟨(T.held p).copy, fun h => by
      simp only [waiting, now, Option.elim_some, List.mem_map] at h
      obtain ⟨q, mem, rfl⟩ := h
      exact (queue q mem).elim (T.held _).waits fun H => H.waits trivial⟩
    otherHosts := ⟨fun k away => (putG k).trans ((ite_eq_right (away.resolve_right fun none => by
      cases (T.otherHosts.absent none).symm.trans was)).trans (T.otherHosts.other k away)),
      fun none => by cases (T.otherHosts.absent none).symm.trans was⟩ }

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

/-- Both engines end one transmission of a packet. -/
theorem less_cell {owned w : Prop} {a₀ b₀ : Option Entry} {x y : Entry} (H : Held w (some x) (some y)) (M : Moved owned a₀ b₀ (some x) (some y))
    (busy : 0 < x.resident.transmitters) (busy' : 0 < y.resident.transmitters) :
    Held w (less false x) (less true y) ∧ Moved owned a₀ b₀ (less false x) (less true y) := by
  obtain ⟨_, eq, C⟩ := H.copy y rfl
  cases eq
  have count := M.count
  have fewer := C.fewer
  have idle : w → False := fun h => by have := (H.waits h _ _ rfl rfl).1; omega
  simp only [sent, Option.elim_some] at count
  have gone : sent (less false x) = x.resident.transmitters - 1 := by unfold less; split <;> simp [sent, *]
  have gone' : sent (less true y) = y.resident.transmitters - 1 := by unfold less; split <;> simp [sent, *]
  refine ⟨⟨fun z h => ?_, fun h => (idle h).elim⟩, by rw [gone, gone']; simp only [sent]; omega, fun h x₀ e => ?_, fun h x₀ e => ?_⟩
  · unfold less at h; split at h
    · cases h
    · cases h
      refine ⟨_, ite_eq_right fun h => ?_, C.near, by simp only; omega, fun z => ?_⟩ <;> simp at * <;> omega
  · rcases M.other h x₀ e with ⟨no, _⟩ | ⟨_, eq, d, t, r⟩
    · cases no
    · cases eq; unfold less; split
      · next h => exact .inl ⟨rfl, r ▸ by simpa using h.2⟩
      · exact .inr ⟨_, rfl, d, t, r⟩
  · rcases M.mine h x₀ e with no | ⟨_, eq, near⟩
    · cases no
    · cases eq; unfold less; split
      · exact .inl rfl
      · exact .inr ⟨_, rfl, near⟩

/-- `finish_transmission` returns the packet, and the serial copy may have a congestion bit more. -/
@[agree] theorem finish_agree {at' : event.NodeId} {p : event.PayloadId} (T : Twin n A o g l) :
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
      exact less_cell H M busy busy'
    · rw [ite_eq_right h, ite_eq_right h]; exact ⟨H, M⟩


@[agree] theorem finish_mode_agree {at' : event.NodeId} {p : event.PayloadId} (T : Twin n A o g l) :
    Agree (Step fun a b x y => Near a b ∧ Twin n A o x y)
      (scalar.TransitionState.finish_transmission_mode false g at' p) (scalar.TransitionState.finish_transmission_mode false l at' p) := by
  unfold scalar.TransitionState.finish_transmission_mode; walk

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
