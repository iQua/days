import Proof.Local.Part
import Proof.PacketStore.Shipped2
import Proof.Dispatch.HostTable

/-! # Reads and writes of the two states

One lemma for each way in which a handler reads or writes the part of the state that differs between
the serial engine and a worker: the slot, the host, the packet store and the records. All handlers
share them. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.Completion (bound same sink choiceOf choiceInst choiceCopy choice_reads)
open DispatchProof.HostArm (sprays)
open StoreProof (StoreInv payloadOf storeView specOf Refines)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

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

/-- Expose the link state while keeping the rest of the host together. -/
theorem host_link (s : image.HostState) : ∃ (base : image.HostState) (pfc : Option image.HostPfcState), s = { base with pfc := pfc } :=
  ⟨s, s.pfc, rfl⟩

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
    (keep : j.index.generators_by_flow = i.index.generators_by_flow) (queue : ∀ p ∈ v.queue.contents, p ∈ s.queue.contents ∨ Held True (saved g.packets p.val) (packets g p.val) (packets l p.val)) :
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
    tables := ⟨(congrArg Prod.snd (E.formed v j)).trans T.tables.1, (congrArg Prod.snd (F.formed v j)).trans T.tables.2⟩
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

/-! A packet that leaves the table takes its path choice with it. -/

/-- `s` is the sprayer `x` without the choices of the packets that the table `a` does not have. -/
structure Tidy (x s : Sprayer) (a : Nat → Option Entry) (mode : scalar.ObservationMode) : Prop where
  flows : s.map (·.flows) = x.map (·.flows)
  store : ∀ r, s = some r → StoreInv choiceOf r.packets
  keeps : ∀ p, picked s p = if a p = none then none else picked x p
  recorded : ∀ p, Recorded mode x p ↔ Recorded mode s p
  memory : memoryAt s = memoryAt x

theorem archived_at {r : scalar.SprayRuntime} {p : event.PayloadId} :
    Archived (some r) p.val ↔ Completion.newest r.departed.val p ≠ none := by
  constructor
  · rintro ⟨i, same, _, ⟨⟩, present⟩
    obtain rfl := UScalar.eq_of_val_eq same
    exact present
  · exact fun hit => ⟨_, rfl, _, rfl, hit⟩

theorem Tidy.refl {x : Sprayer} {a mode} (store : ∀ r, x = some r → StoreInv choiceOf r.packets) (lack : ∀ p, a p = none → picked x p = none) : Tidy x x a mode :=
  ⟨rfl, store, fun p => by split; exacts [lack p ‹_›, rfl], fun _ => .rfl, rfl⟩

theorem Tidy.on {x s : Sprayer} {a mode} (t : Tidy x s a mode) : s.isSome = x.isSome := by simpa using congrArg Option.isSome t.flows
theorem Tidy.flow {x s : Sprayer} {a mode} (t : Tidy x s a mode) (f) : flowed s f = flowed x f := by
  have := congrArg (Option.map (sprayed · f)) t.flows
  simpa [flowed, Function.comp_def] using this

/-- How a store changed: each entry was there, for a packet that needs a path if it needs one now, or it is new. Then it is no data packet, unless `n` is a host. -/
def Comes (n : Node) (net : image.SimulationImage) (a b b' : Nat → Option Entry) : Prop := ∀ p y, b' p = some y →
  (∃ x, b p = some x ∧ sprays net y.descriptor = sprays net x.descriptor ∧ SwitchArm.ordinaryReply net y.descriptor = SwitchArm.ordinaryReply net x.descriptor ∧
    (y.resident.transmitters = 0 → x.resident.transmitters = 0)) ∨ a p = none ∧ b p = none ∧ (n.kind = .Switch → sprays net y.descriptor = false)

/-- A packet that waits at the switch, and that the worker does not transmit, stays so in the table `b'`. -/
def Calm (A : Owned) (l : State) (b' : Nat → Option Entry) : Prop :=
  ∀ p, p ∈ queued l → Idle l p → A.busy p ∨ ∃ y, b' p = some y ∧ y.resident.transmitters = 0

/-- Both engines change their stores, and each packet stays related. A packet that leaves takes its choice with it. -/
theorem Twin.restore {ps ps' s t} (T : Twin n A o g l) (inv : StoreInv payloadOf ps) (inv' : StoreInv payloadOf ps')
    (cell : ∀ p, Held (p ∈ waiting l) (saved g.packets p) (packets g p) (packets l p) →
        Moved (A p) (A.stamped p) (A.ends p) (saved o.1.packets p) (saved g.packets p) (packets o.1 p) (packets o.2 p) (packets g p) (packets l p) →
      Held (p ∈ waiting l) (saved ps p) (specOf storeView ps p) (specOf storeView ps' p) ∧
      Moved (A p) (A.stamped p) (A.ends p) (saved o.1.packets p) (saved ps p) (packets o.1 p) (packets o.2 p) (specOf storeView ps p) (specOf storeView ps' p))
    (bare : ∀ p, saved ps' p = 0#u32)
    (comes : Comes n o.1.image (packets g) (packets l) (specOf storeView ps')) (calm : Calm A l (specOf storeView ps'))
    (tidy : Tidy g.spray s (specOf storeView ps) g.observation_mode) (tidy' : Tidy l.spray t (specOf storeView ps') l.observation_mode)
    (left : ∀ q, packets l q ≠ none → A q ∨ packets o.2 q ≠ none ∨ specOf storeView ps' q ≠ none) :
    Twin n A o { g with packets := ps, spray := s } { l with packets := ps', spray := t } :=
  have held := fun p => (cell p (T.held p) (T.moved p)).1
  have moved := fun p => (cell p (T.held p) (T.moved p)).2
  have here : ∀ {p}, specOf storeView ps' p ≠ none → specOf storeView ps p ≠ none := fun {p} some' none' => by
    obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨_, e, _⟩ := (held p).copy y h
    cases none'.symm.trans e
  { T with
    store := inv, lstore := inv', held, moved, bare
    books := have ⟨es, fs, all, a, b, known⟩ := T.books; ⟨es, fs, all, a, b, fun f mem => (known f mem).elim .inl fun h => h.elim (.inr ∘ .inl) (left _)⟩
    rests := fun p mem => (T.rests p mem).elim .inl (calm p mem)
    prior := fun p old => by
      unfold Earlier at old
      rw [tidy'.keeps, tidy.keeps] at old
      by_cases localGone : specOf storeView ps' p = none
      · exact (old.1 (ite_eq_left localGone)).elim
      rw [ite_eq_right localGone, ite_eq_right (here localGone)] at old
      exact T.prior p old
    sprays := {
      memory := by
        unfold OwnMemory
        rw [tidy.memory, tidy'.memory]
        exact T.sprays.memory
      archive := fun p old => by
        apply (tidy.recorded p).mp
        rcases (tidy'.recorded p).mpr (.inl old) with past | ⟨mode, has⟩
        · exact T.sprays.archive p past
        · refine .inr ⟨T.mode.symm.trans mode, fun gone => has ?_⟩
          exact (T.sprays.same p).missing gone
      both := tidy'.on.trans (T.sprays.both.trans tidy.on.symm), store := tidy.store, lstore := tidy'.store
      lack := fun p gone => (tidy.keeps p).trans (ite_eq_left gone)
      same := fun p => by
        rw [tidy'.keeps p]
        split
        · next gone => exact .inl (ite_eq_left gone).symm
        next some' =>
        rw [tidy.keeps p, ite_eq_right (here some')]
        obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.mp some'
        rcases comes p y h with ⟨z, was, _, _, still⟩ | ⟨gone, empty, _⟩
        · refine (T.sprays.same p).kept (by rw [was]; nofun) some' (fun active idle => active ?_)
          change sent (specOf storeView ps' p) = 0 at idle
          rw [h] at idle
          rw [was]
          exact still idle
        · exact .inl (by rw [ite_eq_right some', (T.sprays.same p).absent empty, T.sprays.lack p gone])
      flows := fun f mine => by rw [tidy'.flow, tidy.flow]; exact T.sprays.flows f mine }
    steered := {
      on := tidy.on.trans T.steered.on
      kept := fun p x₀ was => by
        rw [tidy.keeps p]
        split
        · rename_i gone
          have M := moved p
          left
          by_cases mine : A p
          · exact ⟨(M.mine mine x₀ was).elim id fun ⟨_, some', _⟩ => (by cases gone.symm.trans some'), .inl mine⟩
          · exact (M.other mine x₀ was).elim (fun h => ⟨h.2.1, .inr ⟨x₀, was, h.2.2⟩⟩) fun ⟨_, some', _⟩ => (by cases gone.symm.trans some')
        · exact T.steered.kept p x₀ was
      outside := fun i h => (congrFun tidy.memory i).trans (T.steered.outside i h)
      others := fun f fit away => (tidy.flow f).trans (T.steered.others f fit away)
      recorded := fun p h => by
        have before := T.steered.recorded p h
        rw [← T.still.2] at before ⊢
        exact (tidy.recorded p).mp before
      ready := fun ready p y some' read need missed old => by
        rcases comes p y some' with ⟨x, was, eq, _⟩ | ⟨_, none', plain⟩
        · rw [eq] at need
          change picked s p = none at missed
          rw [tidy.keeps p, ite_eq_right (here fun none' => by cases some'.symm.trans none')] at missed
          rcases (tidy.recorded p).mpr (.inl old) with past | ⟨_, pick⟩
          · exact T.steered.ready ready p x was read need missed past
          · exact pick missed
        · rcases read with at' | ⟨other, _, y₀, was, idle⟩
          · exact absurd need (by simp [plain at'])
          · obtain ⟨_, some', _⟩ := (T.moved p).stays other y₀ was idle; cases none'.symm.trans some'
      routed := fun ready p y some' read => by
        rcases comes p y some' with ⟨x, was, eq, ordinary, _⟩ | ⟨_, none', plain⟩
        · have := T.steered.routed ready p x was read
          unfold Decided at this ⊢
          rw [eq, ordinary, tidy.keeps p, ite_eq_right (here fun none' => by cases some'.symm.trans none')]; exact this
        · rcases read with at' | ⟨other, _, y₀, was, idle⟩
          · exact fun on => absurd on (by simp [plain at'])
          · obtain ⟨_, some', _⟩ := (T.moved p).stays other y₀ was idle; cases none'.symm.trans some' } }

/-- The same if no packet leaves. -/
theorem Twin.restore' {ps ps'} (T : Twin n A o g l) (inv : StoreInv payloadOf ps) (inv' : StoreInv payloadOf ps')
    (cell : ∀ p, Held (p ∈ waiting l) (saved g.packets p) (packets g p) (packets l p) →
        Moved (A p) (A.stamped p) (A.ends p) (saved o.1.packets p) (saved g.packets p) (packets o.1 p) (packets o.2 p) (packets g p) (packets l p) →
      Held (p ∈ waiting l) (saved ps p) (specOf storeView ps p) (specOf storeView ps' p) ∧
      Moved (A p) (A.stamped p) (A.ends p) (saved o.1.packets p) (saved ps p) (packets o.1 p) (packets o.2 p) (specOf storeView ps p) (specOf storeView ps' p))
    (bare : ∀ p, saved ps' p = 0#u32)
    (comes : Comes n o.1.image (packets g) (packets l) (specOf storeView ps')) (calm : Calm A l (specOf storeView ps'))
    (stay : ∀ p, specOf storeView ps p = none → packets g p = none) (stay' : ∀ p, specOf storeView ps' p = none → packets l p = none) :
    Twin n A o { g with packets := ps } { l with packets := ps' } :=
  T.restore inv inv' cell bare comes calm (.refl T.sprays.store fun p gone => T.sprays.lack p (stay p gone))
    (.refl T.sprays.lstore fun p gone => (T.sprays.same p).absent (stay' p gone)) fun p here => .inr (.inr fun gone => here (stay' p gone))

/-- Both engines have changed the packet table, and packet `p` may have left it. Its choice is still there. -/
structure Shed (n : Node) (A : Owned) (o : State × State) (p : Nat) (x y : State) : Prop where
  store : StoreInv payloadOf x.packets
  lstore : StoreInv payloadOf y.packets
  choices : ∀ r, x.spray = some r → StoreInv choiceOf r.packets
  lchoices : ∀ r, y.spray = some r → StoreInv choiceOf r.packets
  rest : ∀ q, q ≠ p → packets x q = none → picked x.spray q = none
  lrest : ∀ q, q ≠ p → packets y q = none → picked y.spray q = none
  on : x.spray.isSome = o.1.spray.isSome
  lon : y.spray.isSome = o.1.spray.isSome
  goes : ∀ s t, Tidy x.spray s (packets x) x.observation_mode → Tidy y.spray t (packets y) y.observation_mode → Twin n A o { x with spray := s } { y with spray := t }

/-- `drop_spray_choice` for a packet that has left. -/
theorem drop_tidy {x x' : State} {p : event.PayloadId} (store : ∀ r, x.spray = some r → StoreInv choiceOf r.packets)
    (rest : ∀ q, q ≠ p.val → packets x q = none → picked x.spray q = none) (gone : packets x p.val = none)
    (run : scalar.TransitionState.drop_spray_choice x p = ok x') : ∃ s, x' = { x with spray := s } ∧ Tidy x.spray s (packets x) x.observation_mode := by
  unfold scalar.TransitionState.drop_spray_choice at run
  obtain ⟨full, check, run⟩ := bound run
  cases kind : x.spray with
  | none =>
    simp only [kind] at run; cases same run
    exact ⟨none, by rw [← kind], rfl, nofun, fun q => by simp [picked], fun _ => .rfl, rfl⟩
  | some r =>
  simp only [kind] at run
  obtain ⟨ps, removed, inv, view, _⟩ := StoreProof.store_remove choiceInst choiceCopy choiceOf choice_reads r.packets (store _ kind) p
  rw [removed] at run
  simp only [bind_ok] at run
  have all (list : alloc.vec.Vec spray.SprayPacketChoice)
      (other : ∀ i, i ≠ p → Completion.newest list.val i = Completion.newest r.departed.val i)
      (hit : Completion.newest list.val p ≠ none ↔ Completion.newest r.departed.val p ≠ none ∨
        x.observation_mode = .Full ∧ StoreProof.storeMap choiceOf r.packets p.val ≠ none) :
      Tidy (some r) (some { r with packets := ps, departed := list }) (packets x) x.observation_mode := by
    refine ⟨rfl, fun _ h => by cases h; exact inv, fun q => ?_, fun q => ?_, rfl⟩
    · have rest := rest q
      rw [kind] at rest
      simp only [picked, Option.bind_some, view, StoreSpec.Map.erase] at rest ⊢
      by_cases h : q = p.val
      · subst h; simp [gone]
      · simp only [h, ite_false]
        split
        · exact rest h ‹_›
        · rfl
    · by_cases eq : q = p.val
      · subst q
        simp only [Recorded, archived_at, picked, Option.bind_some, view, StoreSpec.Map.erase, ite_true, ne_eq, not_true_eq_false, and_false, or_false]
        exact hit.symm
      · have same' : Archived (some { r with packets := ps, departed := list }) q ↔ Archived (some r) q := by
          constructor
          · rintro ⟨i, rfl, _, ⟨⟩, held⟩
            exact ⟨i, rfl, r, rfl, (other i (fun e => eq (congrArg UScalar.val e))) ▸ held⟩
          · rintro ⟨i, rfl, _, ⟨⟩, held⟩
            exact ⟨i, rfl, _, rfl, by dsimp only; rw [other i (fun e => eq (congrArg UScalar.val e))]; exact held⟩
        simp only [Recorded, same', picked, Option.bind_some, view, StoreSpec.Map.erase, eq, ite_false]
  have mode : x.observation_mode = .Full ↔ full = true := by
    cases m : x.observation_mode <;> rw [m] at check <;> cases same check <;> simp [scalar.ObservationMode.read_discriminant]
  cases entry : StoreProof.storeMap choiceOf r.packets p.val with
  | none =>
    simp only [entry] at run; cases same run
    exact ⟨_, rfl, all _ (fun _ _ => rfl) (by simp [entry])⟩
  | some found =>
    simp only [entry] at run
    cases full with
    | false =>
      cases same run
      exact ⟨_, rfl, all _ (fun _ _ => rfl) (by simp [mode])⟩
    | true =>
      obtain ⟨list, push, run⟩ := bound run
      cases same run
      have grown : list.val = r.departed.val ++ [{ payload := p, value := found.value }] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · rw [← same push]; simp [List.concat_eq_append]
        · simp at push
      exact ⟨_, rfl, all _ (fun i ne => by rw [grown]; exact Completion.newest_push _ fun e => ne e.symm)
        (by simp [mode, entry, grown, Completion.newest])⟩

/-- What the two functions with the constant SPRAY do after a packet may have left. -/
theorem settle_tidy {S : Bool} {α : Type} {x x' : State} {p : event.PayloadId} {v w : α} (inv : StoreInv payloadOf x.packets)
    (store : ∀ r, x.spray = some r → StoreInv choiceOf r.packets) (rest : ∀ q, q ≠ p.val → packets x q = none → picked x.spray q = none)
    (on : S = x.spray.isSome)
    (run : (if S then do
        let o ← packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets p
        let b := core.option.Option.is_none o
        if b then do
          let z ← scalar.TransitionState.drop_spray_choice x p
          ok (v, z)
        else ok (v, x)
      else ok (v, x)) = ok (w, x')) : w = v ∧ ∃ s, x' = { x with spray := s } ∧ Tidy x.spray s (packets x) x.observation_mode := by
  cases S with
  | false =>
    cases same run
    have none' : x.spray = none := by simpa using on.symm
    exact ⟨rfl, _, rfl, .refl store fun q _ => by simp [picked, none']⟩
  | true =>
    simp only [ite_true] at run
    rw [StoreProof.store_get _ _ payloadOf StoreProof.reads _ inv p, bind_ok] at run
    have look : packets x p.val = none ↔ StoreProof.storeMap payloadOf x.packets p.val = none := by
      simp [packets, specOf, StoreProof.storeView_eq]
    cases here : StoreProof.storeMap payloadOf x.packets p.val with
    | none =>
      simp only [here, core.option.Option.is_none, Option.isNone_none, ite_true] at run
      obtain ⟨z, drop, run⟩ := bound run
      cases same run
      exact ⟨rfl, drop_tidy store rest (look.mpr here) drop⟩
    | some e =>
      simp only [here, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false] at run
      cases same run
      refine ⟨rfl, _, rfl, .refl store fun q gone => ?_⟩
      by_cases h : q = p.val
      · subst h; rw [look, here] at gone; cases gone
      · exact rest q h gone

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

/-- An arrival reads the packet it owns. A service start runs after
    the simultaneous completions and has no earlier copy to read. -/
abbrev Available (A : Nat → Prop) (o : State × State) (p : Nat) : Prop :=
  A p ∨ ¬Earlier o.1.spray o.2.spray p

abbrev CaughtUp (o : State × State) : Prop := ∀ p, ¬Earlier o.1.spray o.2.spray p

theorem Twin.current (T : Twin n A o g l) {p} (due : Available A o p) :
    ¬Earlier g.spray l.spray p := by
  intro old
  rcases due with owned | clean
  · have active := T.sprays.busy old
    cases found : packets l p with
    | none => exact active (by rw [found]; rfl)
    | some y => exact active (by rw [found]; exact (T.moved p).idle owned _ found)
  · exact clean (T.prior p old)

/-- If the call may read the path of packet `d`, its sprayer has a choice for `d`, or `d` needs none. -/
def Asked (n : Node) (A : Nat → Prop) (o : State × State) (x y : Sprayer) (d : Packet) : Prop := Ready n A o → Read n A o d.id.val → Available A o d.id.val → sprays o.1.image d = true → Matching x y d.id.val

theorem Twin.asked {p : Nat} {b : Entry} (T : Twin n A o g l) (y : specOf storeView l.packets p = some b) : b.descriptor.id.val = p ∧ Asked n A o g.spray l.spray b.descriptor := by
  have id : b.descriptor.id.val = p := by
    unfold specOf at y
    obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp y
    exact StoreProof.packet_store_ops.keys _ T.lstore _ r i
  refine ⟨id, fun ready read due sprayed => ?_⟩
  rw [id] at due ⊢
  refine ⟨T.sprays.current (by rw [show packets l p = _ from y]; nofun) (T.current due), ?_⟩
  exact T.steered.ready ready p b y (id ▸ read) sprayed

/-- Both engines read the same packet, up to a congestion bit that only the serial copy has, if no switch cut it. -/
@[agree] theorem read_near {p : event.PayloadId} {t t'} (T : Twin n A o g l) (h : g.packets = t) (h' : l.packets = t') (whole : saved g.packets p.val = 0#u32) :
    Agree (Both fun a b => Near a b ∧ b.id.val = p.val ∧ Asked n A o g.spray l.spray b) (scalar.resident_packet t p) (scalar.resident_packet t' p) := by
  subst h h'
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  cases x.symm.trans h; exact ⟨C.near whole, T.asked y⟩

/-- They read exactly the same packet, if it waits at the host. -/
@[agree] theorem read_waiting {p : event.PayloadId} {t t'} (T : Twin n A o g l) (h : g.packets = t) (h' : l.packets = t')
    (F : HostArm.Entered l.hosts 0#usize s i b) (waits : p ∈ s.queue.contents) :
    Agree (Both fun a b => a = b ∧ b.id.val = p.val ∧ Asked n A o g.spray l.spray b) (scalar.resident_packet t p) (scalar.resident_packet t' p) := by
  subst h h'
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  obtain ⟨_, _, _, e, idle, _⟩ := (T.held p.val).waits (waiting_entered F ▸ List.mem_map_of_mem waits)
  cases x.symm.trans h; cases y.symm.trans e; exact ⟨(C.exact idle).1, T.asked y⟩

/-- The worker's table has the packet `d` as `p`. -/
def Came (l : State) (p : event.PayloadId) (d : Packet) : Prop := ∃ y, packets l p.val = some y ∧ y.descriptor = d

/-- They read exactly the same packet, if it arrived. -/
@[agree] theorem read_arrived {p : event.PayloadId} {t t'} (T : Twin n A o g l) (h : g.packets = t) (h' : l.packets = t') (mine : A p.val) :
    Agree (Both fun a b => a = b ∧ A b.id.val ∧ Came l p b ∧ packets l b.id.val ≠ none ∧ Asked n A o g.spray l.spray b) (scalar.resident_packet t p) (scalar.resident_packet t' p) := by
  subst h h'
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  cases x.symm.trans h
  obtain ⟨id, asked⟩ := T.asked y
  exact ⟨(C.exact ((T.moved p.val).idle mine b y)).1, id ▸ mine, ⟨b, y, rfl⟩, by rw [id, show packets l p.val = _ from y]; nofun, asked⟩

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

open private DispatchProof.SwitchArm.put_finish DispatchProof.SwitchArm.drop_finish from Proof.Dispatch.SavedLength

/-- The end of a transmission at a worker changes the saved length of this packet only. A worker always removes the packet with its last transmission. -/
theorem local_finish_raw {t u : DispatchProof.SwitchArm.PacketTable} {node : event.NodeId} {id : event.PayloadId} {d : Packet} (inv : StoreInv payloadOf t)
    (run : scalar.residency.finish StoreProof.shippedStore t node id true = ok (.Ok d, u)) : DispatchProof.SwitchArm.FinishedAt t u id.val := by
  obtain ⟨back, read, _, write⟩ := StoreProof.packet_store_ops.get_mut t id inv
  dsimp only [StoreProof.shippedStore] at read
  unfold scalar.residency.finish at run
  cases old : storeView t id.val with
  | none => simp [read, old] at run
  | some r =>
    cases sub : U64.checked_sub r.transmitters 1#u64 with
    | none =>
      simp [read, old, sub, lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some z =>
      have key := UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys t inv _ _ old)
      obtain ⟨valid, view⟩ := write (StoreProof.finished r z) (by simpa [StoreProof.finished] using key) (by simp [old])
      simp only [read, old, sub, lift, bind_ok, uncurry, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, StoreProof.finish_descriptor] at run
      obtain ⟨v, removed, _, gone⟩ := StoreProof.packet_store_ops.remove _ id valid
      dsimp only [StoreProof.shippedStore] at removed
      have erased : DispatchProof.SwitchArm.FinishedAt t v id.val := DispatchProof.SwitchArm.drop_finish (by rw [gone, view, StoreProof.erase_put])
      have kept := DispatchProof.SwitchArm.put_finish old view
      split at run
      · split at run
        · rw [removed, bind_ok] at run
          cases same run
          exact erased
        · split at run
          · rw [removed, bind_ok] at run
            cases same run
            exact erased
          · cases same run; exact kept
      · cases same run; exact kept

/-- The saved length after the end of a transmission. -/
theorem cleared {t u : DispatchProof.SwitchArm.PacketTable} {p : Nat} (F : DispatchProof.SwitchArm.FinishedAt t u p) :
    (∀ q, q ≠ p → saved u q = saved t q) ∧ (saved u p = saved t p ∨ saved u p = 0#u32) := by
  refine ⟨fun q ne => by simp only [saved, F.other q ne], ?_⟩
  rcases F.here with gone | ⟨r, z, was, now⟩
  · exact .inr (by simp [saved, gone])
  · simp only [saved, was, now, Option.map_some, Option.getD_some, StoreProof.finished]
    split <;> [exact .inr rfl; exact .inl rfl]

theorem less_same {alone : Bool} {e z : Entry} (h : less alone e = some z) : z.descriptor = e.descriptor := by
  unfold less at h; split at h <;> cases h; rfl

/-- Both engines end one transmission of a packet, which was under way when the call began. If a switch cut the packet, then it was the only one. -/
theorem less_cell {owned st en w : Prop} {s₀ s s' : U32} {a₀ b₀ : Option Entry} {x y : Entry} (H : Held w s (some x) (some y)) (M : Moved owned st en s₀ s a₀ b₀ (some x) (some y)) (was : b₀ = some y)
    (over : en) (busy : 0 < x.resident.transmitters) (busy' : 0 < y.resident.transmitters) (single : s ≠ 0#u32 → x.resident.transmitters = 1) (now : s' = s ∨ s' = 0#u32) :
    Held w s' (less false x) (less true y) ∧ Moved owned st en s₀ s' a₀ b₀ (less false x) (less true y) := by
  obtain ⟨_, eq, C⟩ := H.copy y rfl
  cases eq
  have count := M.count
  have fewer := C.fewer
  have idle : w → False := fun h => by obtain ⟨_, _, _, e, idle, _⟩ := H.waits h; cases e; omega
  simp only [sent, Option.elim_some] at count
  have gone : sent (less false x) = x.resident.transmitters - 1 := by unfold less; split <;> simp [sent, *]
  have gone' : sent (less true y) = y.resident.transmitters - 1 := by unfold less; split <;> simp [sent, *]
  refine ⟨⟨fun z h => ?_, fun h => (idle h).elim⟩, by rw [gone, gone']; simp only [sent]; omega, fun h x₀ e => ?_, fun h => absurd (M.idle h y rfl) (by omega), fun h => absurd (M.idle h y rfl) (by omega),
    fun _ y₀ e zero => (by cases was.symm.trans e; omega), fun _ e => (by rw [was, e] at count; simp only [Option.elim_some, Option.elim_none] at count; omega),
    fun _ _ _ _ z h => ⟨y, was, fun _ => less_same h, fun zero => ?_⟩, fun h => absurd (M.idle h y rfl) (by omega), fun h => ?_,
    fun _ y₀ e zero => (by cases was.symm.trans e; omega)⟩
  · unfold less at h; split at h
    · cases h
    · cases h
      have plain : s = 0#u32 := by by_contra cut; have := single cut; simp at *; omega
      have same : s' = s := by rcases now with now | now <;> rw [now]; exact plain.symm
      refine ⟨_, ite_eq_right fun h => ?_, fun _ => same ▸ C.sends (by omega), by simp only; omega, fun z => ?_⟩ <;> simp at * <;> omega
  · rcases M.other h x₀ e with no | ⟨_, eq, d, t, r⟩
    · exact .inl no
    · cases eq; unfold less; split
      · next h => exact .inl ⟨over, by simp only [sent] at *; omega, r ▸ by simpa using h.2⟩
      · exact .inr ⟨_, rfl, d, t, r⟩
  · unfold less at h; split at h
    · cases h
    · cases h; simp at *; omega
  · have fell : sent (less true y) < sent b₀ := by rw [gone', was]; simp only [sent, Option.elim_some]; omega
    rcases now with rfl | zero
    · exact (M.length h).imp_right fun e => ⟨e.1, fell⟩
    · exact .inr ⟨zero, fell⟩

/-- An entry that did not change is still idle. -/
theorem Calm.at' {b'} {p : Nat} (gone : ¬(p ∈ queued l ∧ Idle l p)) (rest : ∀ q, q ≠ p → b' q = packets l q) : Calm A l b' := fun q mem idle => by
  by_cases h : q = p
  · subst h; exact absurd ⟨mem, idle⟩ gone
  · rw [rest q h]; exact .inr idle

/-- A write at `p` that replaces the entry by one with the same packet, or removes it. -/
theorem Comes.at' {net a b b'} {p : Nat} {y : Entry} (was : b p = some y) (now : ∀ z, b' p = some z → z.descriptor = y.descriptor ∧
    (z.resident.transmitters = 0 → y.resident.transmitters = 0)) (rest : ∀ q, q ≠ p → b' q = b q) :
    Comes n net a b b' := fun q z h => by
  by_cases e : q = p
  · subst e; exact .inl ⟨y, was, congrArg _ (now z h).1, congrArg _ (now z h).1, (now z h).2⟩
  · exact .inl ⟨z, (rest q e).symm.trans h, rfl, rfl, id⟩

/-- Both engines changed the entry of `p` alone. -/
theorem Twin.shed {ps ps'} {p : Nat} (T : Twin n A o g l) (inv : StoreInv payloadOf ps) (inv' : StoreInv payloadOf ps')
    (cell : ∀ p, Held (p ∈ waiting l) (saved g.packets p) (packets g p) (packets l p) →
        Moved (A p) (A.stamped p) (A.ends p) (saved o.1.packets p) (saved g.packets p) (packets o.1 p) (packets o.2 p) (packets g p) (packets l p) →
      Held (p ∈ waiting l) (saved ps p) (specOf storeView ps p) (specOf storeView ps' p) ∧
      Moved (A p) (A.stamped p) (A.ends p) (saved o.1.packets p) (saved ps p) (packets o.1 p) (packets o.2 p) (specOf storeView ps p) (specOf storeView ps' p))
    (bare : ∀ p, saved ps' p = 0#u32)
    (comes : Comes n o.1.image (packets g) (packets l) (specOf storeView ps')) (calm : Calm A l (specOf storeView ps'))
    (rest : ∀ q, q ≠ p → specOf storeView ps q = packets g q) (rest' : ∀ q, q ≠ p → specOf storeView ps' q = packets l q)
    (left : A p ∨ packets o.2 p ≠ none) : Shed n A o p { g with packets := ps } { l with packets := ps' } where
  store := inv
  lstore := inv'
  choices := T.sprays.store
  lchoices := T.sprays.lstore
  rest q h gone := T.sprays.lack q ((rest q h).symm.trans gone)
  lrest q h gone := (T.sprays.same q).absent ((rest' q h).symm.trans gone)
  on := T.steered.on
  lon := T.sprays.both.trans T.steered.on
  goes _ _ a b := T.restore inv inv' cell bare comes calm a b fun q here => if h : q = p then h ▸ left.imp_right .inl else .inr (.inr (rest' q h ▸ here))

/-- If `p` has no choice, nothing is left to do. -/
theorem Shed.bare {x y : State} {p : Nat} (S : Shed n A o p x y) (none₁ : picked x.spray p = none) (none₂ : picked y.spray p = none) : Twin n A o x y :=
  S.goes _ _ (.refl S.choices fun q gone => by by_cases h : q = p; exacts [h ▸ none₁, S.rest q h gone])
    (.refl S.lchoices fun q gone => by by_cases h : q = p; exacts [h ▸ none₂, S.lrest q h gone])

/-- `finish_transmission` returns the packet, and the serial copy may have a congestion bit more. If the next switch has cut the packet at the same
    instant, then both engines return the whole packet: the serial one restores it, and the worker still has it. The call
    has not changed the packets before. `single`: a packet with a saved length has one transmission. -/
theorem finish_shed {at' : event.NodeId} {p : event.PayloadId} (T : Twin n A o g l) (over : A.ends p.val) (first : l.packets = o.2.packets)
    (single : saved g.packets p.val ≠ 0#u32 → sent (packets g p.val) = 1) :
    Agree (Step fun a b x y => (Near a b ∧ packets o.2 b.id.val ≠ none) ∧ Shed n A o p.val x y)
      (scalar.TransitionState.finish_transmission g at' p) (scalar.TransitionState.finish_transmission l at' p) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  unfold scalar.TransitionState.finish_transmission at x y
  obtain ⟨⟨_, ps⟩, one, x⟩ := bound x; cases same x
  obtain ⟨⟨_, ps'⟩, two, y⟩ := bound y; cases same y
  rw [T.whole] at one; rw [T.mine] at two
  obtain ⟨inv, d, out, step⟩ := stepped (StoreProof.shipped_finish _ T.store at' p _) one
  obtain ⟨inv', d', out', step'⟩ := stepped (StoreProof.shipped_finish _ T.lstore at' p _) two
  obtain ⟨a, hereG, rfl, busy, fx⟩ := finished step
  obtain ⟨b, hereL, rfl, busy', fy⟩ := finished step'
  rw [sent_uncut] at out out'
  rw [T.bare, uncut_zero] at out'
  subst out; subst out'
  have F := cleared (DispatchProof.SwitchArm.finish_raw T.store one)
  have had : packets o.2 p.val ≠ none := by rw [show packets o.2 = packets l by unfold packets; rw [first], show packets l p.val = _ from hereL]; nofun
  refine ⟨?_, T.shed inv inv' (fun q H M => ?_) (fun q => ?_) (.at' hereL (fun z h => by
      have previous := ((fy p.val).trans (ite_eq_left rfl)).symm.trans h
      refine ⟨less_same previous, ?_⟩
      unfold less at previous
      split at previous
      · cases previous
      · next no =>
        cases previous
        have notOne : b.resident.transmitters ≠ 1 := fun one => no ⟨one, .inr rfl⟩
        change b.resident.transmitters - 1 = 0 → _
        omega) fun q h => (fy q).trans (ite_eq_right h))
    (.at' (fun ⟨_, _, h, zero⟩ => by cases h.symm.trans hereL; omega) fun q h => (fy q).trans (ite_eq_right h))
    (fun q h => (fx q).trans (ite_eq_right h)) (fun q h => (fy q).trans (ite_eq_right h)) (.inr had)⟩
  · obtain ⟨_, h, C⟩ := (T.held p.val).copy b hereL
    cases hereG.symm.trans h
    exact ⟨C.sends (by omega), by rw [show b.descriptor.id = p from UScalar.eq_of_val_eq (T.asked hereL).1]; exact had⟩
  · rw [fx, fy]
    by_cases h : q = p.val
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [show packets g p.val = _ from hereG, show packets l p.val = _ from hereL] at H M
      rw [show packets g p.val = _ from hereG] at single
      exact less_cell H M (by rw [show packets o.2 = packets l by unfold packets; rw [first]]; exact hereL) over busy busy' single F.2
    · rw [ite_eq_right h, ite_eq_right h, F.1 q h]; exact ⟨H, M⟩
  · have F' := cleared (local_finish_raw T.lstore two)
    by_cases h : q = p.val
    · subst h; exact F'.2.elim (·.trans (T.bare _)) id
    · exact (F'.1 q h).trans (T.bare q)

@[agree] theorem finish_agree {S : Bool} {at' : event.NodeId} {p : event.PayloadId} (T : Twin n A o g l) (over : A.ends p.val) (first : l.packets = o.2.packets) (on : S = o.1.spray.isSome)
    (single : saved g.packets p.val ≠ 0#u32 → sent (packets g p.val) = 1) :
    Agree (Step fun a b x y => (Near a b ∧ packets o.2 b.id.val ≠ none) ∧ Twin n A o x y)
      (scalar.TransitionState.finish_transmission_mode S g at' p) (scalar.TransitionState.finish_transmission_mode S l at' p) := by
  unfold scalar.TransitionState.finish_transmission_mode
  refine Agree.call (finish_shed T over first single) ?_
  rintro ⟨r, x⟩ ⟨r', y⟩ both ⟨_, _⟩ ⟨_, _⟩ one two _ _ rfl rfl
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one
  | Ok d =>
  cases r' with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at two
  | Ok d' =>
  obtain ⟨near, D⟩ := both _ _ rfl rfl
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at one two
  obtain ⟨e, s, rfl, t⟩ := settle_tidy D.store D.choices D.rest (on.trans D.on.symm) one
  obtain ⟨e', s', rfl, t'⟩ := settle_tidy D.lstore D.lchoices D.lrest (on.trans D.lon.symm) two
  cases e; cases e'
  exact ⟨near, D.goes _ _ t t'⟩

/-- Both engines drop or deliver a packet that arrived. The serial entry stays while its sender transmits it. -/
theorem drop_cell {owned st en w : Prop} {s₀ s s' : U32} {a₀ b₀ : Option Entry} {x y : Entry} (M : Moved owned st en s₀ s a₀ b₀ (some x) (some y))
    (mine : owned) (out : ¬w) {a b : Option Entry}
    (one : a = none ∧ x.resident.transmitters = 0 ∨ a = some { x with resident := x.resident.drop }) (two : b = none) (now : a ≠ none → s' = s) :
    Held w s' a b ∧ Moved owned st en s₀ s' a₀ b₀ a b := by
  subst two
  have idle := M.idle mine y rfl
  have count := M.count
  have gone : sent a = x.resident.transmitters := by
    rcases one with ⟨rfl, h⟩ | rfl
    · exact h.symm
    · rfl
  simp only [sent, Option.elim_some, idle] at count
  refine ⟨⟨nofun, fun h => (out h).elim⟩, by rw [gone]; simpa [sent] using count, fun h => (h mine).elim, fun _ x₀ e => ?_, nofun, fun h => (h mine).elim, fun h => (h mine).elim, fun h => (h mine).elim,
    fun _ _ z e live => (by rcases one with ⟨rfl, _⟩ | rfl <;> cases e; cases live), fun h => (h mine).elim, fun h => (h mine).elim⟩
  rcases one with ⟨rfl, h⟩ | rfl
  · exact .inl (by simp only [sent, h] at *; omega)
  · rcases M.mine mine x₀ e with no | ⟨_, eq, near⟩
    · exact .inl no
    · cases eq; exact .inr ⟨_, rfl, now nofun ▸ near⟩

/-- Both engines set the congestion bit of a packet that arrived, or neither does. -/
theorem mark_cell {owned st en w : Prop} {s₀ s : U32} {a₀ b₀ a b : Option Entry} (H : Held w s a b) (M : Moved owned st en s₀ s a₀ b₀ a b) (mine : owned) (m : Bool) :
    let mark := Option.map fun e : Entry => { e with descriptor := { e.descriptor with ecn_marked := e.descriptor.ecn_marked || m } }
    Held w s (mark a) (mark b) ∧ Moved owned st en s₀ s a₀ b₀ (mark a) (mark b) := by
  have keep : ∀ (e : Option Entry) (f : Entry → Entry), (∀ e, (f e).resident = e.resident) → sent (e.map f) = sent e := fun e f h => by
    cases e <;> simp [sent, h]
  refine ⟨⟨fun y h => ?_, fun h => ?_⟩, by rw [keep, keep]; exacts [M.count, fun _ => rfl, fun _ => rfl], fun h => (h mine).elim, fun _ x₀ e => ?_, fun _ y h => ?_, fun h => (h mine).elim, fun h => (h mine).elim, fun h => (h mine).elim,
    fun h has z e live => (by obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.mp e; exact fun no => M.holds h has x rfl live (Option.map_eq_none_iff.mp no)), fun h => (h mine).elim, fun h => (h mine).elim⟩
  · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, rfl, C⟩ := H.copy y rfl
    refine ⟨_, rfl, fun z => ?_, C.fewer, fun z => ⟨by simp [(C.exact z).1], (C.exact z).2⟩⟩
    have near := (C.sends z).mark m
    rwa [uncut_mark, ← uncut_marked] at near
  · obtain ⟨_, _, rfl, rfl, same⟩ := H.waits h; exact ⟨_, _, rfl, rfl, same⟩
  · refine (M.mine mine x₀ e).imp id ?_
    rintro ⟨z, rfl, f, d, h⟩
    refine ⟨_, rfl, f, by rw [uncut_marked s z.descriptor]; exact d, fun t => ?_⟩
    have := h t
    rw [uncut_mark] at this ⊢
    simp [this]
  · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact M.idle mine y rfl

/-- Both engines set the congestion bit of a packet that leaves the queue of a switch, or neither does. -/
theorem leave_cell {owned st en w : Prop} {s₀ s : U32} {a₀ b₀ a b : Option Entry} (H : Held w s a b) (M : Moved owned st en s₀ s a₀ b₀ a b) (own : ¬owned) (new : st) (m : Bool) :
    let mark := Option.map fun e : Entry => { e with descriptor := { e.descriptor with ecn_marked := e.descriptor.ecn_marked || m } }
    Held w s (mark a) (mark b) ∧ Moved owned st en s₀ s a₀ b₀ (mark a) (mark b) := by
  have keep : ∀ (e : Option Entry) (f : Entry → Entry), (∀ e, (f e).resident = e.resident) → sent (e.map f) = sent e := fun e f h => by
    cases e <;> simp [sent, h]
  refine ⟨⟨fun y h => ?_, fun h => ?_⟩, by rw [keep, keep]; exacts [M.count, fun _ => rfl, fun _ => rfl], fun a x₀ e => ?_, fun h => absurd h own, fun h => absurd h own, fun a y₀ e idle => ?_,
    fun a gone x h => ?_, fun a x₀ e live y h => ?_, fun h => absurd h own, fun a => (M.length a).imp_right fun ⟨z, less⟩ => ⟨z, by rw [keep]; exacts [less, fun _ => rfl]⟩,
    fun a y₀ e idle x y h h' => (by
      obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.mp h; obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h'; simp only [M.both a y₀ e idle x y rfl rfl])⟩
  · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, rfl, C⟩ := H.copy y rfl
    refine ⟨_, rfl, fun z => ?_, C.fewer, fun z => ⟨by simp [(C.exact z).1], (C.exact z).2⟩⟩
    have near := (C.sends z).mark m
    rwa [uncut_mark, ← uncut_marked] at near
  · obtain ⟨_, _, rfl, rfl, same⟩ := H.waits h; exact ⟨_, _, rfl, rfl, same⟩
  · refine (M.other a x₀ e).imp id ?_
    rintro ⟨z, rfl, _, t, r⟩; exact ⟨_, rfl, fun no => absurd new no, t, r⟩
  · obtain ⟨y, rfl, _⟩ := M.stays a y₀ e idle; exact ⟨_, rfl, fun no => absurd new no⟩
  · obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y, rfl, eq⟩ := M.comes a gone x rfl; exact ⟨_, rfl, by simp only [eq]⟩
  · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y₀, was, _, zero⟩ := M.was a x₀ e live y rfl; exact ⟨y₀, was, fun no => absurd new no, zero⟩

/-! ## The records -/

/-- What the engine wrote is a list of changes. -/
theorem Changes.of {es : List Record} {r s} (h : DispatchProof.Ledger.Entries es r s) : Changes (es.map .record) r s := by
  induction h with
  | nil => exact .nil _
  | cons one _ ih => exact .cons (.record one) ih

/-- Both engines write one record more, about a packet of the worker. -/
theorem Books.wrote {g' l' : State} {r r' : Record} (B : Books A o g l) (same : Alike r r') (x : Completion.Wrote [r] g g') (y : Completion.Wrote [r'] l l')
    (known : Known A o l' (Change.record r').packet) (kept : ∀ q, packets l' q = none → packets l q = none) : Books A o g' l' :=
  have ⟨_, _, all, a, b, old⟩ := B
  ⟨_, _, List.rel_append all (.cons (.record same) .nil), a.trans (.of x), b.trans (.of y), fun f mem => (List.mem_append.mp mem).elim
    (fun h => (old f h).imp_right (Or.imp_right fun here gone => here (kept _ gone))) fun h => by cases List.mem_singleton.mp h; exact known⟩

/-- `record::departure` writes the same record. -/
@[agree] theorem departure_agree {at' : event.NodeId} {p q : Packet} {key : event.EventKey} (T : Twin n A o g l) (near : Near p q) (had : packets o.2 q.id.val ≠ none) :
    Agree (Step fun _ _ x y => Twin n A o x y) (scalar.record.departure sink g at' p key) (scalar.record.departure sink l at' q key) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ x y _ _ rfl rfl
  have books := T.books.wrote (.departed near) (Completion.departure_wrote x) (Completion.departure_wrote y)
  obtain ⟨_, _, _, _, rfl⟩ := Completion.departure x
  obtain ⟨_, _, _, _, rfl⟩ := Completion.departure y
  exact { T with books := books (.inr (.inl had)) fun _ h => h }

/-! ## A packet for another worker -/

/-- A worker that hands a packet over still saves no length. -/
theorem hand_saved {t u : DispatchProof.SwitchArm.PacketTable} {id : event.PayloadId} {pinned : Bool} {d : Packet} (inv : StoreInv payloadOf t)
    (bare : ∀ q, saved t q = 0#u32) (run : scalar.residency.hand_over StoreProof.shippedStore t id pinned = ok (.Ok d, u)) (q : Nat) : saved u q = 0#u32 := by
  obtain ⟨back, read, _, write⟩ := StoreProof.packet_store_ops.get_mut t id inv
  dsimp only [StoreProof.shippedStore] at read
  unfold scalar.residency.hand_over at run
  cases old : storeView t id.val with
  | none => simp [read, old] at run
  | some r =>
    have key := UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys t inv _ _ old)
    obtain ⟨valid, view⟩ := write r key (by simp [old])
    obtain ⟨v, removed, _, gone⟩ := StoreProof.packet_store_ops.remove _ id valid
    dsimp only [StoreProof.shippedStore] at removed
    have kept : saved (back (some r)) = saved t := DispatchProof.SwitchArm.saved_put view (by simp [saved, old])
    have lost : saved v q = 0#u32 := by
      by_cases h : q = id.val
      · simp [saved, gone, StoreSpec.Map.erase, h]
      · have := (congrFun kept q).trans (bare q)
        simpa [saved, gone, StoreSpec.Map.erase, h] using this
    have same' := (congrFun kept q).trans (bare q)
    simp only [read, old, bind_ok, uncurry] at run
    split at run
    · split at run
      · cases same run; exact same'
      · rw [removed, bind_ok] at run; cases same run; exact lost
    · cases same run; exact same'

/-- **A worker hands a packet over to another one and keeps its part of the serial state.** The packet does not wait here and has no
    path choice, for example a pause. If nobody here transmits it and it is not pinned, then the worker no longer has it. -/
theorem Part.hands {p : event.PayloadId} {pinned : Bool} {d : Packet} {ps} (P : Part n g l) (out : p.val ∉ waiting l) (out' : p.val ∉ queued l)
    (bare : picked g.spray p.val = none) (run : scalar.residency.hand_over StoreProof.shippedStore l.packets p pinned = ok (.Ok d, ps)) :
    Part n g { l with packets := ps } ∧ ∃ y, packets l p.val = some y ∧ d = y.descriptor ∧
      (y.resident.transmitters = 0 → pinned = false → specOf storeView ps p.val = none) := by
  obtain ⟨inv, d', rfl, step⟩ := stepped (StoreProof.shipped_hand_over _ P.lstore n.id p pinned) run
  unfold StoreSpec.handOver at step
  cases here : specOf storeView l.packets p.val with
  | none => rw [here] at step; cases step
  | some y =>
  simp only [here, Except.ok.injEq, Prod.mk.injEq] at step
  obtain ⟨rfl, view⟩ := step
  have now : ∀ q, specOf storeView ps q = if (y.resident.transmitters = 0 ∧ pinned = false) ∧ q = p.val then none else packets l q := fun q => by
    rw [← view]; split
    · by_cases h : q = p.val <;> simp_all [StoreSpec.Map.erase]
    · simp_all
  refine ⟨{ P with
    lstore := inv
    bare := hand_saved P.lstore P.bare run
    held := fun q => by
      rw [show packets { l with packets := ps } q = _ from now q]
      split
      · rename_i h
        exact ⟨nofun, fun w => absurd (h.2 ▸ w) out⟩
      · exact P.held q
    rests := fun q w =>
      have ⟨z, h, zero⟩ := P.rests q w
      ⟨z, (now q).trans ((ite_eq_right fun e : _ ∧ q = p.val => out' (e.2 ▸ w)).trans h), zero⟩
    sprays := { P.sprays with
      same := fun q => by
        rw [show packets { l with packets := ps } q = _ from now q]
        split
        · rename_i h
          exact .inl (by rw [ite_eq_left rfl]; exact (P.sprays.same q).missing (h.2.symm ▸ bare))
        · exact P.sprays.same q } }, y, here, rfl, fun zero free => by rw [now, ite_eq_left ⟨⟨zero, free⟩, rfl⟩]⟩

end LocalProof
