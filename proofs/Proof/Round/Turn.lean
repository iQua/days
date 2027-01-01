import Proof.Round.Whole
import Proof.Local.State

/-! # One step of the serial engine is one turn of one LP

`Whole.turn`: the serial engine handles event `a` of LP `n`, and the worker of `n` handles the same event. Then all workers
together are the serial engine again. The other LPs keep what they have. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets)
open StoreProof (storeView specOf StoreInv payloadOf)

/-! ## Lists of pending events -/

theorem same_events {xs ys : List Event} (one : CanonicalPending xs) (two : CanonicalPending ys) (h : ∀ e, e ∈ xs ↔ e ∈ ys) : xs = ys :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ ab ba => absurd (EventKey.lt_trans ab ba) (EventKey.lt_irrefl _)) one two
    ((List.perm_ext_iff_of_nodup (canonicalPending_nodup one) (canonicalPending_nodup two)).mpr h)

theorem withdraw_sub (ts : List scalar.SupersededTimer) (es : List Event) : (ts.foldr withdraw es).Sublist es := by
  induction ts with
  | nil => exact .refl _
  | cons t ts ih => exact List.eraseP_sublist.trans ih

/-- An event stays if no replaced timer names its LP, or if it is no timeout. -/
theorem withdraw_keeps {ts : List scalar.SupersededTimer} {es : List Event} {e : Event} (mem : e ∈ es)
    (other : e.kind = .retransmissionTimeout → ∀ t ∈ ts, e.target ≠ t.target.val) : e ∈ ts.foldr withdraw es := by
  induction ts with
  | nil => exact mem
  | cons t ts ih =>
    refine (List.mem_eraseP_of_neg ?_).mpr (ih fun k u h => other k u (List.mem_cons_of_mem _ h))
    simp only [decide_eq_true_eq]
    exact fun h => other h.1 t List.mem_cons_self h.2.1

theorem filter_eraseP {α : Type} {p q : α → Bool} (es : List α) (h : ∀ e ∈ es, p e = true → q e = true) :
    (es.eraseP p).filter q = (es.filter q).eraseP p := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ih := ih fun x mem => h x (List.mem_cons_of_mem _ mem)
    by_cases one : p e = true
    · simp [one, h e List.mem_cons_self one]
    · by_cases two : q e = true <;> simp [one, two, ih]

theorem withdraw_filter {ts : List scalar.SupersededTimer} {q : Event → Bool} {es : List Event}
    (h : ∀ t ∈ ts, ∀ e ∈ es, e.kind = .retransmissionTimeout → e.target = t.target.val → q e = true) :
    ts.foldr withdraw (es.filter q) = (ts.foldr withdraw es).filter q := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun u mem => h u (List.mem_cons_of_mem _ mem)]
    refine (filter_eraseP _ fun e mem is => ?_).symm
    simp only [decide_eq_true_eq] at is
    exact h t List.mem_cons_self e ((withdraw_sub ts es).subset mem) is.1 is.2.1

section
variable {m : Mark} {cs own : List Raw} {ts : List scalar.SupersededTimer} {es : List Event}

theorem mem_settle {e : Event} : e ∈ settle m cs ts es ↔ e ∈ cs.map (project m) ∨ e ∈ ts.foldr withdraw es := mem_insertEvents_iff ..

/-- The children of a call are new events. -/
theorem settle_new (order : CanonicalPending (settle m cs ts es)) :
    ((cs.map (project m)).map Event.key).Nodup ∧ ∀ c ∈ cs.map (project m), ∀ e ∈ ts.foldr withdraw es, c.key ≠ e.key := by
  have once := ((insertEvents_perm_append (cs.map (project m)) (ts.foldr withdraw es)).map Event.key).nodup_iff.mp (keys_nodup order)
  rw [List.map_append, List.nodup_append] at once
  exact ⟨once.1, fun c mem e other => once.2.2 _ (List.mem_map_of_mem mem) _ (List.mem_map_of_mem other)⟩

end

/-! ## What a call leaves as it is -/

variable {left : Nat → Prop} {m : Mark} {S F : Bool} {k n : Node} {A : Owned} {g g' l l' : State}

/-- A call for `n` leaves the queues and the services of the other LPs. -/
theorem elsewhere (T : Twin n A (g, l) g' l') (apart : Apart n k) (seated : k.kind = .Host → seats g.hosts (home k).val ≠ none) : lines g' k = lines g k ∧ ∀ q, serves g' k q = serves g k q := by
  have role := T.role
  unfold Role at role
  cases i : k.kind with
  | Host =>
    have same : seats g'.hosts (home k).val = seats g.hosts (home k).val := T.hosts.other _ (by
      cases j : n.kind with
      | Host => exact .inl (apart.2 (j.trans i.symm)).symm
      | Switch => simp only [j] at role; exact .inr role)
    obtain ⟨a, there⟩ := Option.ne_none_iff_exists'.mp (seated i)
    have same : (HostArm.states g'.hosts)[(home k).val]? = (HostArm.states g.hosts)[(home k).val]? := (seat_state (same.trans there)).trans (seat_state there).symm
    simp only [lines, serves, i, same, implies_true, and_self]
  | Switch =>
    have same : vec g'.switch_states (home k).val = vec g.switch_states (home k).val := T.switches.other _ (by
      cases j : n.kind with
      | Switch => exact .inl (apart.2 (j.trans i.symm)).symm
      | Host => simp only [j] at role; exact .inr role.1)
    simp only [lines, serves, i, same, implies_true, and_self]

/-- What waits at the LP of a worker waits there in the serial engine. -/
theorem Part.lined (P : Part n g l) {q : Nat} (mem : q ∈ waiting l ∨ q ∈ queued l) : q ∈ lines g n := by
  have role := P.role
  unfold Role at role
  rcases mem with mem | mem
  · unfold waiting at mem
    cases h : seats l.hosts 0 with
    | none => rw [h] at mem; cases mem
    | some s =>
      cases i : n.kind with
      | Switch => simp only [i] at role; cases role.symm.trans h
      | Host => rw [h] at mem; simpa only [lines, i, seat_state (P.hosts s h), Option.elim_some] using mem
  · unfold queued at mem
    cases h : vec l.switch_states 0 with
    | none => rw [h] at mem; cases mem
    | some s =>
      cases i : n.kind with
      | Host => simp only [i] at role; cases role.1.symm.trans h
      | Switch => rw [h] at mem; simpa only [lines, i, P.switches s h, Option.elim_some, LocalProof.lined] using mem

/-! ## A packet that comes, and one that goes -/

/-- The table has each packet under its own number. -/
theorem Part.named (P : Part n g l) {q : Nat} {y : Entry} (here : packets l q = some y) : y.descriptor.id.val = q := by
  unfold SwitchArm.packets specOf at here
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp here
  exact StoreProof.packet_store_ops.keys _ P.lstore _ r i

/-- **A packet enters the table of a worker.** It is the one of the serial engine, and it has not ended. If the packet has a path choice,
    the worker has the choice already. -/
theorem Part.puts {d : Packet} (P : Part n g l) (put : Puts l l' d) (there : ∃ x, packets g d.id.val = some x ∧ x.descriptor = d ∧ x.resident.terminal = false)
    (bare : packets l d.id.val = none → picked g.spray d.id.val = none) : Part n g l' := by
  obtain ⟨ps, rfl, does⟩ := put
  obtain ⟨inv, now, lengths⟩ := does P.lstore
  have now : ∀ q, packets { l with packets := ps } q = _ := now
  have keeps : ∀ q y, packets l q = some y → packets { l with packets := ps } q = some y := fun q y h => by rw [now, ite_eq_right (by simp [h]), h]
  refine { P with
    lstore := inv
    bare := fun q => (lengths q).trans (P.bare q)
    held := fun q => ⟨fun y h => ?_, fun w => ?_⟩
    rests := fun q mem => (P.rests q mem).imp fun y h => ⟨keeps q y h.1, h.2⟩
    sprays := { P.sprays with same := fun q => ?_ } }
  · rw [now q]
    by_cases new : q = d.id.val ∧ packets l q = none
    · rw [ite_eq_left new]
      exact .inl (by rw [(P.sprays.same q).absent new.2, new.1, bare (new.1 ▸ new.2)]; split <;> rfl)
    · rw [ite_eq_right new]; exact P.sprays.same q
  · rw [now] at h
    split at h
    · next new =>
      obtain ⟨x, at', same', alive⟩ := there
      cases h
      exact ⟨x, new.1 ▸ at', ⟨fun no => absurd rfl no, Nat.zero_le _, fun _ => ⟨same', alive⟩⟩⟩
    · exact (P.held q).copy y h
  · obtain ⟨x, y, one, two, rest⟩ := (P.held q).waits w
    exact ⟨x, y, one, keeps q y two, rest⟩

/-- Each message has its event. -/
theorem Hands.sends {kept : Option event.PayloadId} {bs : List Raw} {fs : List Mail} (H : Hands S kept l bs fs l') : fs.map Mail.event = bs := by
  induction H with
  | nil => rfl
  | cons _ _ _ ih => rw [List.map_cons, ih]

/-- **A worker hands over the packets for other LPs.** None of them waits here, and one that goes without a transmission has no path choice. -/
theorem Hands.gives {kept : Option event.PayloadId} {bs : List Raw} {fs : List Mail} (H : Hands S kept l bs fs l') (P : Part n g l) (off : S = false → g.spray = none)
    (current : ∀ b ∈ bs, ¬Earlier g.spray l.spray b.payload.val)
    (out : ∀ b ∈ bs, b.payload.val ∉ lines g n) (bare : ∀ b ∈ bs, Idle l b.payload.val → picked g.spray b.payload.val = none) :
    Part n g l' ∧ l' = { l with packets := l'.packets } ∧
      (∀ q, packets l' q = packets l q ∨ packets l' q = none ∧ Idle l q ∧ (∃ b ∈ bs, b.payload.val = q) ∧ kept.map (·.val) ≠ some q) ∧
      (∀ b ∈ bs, kept ≠ some b.payload → ¬Idle l' b.payload.val) ∧
      ∀ f ∈ fs, f.choice = picked g.spray f.event.payload.val ∧ ∃ y, packets l f.event.payload.val = some y ∧ y.descriptor = f.packet := by
  induction H with
  | nil l => exact ⟨P, rfl, fun _ => .inl rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | @cons l b bs d ps c r o fs l' run choice rest ih =>
    obtain ⟨inv, d', rfl, step⟩ := stepped (StoreProof.shipped_hand_over _ P.lstore n.id b.payload _) run
    unfold StoreSpec.handOver at step
    cases here : specOf storeView l.packets b.payload.val with
    | none => rw [here] at step; cases step
    | some y =>
    simp only [here, Except.ok.injEq, Prod.mk.injEq, decide_eq_false_iff_not] at step
    obtain ⟨rfl, view⟩ := step
    have now : ∀ q, packets { l with packets := ps } q = if (y.resident.transmitters = 0 ∧ kept ≠ some b.payload) ∧ q = b.payload.val then none else packets l q := fun q => by
      change specOf storeView ps q = _
      rw [← view]; split
      · by_cases h : q = b.payload.val <;> simp_all [StoreSpec.Map.erase]
      · simp_all
    have away := out b List.mem_cons_self
    have still : ∀ {q}, Idle { l with packets := ps } q → Idle l q := fun {q} ⟨z, at', zero⟩ => by
      rw [now] at at'; split at at'
      · cases at'
      · exact ⟨z, at', zero⟩
    have P' : Part n g { l with packets := ps } := { P with
      lstore := inv
      bare := hand_saved P.lstore P.bare run
      held := fun q => by
        rw [now q]; split
        · next h => exact ⟨nofun, fun w => absurd (Part.lined P (.inl (h.2 ▸ w))) away⟩
        · exact P.held q
      rests := fun q mem => by
        obtain ⟨z, at', zero⟩ := P.rests q mem
        refine ⟨z, ?_, zero⟩
        rw [now, ite_eq_right]; · exact at'
        exact fun h => away (Part.lined P (.inr (h.2 ▸ mem)))
      sprays := { P.sprays with
        same := fun q => by
          rw [now q]; split
          · next h =>
            left
            rw [ite_eq_left rfl, h.2]
            exact (P.sprays.same _).missing (bare b List.mem_cons_self ⟨y, here, h.1.1⟩)
          · exact P.sprays.same q } }
    obtain ⟨final, frame, keeps, gone, mails⟩ := ih P' (fun c mem => current c (List.mem_cons_of_mem _ mem)) (fun c mem => out c (List.mem_cons_of_mem _ mem)) fun c mem idle => bare c (List.mem_cons_of_mem _ mem) (still idle)
    refine ⟨final, by rw [frame], fun q => ?_, fun c mem free => ?_, fun f mem => ?_⟩
    · rcases keeps q with same' | ⟨none', idle, ⟨c, mem, eq⟩, free⟩
      · rw [same', now]; split
        · next h => exact .inr ⟨rfl, ⟨y, h.2 ▸ here, h.1.1⟩, ⟨b, List.mem_cons_self, h.2.symm⟩, fun eq => h.1.2 (by
            obtain ⟨p, rfl, same⟩ := Option.map_eq_some_iff.mp eq
            exact congrArg some (UScalar.eq_of_val_eq (same.trans h.2)))⟩
        · exact .inl rfl
      · exact .inr ⟨none', still idle, ⟨c, List.mem_cons_of_mem _ mem, eq⟩, free⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · rintro ⟨z, at', zero⟩
        rcases keeps c.payload.val with same' | ⟨none', _⟩
        · rw [same', now] at at'
          split at at'
          · cases at'
          · next h => cases here.symm.trans at'; exact h ⟨⟨zero, free⟩, rfl⟩
        · cases none'.symm.trans at'
      · exact gone c mem free
    · rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨?_, y, here, rfl⟩
        cases S with
        | false => rw [show c = none from choice, off rfl]; rfl
        | true =>
          refine (choice P.sprays.lstore).trans (P.sprays.current ?_ (current b List.mem_cons_self))
          rw [show packets l b.payload.val = _ from here]; exact nofun
      · obtain ⟨choice, z, at', eq⟩ := mails f mem
        rw [now] at at'; split at at'
        · cases at'
        · exact ⟨choice, z, at', eq⟩

/-! ## The step -/

/-- A host may stamp the serving packet in the Swift dispatcher. In the
    common dispatcher only an NSCC ACK can change. -/
def MayStamp (swift : Bool) (x : State) (q : Nat) : Prop :=
  swift = true ∨ ∃ e, packets x q = some e ∧ HostArm.nsccAck true e.descriptor.kind = true

/-- **What step 3 says about one call**: `Twin`, for the packet that the event brings. Only the end of a transmission takes another packet out of the serial
    table. A start may change the header of a packet that waited at the LP: a host writes the time of a Swift packet or an NSCC ACK, also if the host has built the packet in
    this call, and a switch may set its congestion bit. Then both engines have the same header. -/
def Handled (F : Bool) (left : Nat → Prop) (n : Node) (a : Event) (g l g' l' : State) : Prop := ∃ A : Owned, Twin n A (g, l) g' l' ∧ (∀ q, ¬A.busy q) ∧
  (∀ q, A q ↔ Brings left a ∧ q = a.payload) ∧ (∀ q, A.first q → A q ∧ a.kind ≠ .remoteArrival) ∧ (∀ q, A.ends q → a.kind = .txComplete ∧ q = a.payload) ∧
  ∀ q, A.stamped q → a.kind = .txReady ∧ ((q ∈ waiting l ∨ q ∈ queued l) ∨ packets g q = none) ∧ (n.kind = .Host → MayStamp F g' q ∧ serves g' n q ≠ 0) ∧
    ∀ x y, packets g' q = some x → packets l' q = some y → y.descriptor = x.descriptor

/-- **What a serial step says about its event**, for LP `n`. -/
structure Passes (F : Bool) (left : Nat → Prop) (n : Node) (s : Step) : Prop where
  /-- The end of a transmission only wakes the port. -/
  wakes : s.parent.kind = .TxComplete → ∀ b ∈ s.children, b.kind = .TxReady
  /-- Only the packet of the event leaves the service of the LP. -/
  frees : ∀ q, serves s.before n q ≠ 0 → serves s.called n q = 0 → q = s.parent.payload.val
  /-- After the end of a transmission the LP does not transmit the packet. -/
  ends : s.parent.kind = .TxComplete → serves s.called n s.parent.payload.val = 0
  /-- A packet whose transmission starts is stored. -/
  starts : ∀ q, serves s.before n q = 0 → serves s.called n q ≠ 0 → packets s.called q ≠ none
  /-- Nobody transmits a packet that waits at a host and may get a time in this call. -/
  alone : n.kind = .Host → s.parent.kind = .TxReady → ∀ q ∈ lines s.before n, MayStamp F s.called q → serves s.called n q ≠ 0 → ∀ k ∈ s.before.image.nodes.val, serves s.before k q = 0
  /-- A start at a switch changes the header of a waiting packet at most in the congestion bit. -/
  marks : n.kind = .Switch → s.parent.kind = .TxReady → ∀ q ∈ lines s.before n, ∀ x₀ x, packets s.before q = some x₀ → packets s.called q = some x → Near x.descriptor x₀.descriptor
  /-- The LP replaces its own timers. -/
  timers : ∀ t ∈ s.timers, t.target = s.parent.target
  /-- An event for another LP is an arrival. If its packet is not transmitted, then it has no path choice. -/
  crosses : ∀ b ∈ s.sent, b.kind = .RemoteArrival ∧ (serves s.called n b.payload.val = 0 → picked s.called.spray b.payload.val = none)
  /-- Only service starts send packets with choices. -/
  carries : ∀ b ∈ s.sent, picked s.called.spray b.payload.val ≠ none → s.parent.kind = .TxReady
  /-- An outstanding service of the arriving packet completes now. -/
  overlap : s.parent.kind = .RemoteArrival → ∀ k ∈ s.before.image.nodes.val,
    serves s.before k s.parent.payload.val ≠ 0 → CompletionDue s.pending s.before.image.stop_time_ns.val k s.parent.payload.val
  ordered : s.parent.kind = .TxReady → ∀ k q, ¬CompletionDue s.pending s.before.image.stop_time_ns.val k q
  later : ∀ c ∈ s.children, s.parent.key.time_ns.val ≤ c.key.time_ns.val

/-- **The serial engine counts the transmissions of all LPs.** The worker of an LP has each packet that the LP transmits, so the serial engine has it. -/
theorem _root_.RoundProof.Whole.counted {pin : Node → Nat → Prop} {o : State × (Node → State)} {g : State} {es : List Event} {flight : List Mail} {x : Node → Seat}
    (W : Whole m left pin o g es flight x) (S : Settled left g es) (q : Nat) : sent (packets g q) = (g.image.nodes.val.map fun n => serves g n q).sum := by
  cases h : packets g q with
  | some z => exact S.counted q z h
  | none =>
    refine (List.sum_eq_zero fun k mem => ?_).symm
    obtain ⟨n, inside, rfl⟩ := List.mem_map.mp mem
    rw [← W.counts n inside q]
    cases h' : packets (x n).state q with
    | none => rfl
    | some y => obtain ⟨_, no, _⟩ := ((W.part n inside).held q).copy y h'; cases h.symm.trans no

/-- One step, and the turn of its LP. -/
structure Once (m : Mark) (F : Bool) (left : Nat → Prop) (pin : Node → Nat → Prop) (o : State × (Node → State)) (s : Step) (n : Node) (flight : List Mail) (x : Node → Seat)
    (l₁ : State) : Prop where
  whole : Whole m left pin o s.before s.pending flight x
  settled : Settled left s.before s.pending
  after : Settled left s.after (s.next m)
  member : n ∈ s.before.image.nodes.val
  owner : n.id = s.parent.target
  due : project m s.parent ∈ s.pending
  /-- The event is not on the way. -/
  merged : project m s.parent ∉ flight.map (Mail.shown m)
  apart : ∀ k ∈ s.before.image.nodes.val, k ≠ n → Apart n k
  ids : s.before.image.nodes.val.Nodup
  handled : Handled F left n (project m s.parent) s.before (x n).state s.called l₁
  passes : Passes F left n s

namespace Once
variable {pin : Node → Nat → Prop} {o : State × (Node → State)} {s : Step} {flight : List Mail} {x : Node → Seat} {l₁ : State}
  (O : Once m F left pin o s n flight x l₁)
include O

theorem image : s.called.image = s.before.image := by obtain ⟨_, T, _⟩ := O.handled; exact T.still.1
theorem nodes : s.after.image.nodes.val = s.before.image.nodes.val := by change s.called.image.nodes.val = _; rw [O.image]

theorem rows {k : Node} (mem : k ∈ s.before.image.nodes.val) (ne : k ≠ n) : lines s.after k = lines s.before k ∧ ∀ q, serves s.after k q = serves s.before k q := by
  obtain ⟨_, T, _⟩ := O.handled
  have same := elsewhere T (O.apart k mem ne) fun host none' => by
    obtain ⟨a, there⟩ := Option.ne_none_iff_exists'.mp (O.whole.seated k mem host)
    cases none'.symm.trans ((O.whole.part k mem).hosts a there)
  exact same

/-- An event for another LP, or that is no timeout, is still pending after the step. -/
theorem stays {e : Event} (mem : e ∈ s.pending) (ne : e ≠ project m s.parent) (other : e.kind = .retransmissionTimeout → e.target ≠ n.id.val) :
    e ∈ s.timers.foldr withdraw (s.pending.erase (project m s.parent)) :=
  withdraw_keeps ((List.mem_erase_of_ne ne).mpr mem) fun k t h => by rw [O.passes.timers t h, ← O.owner]; exact other k

omit O in
theorem next_mem {e : Event} : e ∈ s.next m ↔ e ∈ s.children.map (project m) ∨ e ∈ s.timers.foldr withdraw (s.pending.erase (project m s.parent)) := mem_settle

theorem old {e : Event} (mem : e ∈ s.timers.foldr withdraw (s.pending.erase (project m s.parent))) : e ∈ s.pending ∧ e ≠ project m s.parent := by
  have := (withdraw_sub _ _).subset mem
  exact ⟨List.mem_of_mem_erase this, fun eq => ((canonicalPending_nodup O.settled.order).mem_erase_iff.mp this).1 eq⟩

/-- A child is a new event. -/
theorem fresh {e : Event} (mem : e ∈ s.children.map (project m)) : e ∉ s.timers.foldr withdraw (s.pending.erase (project m s.parent)) :=
  fun old => (settle_new O.after.order).2 e mem e old rfl

omit O in
theorem brings_kind {e : Event} (is : Brings left e) : e.kind ≠ .retransmissionTimeout := by
  rcases is with h | h | h
  · simp [h]
  · simp [h]
  · simp [h.1]

/-- A place of a packet lasts, but for the queue of `n` and the event itself. -/
theorem lasts {q : Nat} {t : Place} (is : At left s.before s.pending q t) (line : t ≠ .line n.id.val) (way : t ≠ .way (project m s.parent)) :
    At left s.after (s.next m) q t := by
  cases t with
  | line i =>
    obtain ⟨k, mem, rfl, inside⟩ := is
    exact ⟨k, O.nodes ▸ mem, rfl, (O.rows mem fun eq => line (by rw [eq])).1 ▸ inside⟩
  | way e =>
    obtain ⟨mem, brings, same⟩ := is
    exact ⟨next_mem.mpr (.inr (O.stays mem (fun eq => way (by rw [eq])) fun k => absurd k (brings_kind brings))), brings, same⟩
  | left => exact is

/-- Where a packet is after the step: in the queue of `n`, on the way with a child, or where it was. -/
theorem comes {q : Nat} {t : Place} (is : At left s.after (s.next m) q t) : t = .line n.id.val ∨ (∃ b ∈ s.children, t = .way (project m b) ∧ b.payload.val = q) ∨
    At left s.before s.pending q t ∧ t ≠ .way (project m s.parent) := by
  cases t with
  | line i =>
    obtain ⟨k, mem, rfl, inside⟩ := is
    rw [O.nodes] at mem
    by_cases eq : k = n
    · exact .inl (by rw [eq])
    · exact .inr (.inr ⟨⟨k, mem, rfl, (O.rows mem eq).1 ▸ inside⟩, nofun⟩)
  | way e =>
    obtain ⟨mem, brings, same⟩ := is
    rcases next_mem.mp mem with mem | mem
    · obtain ⟨b, inside, rfl⟩ := List.mem_map.mp mem
      exact .inr (.inl ⟨b, inside, rfl, same⟩)
    · obtain ⟨mem, ne⟩ := O.old mem
      exact .inr (.inr ⟨⟨mem, brings, same⟩, fun eq => ne (Place.way.inj eq)⟩)
  | left => exact .inr (.inr ⟨is, nofun⟩)

/-- The place of a packet that the call owns. -/
theorem own_place {q : Nat} (brings : Brings left (project m s.parent)) (eq : q = s.parent.payload.val) : At left s.before s.pending q (.way (project m s.parent)) :=
  ⟨O.due, brings, eq.symm⟩

/-- A packet that waited at `n` or is new was at no other place. -/
theorem stamps {q : Nat} (from' : (q ∈ waiting (x n).state ∨ q ∈ queued (x n).state) ∨ packets s.before q = none) {p : Place} (is : At left s.before s.pending q p) : p = .line n.id.val := by
  rcases from' with waits | new
  · exact O.settled.one q _ _ is ⟨n, O.member, rfl, Part.lined (O.whole.part n O.member) waits⟩
  · obtain ⟨_, here, _⟩ := O.settled.stored q _ is
    cases new.symm.trans here

/-- The worker counts the transmissions of its LP after the call. -/
theorem counts (q : Nat) : sent (packets l₁ q) = serves s.after n q := by
  classical
  obtain ⟨A, T, _, owns, _, ends, _⟩ := O.handled
  cases there : packets s.called q with
  | none =>
    have none' : packets l₁ q = none := by
      cases h : packets l₁ q with
      | none => rfl
      | some y => obtain ⟨_, no, _⟩ := (T.held q).copy y h; cases there.symm.trans no
    rw [none']
    by_contra busy
    replace busy : serves s.called n q ≠ 0 := fun zero => busy zero.symm
    have was : serves s.before n q ≠ 0 := fun zero => O.passes.starts q zero busy there
    have stored : packets s.before q ≠ none := fun no => by
      have := O.whole.counts n O.member q
      cases h : packets (x n).state q with
      | none => rw [h] at this; exact was this.symm
      | some y => obtain ⟨_, no', _⟩ := ((O.whole.part n O.member).held q).copy y h; cases no.symm.trans no'
    have foreign : ¬A q := fun own => by
      obtain ⟨brings, eq⟩ := (owns q).mp own
      exact was (eq ▸ O.settled.quiet _ O.due (brings.imp_right fun h => h.imp_right And.left) n O.member (.inl (congrArg UScalar.val O.owner)))
    obtain ⟨z, was'⟩ := Option.ne_none_iff_exists'.mp stored
    rcases (T.moved q).other foreign z was' with ⟨end', _⟩ | ⟨_, some', _⟩
    · obtain ⟨kind', rfl⟩ := ends q end'
      exact busy (O.passes.ends (kind_injective kind'))
    · cases there.symm.trans some'
  | some z =>
  have one := O.whole.counted O.settled q
  have two := O.after.counted q z there
  rw [O.nodes] at two
  have split : ∀ f : Node → Nat, f n + ((s.before.image.nodes.val.erase n).map f).sum = (s.before.image.nodes.val.map f).sum := fun f => List.sum_map_erase f O.member
  have rest : (s.before.image.nodes.val.erase n).map (fun k => serves s.after k q) = (s.before.image.nodes.val.erase n).map fun k => serves s.before k q :=
    List.map_congr_left fun k mem => (O.rows (List.mem_of_mem_erase mem) fun eq => (O.ids.mem_erase_iff.mp mem).1 eq).2 q
  rw [← split fun k => serves s.after k q, rest] at two
  rw [← split fun k => serves s.before k q] at one
  have three := (T.moved q).count
  have four := O.whole.counts n O.member q
  replace two : sent (packets s.called q) = _ := (by rw [there]; rfl : sent (packets s.called q) = z.resident.transmitters).trans two
  change sent (packets s.called q) + sent (packets (x n).state q) = sent (packets s.before q) + sent (packets l₁ q) at three
  omega

/-- **After the call, a copy that `n` does not transmit has a reason**, or a child takes it to another LP. -/
theorem reason {q : Nat} (idle : Idle l₁ q) : ∃ t, At left s.after (s.next m) q t ∧ (Here m (pin n) flight n q t ∨ ∃ b ∈ s.sent, t = .way (project m b) ∧ b.payload.val = q) := by
  obtain ⟨A, T, _, owns, _⟩ := O.handled
  obtain ⟨y, here, zero⟩ := idle
  obtain ⟨z, there, C⟩ := (T.held q).copy y here
  obtain ⟨t, is⟩ := O.after.every q z there (C.exact zero).2
  refine ⟨t, is, ?_⟩
  rcases O.comes is with rfl | ⟨b, mem, rfl, same⟩ | ⟨was, ne⟩
  · exact .inl rfl
  · by_cases mine : b.target = s.parent.target
    · refine .inl ⟨congrArg UScalar.val (mine.trans O.owner.symm), fun inside => ?_⟩
      obtain ⟨f, mem', eq⟩ := List.mem_map.mp inside
      have flies := O.whole.flies.2 f mem'
      refine O.fresh (List.mem_map_of_mem mem) (eq ▸ O.stays flies.1 (fun eq' => O.merged (eq' ▸ List.mem_map_of_mem mem')) fun k => ?_)
      rw [show (f.shown m).kind = kind f.event.kind from rfl, flies.2.1] at k; cases k
    · exact .inr ⟨b, List.mem_filter.mpr ⟨mem, by simpa using mine⟩, rfl, same⟩
  · obtain ⟨z₀, was', alive⟩ := O.settled.stored q t was
    have foreign : ¬A q := fun own => by
      obtain ⟨brings, eq⟩ := (owns q).mp own
      exact ne (O.settled.one q _ _ was (O.own_place brings eq))
    obtain ⟨y₀, here', _, idle⟩ := (T.moved q).was foreign z₀ was' alive y here
    obtain ⟨t', is', at'⟩ := O.whole.reason n O.member q ⟨y₀, here', idle zero⟩
    rw [O.settled.one q _ _ was is']; exact .inl at'

/-- **After the call, `n` has each packet that one of its events brings.** The packet waited at `n`, or it was there with an older event, or it is new, or the call owns it. -/
theorem brought {e : Event} (mem : e ∈ s.next m) (own : e.target = n.id.val) (out : e ∉ flight.map (Mail.shown m)) (brings : Brings left e) : packets l₁ e.payload ≠ none := by
  obtain ⟨A, T, _, owns, _, ends, _⟩ := O.handled
  have way : At left s.after (s.next m) e.payload (.way e) := ⟨mem, brings, rfl⟩
  obtain ⟨z, there, alive⟩ := O.after.stored _ _ way
  change packets s.called _ = some z at there
  have mine : ∀ {e'}, e' ∈ s.pending → e'.target = n.id.val → e' ∉ flight.map (Mail.shown m) → Brings left e' → packets (x n).state e'.payload ≠ none := fun mem' own' out' =>
    O.whole.brought n O.member _ (by rw [O.whole.events n O.member]; exact List.mem_filter.mpr ⟨mem', decide_eq_true ⟨own', out'⟩⟩)
  by_cases taken : A e.payload
  · obtain ⟨b, eq⟩ := (owns _).mp taken
    exact (T.moved _).holds taken (eq ▸ mine O.due (congrArg UScalar.val O.owner.symm) O.merged b) z there alive
  have kept : ∀ {y₀}, packets (x n).state e.payload = some y₀ → y₀.resident.transmitters = 0 → packets l₁ e.payload ≠ none := fun here zero => by
    obtain ⟨_, at', _⟩ := (T.moved _).stays taken _ here zero; rw [at']; nofun
  -- An event that was there has its packet at `n`, and `n` does not transmit it.
  have old : e ∈ s.timers.foldr withdraw (s.pending.erase (project m s.parent)) → packets l₁ e.payload ≠ none := fun is => by
    have was := (O.old is).1
    obtain ⟨y₀, here⟩ := Option.ne_none_iff_exists'.mp (mine was own out brings)
    refine kept here ?_
    have count := O.whole.counts n O.member e.payload
    rw [here, O.settled.quiet e was (brings.imp_right fun h => h.imp_right And.left) n O.member (.inl own.symm)] at count
    exact count
  rcases next_mem.mp mem with child | is
  swap
  · exact old is
  cases was : packets s.before e.payload with
  | none =>
    obtain ⟨_, at', _⟩ := (T.moved _).comes taken was z there
    rw [at']; nofun
  | some z₀ =>
  cases dead : z₀.resident.terminal with
  | true =>
    rcases (T.moved _).other taken z₀ was with ⟨end', _⟩ | ⟨_, there', _, _, same⟩
    · obtain ⟨b, inside, rfl⟩ := List.mem_map.mp child
      have ready := O.passes.wakes (kind_injective (ends _ end').1) b inside
      unfold Brings at brings
      simp [project, wire, ready, kind] at brings
    · cases there.symm.trans there'; rw [same, dead] at alive; cases alive
  | false =>
  -- The packet waited here before the call.
  obtain ⟨t, is⟩ := O.settled.every _ z₀ was dead
  have line : t = .line n.id.val := by
    by_contra no
    by_cases way' : t = .way (project m s.parent)
    · subst way'; exact taken ((owns _).mpr ⟨is.2.1, is.2.2.symm⟩)
    · obtain rfl := O.after.one _ _ _ (O.lasts is no way') way
      exact O.fresh child (O.stays is.1 (fun eq => way' (by rw [eq])) fun k => absurd k (Once.brings_kind brings))
  subst line
  obtain ⟨k, mem', same, waits⟩ := is
  obtain rfl : k = n := by_contra fun ne => (O.apart k mem' ne).1 (UScalar.eq_of_val_eq same.symm)
  have P := O.whole.part k mem'
  cases i : k.kind with
  | Host =>
    obtain ⟨a, seat⟩ := Option.ne_none_iff_exists'.mp (O.whole.seated k mem' i)
    simp only [lines, i, seat_state (P.hosts a seat), Option.elim_some] at waits
    obtain ⟨_, _, _, here, zero, _⟩ := (P.held _).waits (show e.payload ∈ waiting (x k).state by rw [waiting, seat]; exact waits)
    exact kept here zero
  | Switch =>
    cases state : vec (x k).state.switch_states 0 with
    | some w =>
      simp only [lines, i, P.switches w state, Option.elim_some] at waits
      obtain ⟨_, here, zero⟩ := P.rests _ (show e.payload ∈ queued (x k).state by rw [queued, state]; exact waits)
      exact kept here zero
    | none =>
      -- The worker has no state for this switch, so the call does not change it.
      have table : vec s.called.switch_states (home k).val = vec s.before.switch_states (home k).val := T.switches.other _ (.inr state)
      have still : e.payload ∈ lines s.after k := by
        simp only [lines, i] at waits ⊢
        rw [show vec s.after.switch_states (home k).val = _ from table]; exact waits
      cases O.after.one _ _ _ (show At left s.after (s.next m) e.payload (.line k.id.val) from ⟨k, O.nodes ▸ mem', rfl, still⟩) way

/-- **The packet of an event for another LP is the same in both engines.** -/
theorem exact {b : Raw} (mem : b ∈ s.sent) {y : Entry} (here : packets l₁ b.payload.val = some y) :
    ∃ z, packets s.called b.payload.val = some z ∧ z.descriptor = y.descriptor ∧ z.resident.terminal = false := by
  obtain ⟨A, T, _, owns, _, ends, stamped⟩ := O.handled
  have inside := (List.mem_filter.mp mem).1
  have way : At left s.after (s.next m) b.payload.val (.way (project m b)) :=
    ⟨next_mem.mpr (.inl (List.mem_map_of_mem inside)), .inl (congrArg kind (O.passes.crosses b mem).1), rfl⟩
  obtain ⟨z, there, alive⟩ := O.after.stored _ _ way
  refine ⟨z, there, ?_, alive⟩
  change packets s.called _ = some z at there
  obtain ⟨z', there', C⟩ := (T.held _).copy y here
  obtain rfl := Option.some.inj (there.symm.trans there')
  by_cases zero : y.resident.transmitters = 0
  · exact (C.exact zero).1
  have foreign : ¬A b.payload.val := fun own => zero ((T.moved _).idle own y here)
  by_cases new : A.stamped b.payload.val
  · exact ((stamped _ new).2.2.2 _ _ there here).symm
  cases was : packets s.before b.payload.val with
  | none =>
    obtain ⟨y', here', eq⟩ := (T.moved _).comes foreign was z there
    cases here.symm.trans here'; exact eq.symm
  | some z₀ =>
  cases dead : z₀.resident.terminal with
  | true =>
    rcases (T.moved _).other foreign z₀ was with ⟨end', _⟩ | ⟨z', there', _, _, same⟩
    · cases (O.passes.crosses b mem).1.symm.trans (O.passes.wakes (kind_injective (ends _ end').1) b inside)
    · cases there.symm.trans there'; rw [same, dead] at alive; cases alive
  | false =>
  obtain ⟨y₀, here₀, eq, _⟩ := (T.moved _).was foreign z₀ was dead y here
  rcases (T.moved _).other foreign z₀ was with ⟨_, _, no⟩ | ⟨z', there', eq', _⟩
  · rw [dead] at no; cases no
  cases there.symm.trans there'
  replace eq := eq new; replace eq' := eq' new
  -- The packet waited here before the call.
  obtain ⟨t, is⟩ := O.settled.every _ z₀ was dead
  have line : t = .line n.id.val := by
    by_contra no
    by_cases way' : t = .way (project m s.parent)
    · subst way'; exact foreign ((owns _).mpr ⟨is.2.1, is.2.2.symm⟩)
    · obtain rfl := O.after.one _ _ _ (O.lasts is no way') way
      obtain ⟨pending, _⟩ := is
      exact O.fresh (List.mem_map_of_mem inside) (O.stays pending (fun eq => way' (by rw [eq])) fun k => by
        rw [show (project m b).kind = kind b.kind from rfl, (O.passes.crosses b mem).1] at k; cases k)
  subst line
  obtain ⟨k, mem', same, waits⟩ := is
  obtain rfl : k = n := by_contra fun ne => (O.apart k mem' ne).1 (UScalar.eq_of_val_eq same.symm)
  have none' := O.whole.counts k mem' b.payload.val
  rw [O.settled.rests k mem' _ waits, here₀] at none'
  obtain ⟨_, at', C₀⟩ := ((O.whole.part k mem').held _).copy y₀ here₀
  cases was.symm.trans at'
  exact eq'.trans ((C₀.exact none').1.trans eq.symm)

/-- The other LPs keep their part of the serial state. -/
theorem others {k : Node} (mem : k ∈ s.before.image.nodes.val) (ne : k ≠ n) : Part k s.called (x k).state := by
  classical
  obtain ⟨A, T, _, owns, first, _, stamped⟩ := O.handled
  have busy : ∀ q, A q → ∀ y, packets (x k).state q = some y → y.resident.transmitters ≠ 0 := fun q own y here zero => by
    obtain ⟨brings, eq⟩ := (owns q).mp own
    obtain ⟨t, is, at'⟩ := O.whole.reason k mem q ⟨y, here, zero⟩
    rw [← O.settled.one q _ _ (O.own_place brings eq) is] at at'
    exact (O.apart k mem ne).1 (O.owner.trans (UScalar.eq_of_val_eq at'.1))
  refine T.keeps (O.whole.part k mem) (O.apart k mem ne) (fun q => ?_) busy (fun q new => ?_) O.settled.single fun q new => ?_
  · have one := O.whole.counted O.settled q
    rw [← List.sum_map_erase (fun k => serves s.before k q) O.member] at one
    rw [← List.sum_map_erase (fun k => serves s.before k q) ((List.mem_erase_of_ne ne).mpr mem)] at one
    rw [O.whole.counts k mem, O.whole.counts n O.member]
    change _ ≤ sent (packets s.before q)
    omega
  · by_contra some'
    obtain ⟨y, here⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨own, other⟩ := first q new
    obtain ⟨brings, eq⟩ := (owns q).mp own
    have none' := O.settled.quiet _ O.due (brings.imp_right fun h => h.imp_right And.left) k mem (.inr other)
    have count := O.whole.counts k mem q
    rw [eq] at count
    rw [none', ← eq, here] at count
    exact busy q own y here count
  · intro y here
    obtain ⟨due, from', writes, _⟩ := stamped q new
    -- The packet is at `n`. So another worker has it only while it transmits it.
    have busy' : y.resident.transmitters ≠ 0 := fun zero => by
      obtain ⟨t, is', at'⟩ := O.whole.reason k mem q ⟨y, here, zero⟩
      rw [O.stamps from' is'] at at'
      exact (O.apart k mem ne).1 (UScalar.eq_of_val_eq at')
    have waits := Part.lined (O.whole.part n O.member) (from'.resolve_right fun absent => by
      obtain ⟨_, there, _⟩ := ((O.whole.part k mem).held q).copy y here
      cases absent.symm.trans there)
    refine ⟨busy', fun x₀ x₁ was now => ?_⟩
    cases host : n.kind with
    | Switch => exact O.passes.marks host (kind_injective due) q waits x₀ x₁ was now
    | Host =>
      have zero := O.whole.counts k mem q
      rw [O.passes.alone host (kind_injective due) q waits (writes host).1 (writes host).2 k mem, here] at zero
      exact absurd zero busy'

/-- A pinned packet stays the same in the serial engine. -/
theorem pinned {k : Node} (mem : k ∈ s.before.image.nodes.val) {q : Nat} (pin' : pin k q) :
    ¬(Brings left (project m s.parent) ∧ q = s.parent.payload.val) ∧ picked s.called.spray q = none ∧ ∃ z₀ z, packets s.before q = some z₀ ∧ packets s.called q = some z ∧
      z.descriptor = z₀.descriptor ∧ z₀.resident.terminal = false ∧ z.resident.terminal = false := by
  obtain ⟨A, T, _, owns, first, _, stamped⟩ := O.handled
  obtain ⟨is, bare, _⟩ := O.whole.pins k mem q pin'
  have foreign : ¬(Brings left (project m s.parent) ∧ q = s.parent.payload.val) := fun ⟨brings, eq⟩ => by
    cases O.settled.one q _ _ (O.own_place brings eq) (show At left s.before s.pending q .left from is)
  obtain ⟨z₀, was, alive⟩ := O.settled.stored q .left is
  have still : ∃ z, packets s.called q = some z ∧ z.descriptor = z₀.descriptor ∧ z.resident.terminal = z₀.resident.terminal := by
    rcases (T.moved q).other (fun own => foreign ((owns q).mp own)) z₀ was with ⟨_, _, no⟩ | ⟨z, there, eq, _, same⟩
    · rw [alive] at no; cases no
    · refine ⟨z, there, eq fun new => ?_, same⟩
      cases O.stamps (stamped q new).2.1 (show At left s.before s.pending q .left from is)
  obtain ⟨z, there, eq, same⟩ := still
  refine ⟨foreign, ?_, z₀, z, was, there, eq, alive, same.trans alive⟩
  rcases T.steered.kept q z₀ was with ⟨_, own | ⟨_, at', no⟩⟩ | same | new | ⟨own, _⟩
  · exact absurd ((owns q).mp own) foreign
  · cases was.symm.trans at'; rw [alive] at no; cases no
  · exact same.trans bare
  · exact absurd ((owns q).mp (first q new).1) foreign
  · exact absurd ((owns q).mp own) foreign

/-- A due completion stays due until it runs. On that step its LP
    drops its transmitting copy, so it can have no earlier choice. -/
theorem carry_due {k : Node} {q : Nat} (mem : k ∈ s.before.image.nodes.val)
    (live : k ≠ n ∨ serves s.called n q ≠ 0) (due : CompletionDue s.pending s.before.image.stop_time_ns.val k q) :
    CompletionDue (s.next m) s.before.image.stop_time_ns.val k q := by
  obtain ⟨b, pending, done, target, packet, within, low⟩ := due
  have ne : b ≠ project m s.parent := by
    rintro rfl
    have eq : n.id = k.id := O.owner.trans (UScalar.eq_of_val_eq target)
    have active := live.resolve_left fun diff => (O.apart k mem diff).1 eq
    exact active (packet ▸ O.passes.ends (kind_injective done))
  refine ⟨b, next_mem.mpr (.inr (O.stays pending ne (by rw [done]; nofun))), done, target, packet, within, ?_⟩
  intro c inside
  rcases next_mem.mp inside with child | old
  · obtain ⟨c, emitted, rfl⟩ := List.mem_map.mp child
    exact (low _ O.due).trans (O.passes.later _ emitted)
  · exact low c (O.old old).1

/-- A different worker can fall behind only in the arrival of the
    same packet at the next switch. Its service is then due now. -/
theorem overlap {k : Node} (mem : k ∈ s.before.image.nodes.val) (ne : k ≠ n) {q : Nat}
    (earlier : Earlier s.called.spray (x k).state.spray q) :
    CompletionDue (s.next m) s.before.image.stop_time_ns.val k q := by
  classical
  apply O.carry_due mem (.inl ne)
  by_cases old : Earlier s.before.spray (x k).state.spray q
  · exact O.whole.earlier k mem q old
  have busy := (O.others mem ne).sprays.busy earlier
  obtain ⟨z, stored⟩ := Option.ne_none_iff_exists'.mp (show packets s.before q ≠ none from fun gone =>
    earlier.1 (((O.whole.part k mem).sprays.same q).missing ((O.whole.part k mem).sprays.lack q gone)))
  obtain ⟨A, T, _, owns, first, _⟩ := O.handled
  have own : A q := by
    rcases T.steered.kept q z stored with ⟨alone, _⟩ | same | new | ⟨own, _⟩
    · have total := O.whole.counted O.settled q
      rw [← List.sum_map_erase (fun j => serves s.before j q) O.member,
        ← List.sum_map_erase (fun j => serves s.before j q) ((List.mem_erase_of_ne ne).mpr mem)] at total
      rw [O.whole.counts n O.member] at alone
      rw [O.whole.counts k mem] at busy
      change sent (packets s.before q) ≤ _ at alone
      omega
    · exact (old ⟨earlier.1, fun eq => earlier.2 (eq.trans same.symm)⟩).elim
    · exact (first q new).1
    · exact own
  obtain ⟨brings, eq⟩ := (owns q).mp own
  rw [O.whole.counts k mem, eq] at busy
  rw [eq]
  have remote : (project m s.parent).kind = .remoteArrival := by
    by_contra other
    exact busy (O.settled.quiet _ O.due (brings.imp_right fun h => h.imp_right And.left) k mem (.inr other))
  exact O.passes.overlap (kind_injective remote) k mem busy

/-- The pending events of another LP are the same after the step. -/
theorem other_events {k : Node} (mem : k ∈ s.before.image.nodes.val) (ne : k ≠ n) {fs : List Mail} (sends : fs.map Mail.event = s.sent) :
    here m (s.next m) (flight ++ fs) k = here m s.pending flight k := by
  have target : ∀ {e : Event}, e.target = k.id.val → e.target ≠ n.id.val := fun eq eq' => (O.apart k mem ne).1 (UScalar.eq_of_val_eq (eq'.symm.trans eq))
  refine same_events (O.after.order.filter _) (O.settled.order.filter _) fun e => ?_
  simp only [here, List.mem_filter, decide_eq_true_eq, List.map_append, List.mem_append, not_or]
  constructor
  · rintro ⟨mem', home, out, new⟩
    rcases next_mem.mp mem' with child | old
    · obtain ⟨b, inside, rfl⟩ := List.mem_map.mp child
      refine absurd ?_ new
      have : b ∈ fs.map Mail.event := sends ▸ List.mem_filter.mpr ⟨inside, by
        simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        exact fun eq => target home (congrArg UScalar.val (eq.trans O.owner.symm))⟩
      obtain ⟨f, there, rfl⟩ := List.mem_map.mp this
      exact List.mem_map_of_mem there
    · exact ⟨(O.old old).1, home, out⟩
  · rintro ⟨mem', home, out⟩
    have stays := O.stays mem' (fun eq => target home (eq ▸ congrArg UScalar.val O.owner.symm)) fun _ => target home
    refine ⟨next_mem.mpr (.inr stays), home, out, fun inside => ?_⟩
    obtain ⟨f, there, rfl⟩ := List.mem_map.mp inside
    have : f.event ∈ s.sent := sends ▸ List.mem_map_of_mem there
    exact O.fresh (List.mem_map_of_mem (List.mem_filter.mp this).1) stays

/-- The pending events of `n` after the step are those that its worker has after the turn. -/
theorem own_events {fs : List Mail} (sends : fs.map Mail.event = s.sent) :
    settle m (s.children.filter fun b => b.target = n.id) s.timers ((x n).events.erase (project m s.parent)) = here m (s.next m) (flight ++ fs) n := by
  have home : (project m s.parent).target = n.id.val := congrArg UScalar.val O.owner.symm
  have apart' : ∀ {e : Event}, e ∈ flight.map (Mail.shown m) → e ∈ s.timers.foldr withdraw (s.pending.erase (project m s.parent)) ∧ e.kind ≠ .retransmissionTimeout := fun {e} inside => by
    obtain ⟨f, mem, rfl⟩ := List.mem_map.mp inside
    have flies := O.whole.flies.2 f mem
    have kind' : (f.shown m).kind ≠ .retransmissionTimeout := by rw [show (f.shown m).kind = kind f.event.kind from rfl, flies.2.1]; simp [kind]
    exact ⟨O.stays flies.1 (fun eq => O.merged (eq ▸ inside)) fun k => absurd k kind', kind'⟩
  have rest : s.timers.foldr withdraw ((x n).events.erase (project m s.parent)) =
      (s.timers.foldr withdraw (s.pending.erase (project m s.parent))).filter fun e => e.target = n.id.val ∧ e ∉ flight.map (Mail.shown m) := by
    rw [O.whole.events n O.member, here, List.erase_eq_eraseP, List.erase_eq_eraseP, ← filter_eraseP _ fun e _ is => ?_, withdraw_filter]
    · intro t mem e _ kind' same
      simp only [decide_eq_true_eq]
      exact ⟨same.trans (congrArg UScalar.val ((O.passes.timers t mem).trans O.owner.symm)), fun inside => (apart' inside).2 kind'⟩
    · obtain rfl : project m s.parent = e := by simpa using is
      simp only [decide_eq_true_eq]; exact ⟨home, O.merged⟩
  obtain ⟨once, new⟩ := settle_new O.after.order
  have order : CanonicalPending (s.timers.foldr withdraw (s.pending.erase (project m s.parent))) :=
    O.settled.order.sublist ((withdraw_sub _ _).trans List.erase_sublist)
  have sub : ((s.children.filter fun b => b.target = n.id).map (project m)).Sublist (s.children.map (project m)) := List.filter_sublist.map _
  refine same_events ?_ (O.after.order.filter _) fun e => ?_
  · unfold settle; rw [rest]
    exact canonicalPending_insertEvents _ _ (order.filter _) ((sub.map _).nodup once) fun c mem e other =>
      new c (sub.subset mem) e (List.mem_of_mem_filter other)
  · rw [mem_settle, rest]
    simp only [here, List.mem_filter, decide_eq_true_eq, List.map_append, List.mem_append, not_or, List.mem_map, next_mem]
    constructor
    · rintro (⟨b, ⟨inside, own⟩, rfl⟩ | ⟨mem, target, out⟩)
      · refine ⟨.inl ⟨b, inside, rfl⟩, congrArg UScalar.val own, fun was => ?_, fun ⟨f, mem, eq⟩ => ?_⟩
        · exact O.fresh (List.mem_map_of_mem inside) (apart' (List.mem_map.mpr was)).1
        · have : f.event ∈ s.sent := sends ▸ List.mem_map_of_mem mem
          have ne := (List.mem_filter.mp this).2
          simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at ne
          rw [project_injective eq] at ne; exact ne (own.trans O.owner)
      · refine ⟨.inr mem, target, out, fun ⟨f, inside, eq⟩ => ?_⟩
        have : f.event ∈ s.sent := sends ▸ List.mem_map_of_mem inside
        subst eq; exact O.fresh (List.mem_map_of_mem (List.mem_filter.mp this).1) mem
    · rintro ⟨⟨b, inside, rfl⟩ | mem, target, out, _⟩
      · exact .inl ⟨b, ⟨inside, UScalar.eq_of_val_eq target⟩, rfl⟩
      · exact .inr ⟨mem, target, out⟩

open Classical in
/-- The records of the step. -/
theorem records {y : Seat} (wrote : ∀ es, Changed es (x n).state l₁ → Changed es (x n).state y.state) : Kept o s.after (Function.update x n y) := by
  obtain ⟨A, T, _⟩ := O.handled
  obtain ⟨all, all', one, alike, inside, each⟩ := O.whole.books
  obtain ⟨es, fs, alike', two, three, _⟩ := T.books
  refine ⟨all ++ es.map (n, ·), all' ++ fs.map (n, ·), ?_, List.rel_append alike ?_, fun c mem => ?_, fun k mem => ?_⟩
  · rw [List.map_append, List.map_map]
    have both : Changed es s.before s.after := two
    exact one.trans (by simpa [Function.comp_def] using both)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact alike'.imp fun _ _ same => ⟨rfl, same⟩
  · rw [O.nodes]
    rcases List.mem_append.mp mem with mem | mem
    · exact inside c mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; exact O.member
  · rw [O.nodes] at mem
    rw [List.filter_append, List.map_append]
    by_cases eq : k = n
    · subst eq; rw [Function.update_self]
      refine (each k mem).trans ?_
      rw [List.filter_eq_self.mpr (by simp), List.map_map]
      exact wrote _ (by simpa [Function.comp_def] using three)
    · have none' : (fs.map (n, ·)).filter (·.1 = k) = [] := by simpa [List.filter_eq_nil_iff] using fun _ _ => Ne.symm eq
      rw [Function.update_of_ne eq, none', List.map_nil, List.append_nil]
      exact each k mem

open Classical in
/-- **The step.** `l₁` is the state of the worker after the handler, and `l₂` the one after the pinned packet of the event is back. -/
theorem turn {y : Seat} {l₂ : State} {kept : Option event.PayloadId} {fs : List Mail}
    (back : pin n s.parent.payload.val ∧ (∃ d, kept = some d.id ∧ (Stored (x n).state → ∃ z, packets (x n).state s.parent.payload.val = some z ∧ z.descriptor = d) ∧
        Puts l₁ l₂ d) ∨ ¬pin n s.parent.payload.val ∧ kept = none ∧ l₂ = l₁)
    (hands : Hands S kept (untimed l₂) s.sent fs y.state) (off : S = false → s.called.spray = none)
    (events : y.events = settle m (s.children.filter fun b => b.target = n.id) l₂.superseded_timers.val ((x n).events.erase (project m s.parent))) :
    Whole m left pin o s.after (s.next m) (flight ++ fs) (Function.update x n y) := by
  obtain ⟨A, T, over, owns, first, _, stamped⟩ := id O.handled
  have P₁ : Part n s.called l₁ := T.part over
  -- The pinned packet comes back under its own number.
  replace back : pin n s.parent.payload.val ∧ kept = some s.parent.payload ∧ (∃ z, packets (x n).state s.parent.payload.val = some z ∧ Puts l₁ l₂ z.descriptor) ∨
      ¬pin n s.parent.payload.val ∧ kept = none ∧ l₂ = l₁ := back.imp_left fun ⟨is, d, eq, look, put⟩ => by
    obtain ⟨z, here, rfl⟩ := look (O.whole.part n O.member).lstore
    exact ⟨is, eq.trans (congrArg some (UScalar.eq_of_val_eq (Part.named (O.whole.part n O.member) here))), z, here, put⟩
  have timers : l₁.superseded_timers.val = s.timers := by
    obtain ⟨rows, one, two⟩ := T.timers
    rw [O.settled.clean] at one; rw [O.whole.clean n O.member] at two
    exact two.trans one.symm
  -- An event for another LP brings its packet there, and the packet is nowhere else.
  have way : ∀ b ∈ s.sent, At left s.after (s.next m) b.payload.val (.way (project m b)) := fun b mem =>
    ⟨next_mem.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mp mem).1)), .inl (congrArg kind (O.passes.crosses b mem).1), rfl⟩
  have unpinned : ∀ b ∈ s.sent, ∀ k ∈ s.before.image.nodes.val, ¬pin k b.payload.val := fun b mem k inside is => by
    cases O.after.one _ _ _ (way b mem) (show At left s.after (s.next m) b.payload.val .left from (O.whole.pins k inside _ is).1)
  have free : ∀ b ∈ s.sent, kept ≠ some b.payload := fun b mem eq => by
    rcases back with ⟨is, eq', _⟩ | ⟨_, eq', _⟩
    · exact unpinned b mem n O.member (Option.some.inj (eq'.symm.trans eq) ▸ is)
    · cases eq'.symm.trans eq
  -- The packet of the event is back, if it is pinned.
  have view : (∀ q z, packets l₁ q = some z → packets l₂ q = some z) ∧ (∀ q z, packets l₂ q = some z → packets l₁ q = some z ∨
      packets l₁ q = none ∧ pin n q ∧ q = s.parent.payload.val ∧ z.resident.transmitters = 0 ∧ ∃ z', packets (x n).state q = some z' ∧ z.descriptor = z'.descriptor) ∧
      (pin n s.parent.payload.val → packets l₂ s.parent.payload.val ≠ none) ∧ Part n s.called l₂ ∧ l₂ = { l₁ with packets := l₂.packets } := by
    rcases back with ⟨is, _, z, here, put⟩ | ⟨no, _, rfl⟩
    · have key : z.descriptor.id.val = s.parent.payload.val := Part.named (O.whole.part n O.member) here
      obtain ⟨_, bare, z₀, z₁, was, there, eq, _, alive⟩ := O.pinned O.member is
      obtain ⟨_, _, z', here', same⟩ := O.whole.pins n O.member _ is
      cases here.symm.trans here'
      have P₂ := Part.puts P₁ put ⟨z₁, key ▸ there, eq.trans (same _ was).symm, alive⟩ fun _ => key ▸ bare
      obtain ⟨ps, rfl, does⟩ := put
      obtain ⟨_, now, _⟩ := does P₁.lstore
      have now : ∀ q, packets { l₁ with packets := ps } q = _ := now
      refine ⟨fun q u at' => by rw [now, ite_eq_right (by simp [at']), at'], fun q u at' => ?_, fun _ => ?_, P₂, rfl⟩
      · rw [now] at at'; split at at'
        · next new => cases at'; exact .inr ⟨new.2, new.1 ▸ key ▸ is, new.1.trans key, rfl, z, new.1 ▸ key ▸ here, rfl⟩
        · exact .inl at'
      · rw [now]; split
        · simp
        · next old => exact fun none' => old ⟨key.symm, none'⟩
    · exact ⟨fun _ _ => id, fun _ _ => .inl, fun is => absurd is no, P₁, rfl⟩
  obtain ⟨up, down, present, P₂, frame₂⟩ := view
  have count₂ : ∀ q, sent (packets l₂ q) = sent (packets l₁ q) := fun q => by
    cases h : packets l₂ q with
    | none =>
      cases h' : packets l₁ q with
      | none => rfl
      | some z => rw [up q z h'] at h; cases h
    | some z =>
      rcases down q z h with same | ⟨none', _, _, zero, _⟩
      · rw [same]
      · rw [none']; exact zero
  have zero₂ : ∀ {q}, Idle l₂ q → serves s.called n q = 0 := fun {q} ⟨z, at', zero⟩ => by
    have := O.counts q
    rw [← count₂, at'] at this
    exact this.symm.trans zero
  have P₃ : Part n s.after (untimed l₂) := { P₂ with }
  have current (b : Raw) (mem : b ∈ s.sent) : ¬Earlier s.after.spray (untimed l₂).spray b.payload.val := by
    intro old
    have live : picked s.called.spray b.payload.val ≠ none :=
      fun none' => old.1 ((P₃.sprays.same _).missing none')
    have due := O.passes.ordered (O.passes.carries b mem live)
    rw [frame₂] at old
    exact due n _ (O.whole.earlier n O.member _ (T.prior _ old))
  obtain ⟨final, frame, keeps, gone, mails⟩ := hands.gives P₃ off current (fun b mem inside => by
      cases O.after.one _ _ _ (way b mem) (show At left s.after (s.next m) b.payload.val (.line n.id.val) from ⟨n, O.nodes ▸ O.member, rfl, inside⟩))
    fun b mem idle => (O.passes.crosses b mem).2 (zero₂ idle)
  have sends := hands.sends
  have stay : ∀ q z, packets l₂ q = some z → pin n q → packets y.state q = some z := fun q z at' is => by
    rcases keeps q with same | ⟨_, _, ⟨b, mem, eq⟩, _⟩
    · exact same.trans at'
    · exact absurd (eq ▸ is) (unpinned b mem n O.member)
  refine ⟨fun k mem => ?_, fun k mem host => ?_, fun k mem => ?_, fun k mem => ?_, fun k mem q => ?_, fun k mem q idle => ?_, fun k mem e there brings => ?_, fun k mem q is => ?_, ⟨?_, fun f mem => ?_⟩, ?_, fun k mem q old => ?_, fun i out => ?_⟩
  all_goals try rw [O.nodes] at mem
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self]; exact final
    · rw [Function.update_of_ne eq]; exact { O.others mem eq with }
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self, show y.state.hosts = l₁.hosts by rw [frame, frame₂]; rfl]
      exact fun no => O.whole.seated k mem host (T.hosts.same.mp no)
    · rw [Function.update_of_ne eq]; exact O.whole.seated k mem host
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self, frame]; rfl
    · rw [Function.update_of_ne eq]; exact O.whole.clean k mem
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self, events, show l₂.superseded_timers.val = s.timers by rw [frame₂]; exact timers]
      exact O.own_events sends
    · rw [Function.update_of_ne eq, O.whole.events k mem]; exact (O.other_events mem eq sends).symm
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self, ← O.counts q, ← count₂]
      rcases keeps q with same | ⟨none', ⟨z, at', zero⟩, _⟩
      · rw [same]; rfl
      · rw [none', show packets l₂ q = some z from at']; exact zero.symm
    · rw [Function.update_of_ne eq, O.whole.counts k mem, (O.rows mem eq).2]
  · have wider : ∀ {k : Node} {t : Place}, At left s.after (s.next m) q t → Here m (pin k) flight k q t → (∀ b ∈ s.sent, t = .way (project m b) → b.target ≠ k.id) →
        Here m (pin k) (flight ++ fs) k q t := fun {k t} is at' other => by
      cases t with
      | line i => exact at'
      | left => exact at'
      | way e =>
        refine ⟨at'.1, fun inside => ?_⟩
        rw [List.map_append, List.mem_append] at inside
        rcases inside with inside | inside
        · exact at'.2 inside
        · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp inside
          exact other f.event (sends ▸ List.mem_map_of_mem mem) rfl (UScalar.eq_of_val_eq at'.1)
    by_cases eq : k = n
    · subst eq; rw [Function.update_self] at idle
      obtain ⟨z, at', zero⟩ := idle
      have at₂ : packets l₂ q = some z := by
        rcases keeps q with same | ⟨none', _⟩
        · exact same.symm.trans at'
        · cases none'.symm.trans at'
      rcases down q z at₂ with at₁ | ⟨_, is, _⟩
      · obtain ⟨t, is, here' | ⟨b, inside, rfl, eq⟩⟩ := O.reason ⟨z, at₁, zero⟩
        · exact ⟨t, is, wider is here' fun b inside _ own => (List.mem_filter.mp inside).2 |> fun h => by
            simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
            exact h (own.trans O.owner)⟩
        · exact absurd ⟨z, eq ▸ at', zero⟩ (gone b inside (free b inside))
      · exact ⟨.left, (O.whole.pins k mem q is).1, is⟩
    · rw [Function.update_of_ne eq] at idle
      obtain ⟨t, is, at'⟩ := O.whole.reason k mem q idle
      have is' := O.lasts is (fun h => by subst h; exact (O.apart k mem eq).1 (UScalar.eq_of_val_eq at')) fun h => by
        subst h; exact (O.apart k mem eq).1 (O.owner.trans (UScalar.eq_of_val_eq at'.1))
      refine ⟨t, is', wider is' at' fun b inside h => ?_⟩
      subst h
      exact absurd (O.stays is.1 (fun h => (O.apart k mem eq).1 (O.owner.trans (UScalar.eq_of_val_eq ((congrArg Event.target h).symm.trans at'.1)))) fun k => by
        rw [show (project m b).kind = kind b.kind from rfl, (O.passes.crosses b inside).1] at k; cases k) (O.fresh (List.mem_map_of_mem (List.mem_filter.mp inside).1))
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self] at there ⊢
      rw [events, show l₂.superseded_timers.val = s.timers by rw [frame₂]; exact timers, O.own_events sends] at there
      obtain ⟨inside, there⟩ := List.mem_filter.mp there
      simp only [decide_eq_true_eq, List.map_append, List.mem_append, not_or] at there
      obtain ⟨z, at₁⟩ := Option.ne_none_iff_exists'.mp (O.brought inside there.1 there.2.1 brings)
      rcases keeps e.payload with same | ⟨_, _, ⟨b, mem', eq⟩, _⟩
      · rw [same]; exact fun no => nomatch no.symm.trans (up _ z at₁)
      · -- The packet of an event for another LP has no other event.
        have := O.after.one _ _ _ (way b mem') (show At left s.after (s.next m) b.payload.val (.way e) from ⟨inside, brings, eq.symm⟩)
        cases Place.way.inj this
        exact absurd (List.mem_map.mpr (by
          obtain ⟨f, mem, eq⟩ := List.mem_map.mp (sends ▸ mem' : b ∈ fs.map Mail.event)
          exact ⟨f, mem, congrArg (project m) eq⟩)) there.2.2
    · rw [Function.update_of_ne eq] at there ⊢; exact O.whole.brought k mem e there brings
  · obtain ⟨is', _, z', at', same⟩ := O.whole.pins k mem q is
    obtain ⟨foreign, bare, z₀, z₁, was, there, eq', _⟩ := O.pinned mem is
    refine ⟨is', bare, ?_⟩
    have still : ¬A.stamped q := fun new => by cases O.stamps (stamped q new).2.1 (show At left s.before s.pending q .left from is')
    have final' : ∀ u, packets s.called q = some u → z'.descriptor = u.descriptor := fun u h => by
      cases there.symm.trans h; exact (same z₀ was).trans eq'.symm
    by_cases eq : k = n
    · subst eq; rw [Function.update_self]
      suffices ∃ u, packets l₂ q = some u ∧ u.descriptor = z'.descriptor by
        obtain ⟨u, h, d⟩ := this
        exact ⟨u, stay q u h is, fun v h => d.trans (final' v h)⟩
      have alive : z₀.resident.terminal = false := by
        obtain ⟨_, _, w, _, was', _, _, alive, _⟩ := O.pinned mem is
        cases was.symm.trans was'; exact alive
      cases here : packets l₁ q with
      | some u =>
        obtain ⟨w, at₀, d, _⟩ := (T.moved q).was (fun own => foreign ((owns q).mp own)) z₀ was alive u here
        cases at'.symm.trans at₀
        exact ⟨u, up q u here, d still⟩
      | none =>
        have busy : z'.resident.transmitters ≠ 0 := fun zero => by
          obtain ⟨u, no, _⟩ := (T.moved q).stays (fun own => foreign ((owns q).mp own)) z' at' zero
          cases here.symm.trans no
        have out := O.passes.frees q (by rw [← O.whole.counts k mem q, at']; exact busy) (by have := O.counts q; rw [here] at this; exact this.symm)
        obtain ⟨u, h⟩ := Option.ne_none_iff_exists'.mp (present (out ▸ is))
        rcases down _ u h with no | ⟨_, _, _, _, w, at₀, d⟩
        · rw [← out, here] at no; cases no
        · rw [← out] at at₀ h; cases at'.symm.trans at₀; exact ⟨u, h, d⟩
    · rw [Function.update_of_ne eq]; exact ⟨z', at', final'⟩
  · rw [List.map_append, List.nodup_append]
    obtain ⟨once, _⟩ := settle_new O.after.order
    refine ⟨O.whole.flies.1, ?_, fun e old e' new eq => ?_⟩
    · have : fs.map (Mail.shown m) = s.sent.map (project m) := by rw [← sends, List.map_map]; rfl
      rw [this]
      exact .of_map Event.key (((List.filter_sublist.map _).map _).nodup once)
    · subst eq
      obtain ⟨f, mem, eq⟩ := List.mem_map.mp old
      obtain ⟨f', mem', rfl⟩ := List.mem_map.mp new
      have flies := O.whole.flies.2 f mem
      have : f'.event ∈ s.sent := sends ▸ List.mem_map_of_mem mem'
      refine O.fresh (List.mem_map_of_mem (List.mem_filter.mp this).1) (show Mail.shown m f' ∈ _ from eq ▸ O.stays flies.1 (fun h => O.merged (h ▸ List.mem_map_of_mem mem)) fun k => ?_)
      rw [show (f.shown m).kind = kind f.event.kind from rfl, flies.2.1] at k; cases k
  · rcases List.mem_append.mp mem with mem | mem <;> rename f ∈ flight ++ fs => both <;> clear both
    · obtain ⟨pending, arrives, z₀, was, d, alive, choice⟩ := O.whole.flies.2 f mem
      have ne : f.shown m ≠ project m s.parent := fun h => O.merged (h ▸ List.mem_map_of_mem mem)
      have brings : Brings left (f.shown m) := .inl (congrArg kind arrives)
      have foreign : ¬A f.event.payload.val := fun own => by
        obtain ⟨b, eq⟩ := (owns _).mp own
        have := O.settled.one _ _ _ (O.own_place b eq) (show At left s.before s.pending f.event.payload.val (.way (f.shown m)) from ⟨pending, brings, rfl⟩)
        exact ne (Place.way.inj this).symm
      refine ⟨next_mem.mpr (.inr (O.stays pending ne fun k => absurd k (brings_kind brings))), arrives, ?_⟩
      rcases (T.moved _).other foreign z₀ was with ⟨_, _, no⟩ | ⟨z, there, eq, _, same⟩
      · rw [alive] at no; cases no
      · replace eq := eq fun new => by
          cases O.stamps (stamped _ new).2.1 (show At left s.before s.pending f.event.payload.val (.way (f.shown m)) from ⟨pending, brings, rfl⟩)
        refine ⟨z, there, eq.trans d, same.trans alive, choice.trans ?_⟩
        rcases T.steered.kept _ z₀ was with ⟨_, own | ⟨_, h, no⟩⟩ | same | new | ⟨own, _⟩
        · exact absurd own foreign
        · cases was.symm.trans h; rw [alive] at no; cases no
        · exact same.symm
        · exact absurd (first _ new).1 foreign
        · exact absurd own foreign
    · have inside : f.event ∈ s.sent := sends ▸ List.mem_map_of_mem mem
      obtain ⟨choice, z, at', d⟩ := mails f mem
      have at₁ : packets l₁ f.event.payload.val = some z := by
        rcases down _ z at' with h | ⟨_, is, _⟩
        · exact h
        · exact absurd is (unpinned _ inside n O.member)
      obtain ⟨z₁, there, eq, alive⟩ := O.exact inside at₁
      exact ⟨(way _ inside).1, (O.passes.crosses _ inside).1, z₁, there, eq.trans d, alive, choice⟩
  · exact O.records fun es wrote => wrote.frame rfl (by rw [frame, frame₂]; rfl)
  · rw [show s.after.image = s.before.image from O.image]
    by_cases eq : k = n
    · subst k
      rw [Function.update_self, frame, frame₂] at old
      have busy := P₁.sprays.busy old
      rw [O.counts q] at busy
      exact O.carry_due mem (.inr busy) (O.whole.earlier n mem _ (T.prior _ old))
    · rw [Function.update_of_ne eq] at old
      exact O.overlap mem eq old
  · rw [show s.after.image = s.before.image from O.image] at out ⊢
    refine (T.steered.outside i ?_).trans (O.whole.unowned i out)
    by_cases sw : n.kind = .Switch
    · exact .inl (out n O.member sw)
    · exact .inr sw

end Once

end RoundProof
