import Proof.Round.Taken

/-! # A round

The serial engine takes its steps before the horizon in the order of their keys. The worker of each LP takes the steps of this
LP, and it does not know what the others do. `Whole.round`: at the end all workers together are the serial engine again, but for the
messages that they sent. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets)

variable {m : Mark} {HPCC S F T : Bool} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {g g' k : State} {es es' : List Event}
  {flight : List Mail} {x z : Node → Seat} {horizon : Nat} {log : List Step}

/-- **What the store of the worker of LP `n` shows by itself**, in each point of a run. -/
structure Formed (F : Bool) (n : Node) (l : State) : Prop where
  /-- It has the tables of Swift only in a run with Swift. -/
  plain : F = false → swifted l = false
  /-- In a run with Swift, a host whose store has no table of Swift has no receiver and no sender of Swift in the image. -/
  idle : F = true → n.kind = .Host → swifted l = false →
    ∀ h, l.image.host_states.val[(home n).val]? = some h → h.swift_receivers = none ∧ ∀ v ∈ h.generators.val, ∀ q, v.kind ≠ .Swift q
  /-- At a switch, each packet of a sprayed flow has its path choice. -/
  routed : n.kind = .Switch → ∀ p y, packets l p = some y → Decided l.image l.spray p y.descriptor

/-- It stays so if the packets that are there have their choices. -/
theorem Formed.kept {n : Node} {l l' : State} (form : Formed F n l) (same : swifted l' = swifted l) (image : l'.image = l.image)
    (routed : n.kind = .Switch → ∀ p y, packets l' p = some y → Decided l'.image l'.spray p y.descriptor) : Formed F n l' :=
  ⟨fun off => same.trans (form.plain off), by rw [same, image]; exact form.idle, routed⟩

/-- The serial and worker tables both have a choice or both lack one for each local packet. -/
theorem Decided.part {n : Node} {g l : State} (P : Part n g l) {p : Nat} {d : Packet} (here : packets l p ≠ none) : Decided l.image l.spray p d ↔ Decided g.image g.spray p d := by
  unfold Decided
  rw [P.net, (P.sprays.same p).presence here]

/-- **The state `k` that the workers together have in a round.** The SACK blocks on their way are those of the messages `rows`. In a run with HPCC the records on their way
    are those of the messages `recs`, and each was sent in this round. Between two calls both are the messages on their way. -/
def During (HPCC : Bool) (horizon : Nat) (g : State) (es : List Event) (rows recs : List Mail) (k : State) : Prop :=
  ∃ V R, Behind HPCC V R g rows recs k ∧ Ferried horizon g.image V es

theorem During.alike {rows recs : List Mail} (D : During HPCC horizon g es rows recs k) : Alike g k := D.choose_spec.choose_spec.1.alike

theorem Passed.rowed {n : Node} {cs : List Raw} {z y : State} (P : Passed T n cs z y) : Rowed z y := by
  rcases P with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, take, put, _⟩
  · exact .refl _
  · exact (Rowed.took take).trans (.put put)

/-- The event of the step is before the horizon, and the events that it has for other LPs are not. -/
def Step.Near (s : Step) (horizon : Nat) : Prop := s.parent.key.time_ns.val < horizon ∧ ∀ b ∈ s.sent, horizon ≤ b.key.time_ns.val

/-- A message on its way brings an arrival that is pending, and it is not before the horizon. -/
def Flying (m : Mark) (horizon : Nat) (pending : List Event) (flight : List Mail) : Prop :=
  ∀ f ∈ flight, f.shown m ∈ pending ∧ f.event.kind = .RemoteArrival ∧ horizon ≤ f.event.key.time_ns.val

/-- **What the theorems about the handlers give for a round.** `Stands` are their premises about the serial run alone. The worker does not transmit the packet of
    an arrival or of a pacing timer, and it has the token of a timeout. The worker has a part of `k`, and it sends the messages `fs`. After the call it has a part of `z`:
    there the SACK blocks of an ACK that leaves are still at `n`, and the serial call has moved them (`Passed`). -/
def Agree (m : Mark) (HPCC S F T : Bool) (left : Nat → Prop) (pin : Node → Nat → Prop) (horizon : Nat) (Stands : Node → Step → Prop) : Prop :=
  ∀ {n : Node} {s : Step} {k l l' : State} {cs : List Raw} {flight fs : List Mail}, During HPCC horizon s.before s.pending flight flight k → Flying m horizon s.pending flight → s.Near horizon →
    Part n k l → Formed F n l → Stands n s → n.id = s.parent.target →
    (s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0) →
    (∀ q, sent (packets l q) = serves k n q) → (s.parent.kind = .TxReady → CaughtUp (k, l)) →
    (∀ q, pin n q → packets l q ≠ none) → fs.map Mail.event = cs.filter (fun b => b.target ≠ n.id) →
    Calls HPCC S F T n s.parent s.before s.called s.children → Works HPCC S (flag HPCC l) T n s.parent l l' cs fs →
    cs = s.children ∧ ∃ z y, Passed T n cs z y ∧ During HPCC horizon s.called (s.next m) flight (flight ++ fs) y ∧ Handled F left n (project m s.parent) k l z l'

/-- **What a round needs of the serial run**, for each of its steps and at its end. -/
structure Course (m : Mark) (F : Bool) (left : Nat → Prop) (Stands : Node → Step → Prop) (horizon : Nat) (log : List Step) (g' : State) (es' : List Event) : Prop where
  settled : ∀ s ∈ log, Settled left s.before s.pending
  passes : ∀ s ∈ log, ∀ n ∈ s.before.image.nodes.val, n.id = s.parent.target → Passes F left n s ∧ Stands n s
  /-- An event for another LP is not before the horizon. -/
  later : ∀ s ∈ log, ∀ b ∈ s.sent, horizon ≤ b.key.time_ns.val
  final : Settled left g' es'

/-- `Whole` does not depend on the order of the messages, and it speaks of the LPs of the image only. -/
theorem Whole.of (W : Whole m left pin o g es flight x) {flight' : List Mail} (perm : flight.Perm flight')
    (same : ∀ n ∈ g.image.nodes.val, z n = x n) : Whole m left pin o g es flight' z := by
  have mem : ∀ e, e ∈ flight'.map (Mail.shown m) ↔ e ∈ flight.map (Mail.shown m) := fun e => (perm.map _).symm.mem_iff
  refine ⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, ?_, ?_, fun n h => ?_, W.unowned⟩
  all_goals try rw [same n h]
  · exact W.part n h
  · exact W.seated n h
  · exact W.clean n h
  · rw [W.events n h]; simp only [here, mem]
  · exact W.counts n h
  · intro q idle
    obtain ⟨t, is, at'⟩ := W.reason n h q idle
    refine ⟨t, is, ?_⟩
    cases t with
    | way e => exact ⟨at'.1, fun inside => at'.2 ((mem e).mp inside)⟩
    | _ => exact at'
  · exact W.brought n h
  · exact W.pins n h
  · exact ⟨(perm.map _).nodup_iff.mp W.flies.1, fun f h => W.flies.2 f (perm.mem_iff.mpr h)⟩
  · obtain ⟨all, all', one, two, three, four⟩ := W.books
    exact ⟨all, all', one, two, three, fun n h => by rw [same n h]; exact four n h⟩
  · exact W.earlier n h

theorem head_filter {p : Event → Bool} {e : Event} {es : List Event} (first : es.head? = some e) (is : p e = true) : (es.filter p).head? = some e := by
  cases es with
  | nil => cases first
  | cons a es => cases first; simp [is]

/-- The LP of a call is the target of its event. -/
theorem called {n : Node} {a : Raw} {l l' : State} {cs : List Raw} {HPCC : Bool} (call : Calls HPCC S F T n a l l' cs) : n ∈ l.image.nodes.val ∧ n.id = a.target := by
  obtain ⟨h, _, look, _⟩ := call
  obtain ⟨member, owner, _⟩ := dispatch_target look
  exact ⟨by simpa using member, UScalar.eq_of_val_eq owner⟩

theorem Course.next {Stands : Node → Step → Prop} {s : Step} (course : Course m F left Stands horizon (s :: log) g' es')
    (rest : Serial m HPCC S F T horizon s.after (s.next m) log g' es') : Settled left s.after (s.next m) := by
  cases rest with
  | over => exact course.final
  | step s' n' first' => rw [← first'.1, ← first'.2]; exact course.settled s' (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Course.rest {Stands : Node → Step → Prop} {s : Step} (course : Course m F left Stands horizon (s :: log) g' es') :
    Course m F left Stands horizon log g' es' :=
  ⟨fun s mem => course.settled s (List.mem_cons_of_mem _ mem), fun s mem => course.passes s (List.mem_cons_of_mem _ mem),
    fun s mem => course.later s (List.mem_cons_of_mem _ mem), course.final⟩

/-- The least event of the serial engine is the least one of its LP, if it is before the horizon. -/
theorem Whole.head (W : Whole m left pin o g es flight x) (late : ∀ f ∈ flight, horizon ≤ f.event.key.time_ns.val) {a : Raw} {n : Node}
    (least : es.head? = some (project m a)) (early : a.key.time_ns.val < horizon) (member : n ∈ g.image.nodes.val) (owner : n.id = a.target) :
    (x n).events.head? = some (project m a) := by
  rw [W.events n member]
  have merged : project m a ∉ flight.map (Mail.shown m) := fun inside => by
    obtain ⟨f, mem, eq⟩ := List.mem_map.mp inside
    have := late f mem
    rw [project_injective eq] at this; omega
  exact head_filter least (by simp only [decide_eq_true_eq]; exact ⟨congrArg UScalar.val owner.symm, merged⟩)

/-- Without HPCC no message has a record. -/
theorem Turns.bare {W : Bool} {p : Nat → Prop} {n : Node} {a b : Seat} {fs : List Mail} (turns : Turns m false S W T horizon p n a fs b) : ∀ f ∈ fs, f.record = none := by
  induction turns with
  | over => exact fun _ h => absurd h List.not_mem_nil
  | turn _ turn _ ih =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, bare⟩, _⟩ := turn
    exact fun f mem => (List.mem_append.mp mem).elim (bare f) (ih f)

/-- No message of a plain worker carries a reply row, regardless of the packet kind. -/
theorem Turns.no_options {W : Bool} {p : Nat → Prop} {n : Node} {a b : Seat} {fs : List Mail}
    (turns : Turns m HPCC S W false horizon p n a fs b) : ∀ f ∈ fs, f.option = none := by
  induction turns with
  | over => exact fun _ h => absurd h List.not_mem_nil
  | turn _ turn _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, takes, _⟩ := turn
    have bare := (takes.plain fun _ _ => rfl).2
    exact fun f mem => (List.mem_append.mp mem).elim (bare f) (ih f)

/-- The call of a worker looks up the node of its event. -/
theorem Works.looks {n : Node} {a : Raw} {l l' : State} {cs : List Raw} {fs : List Mail} {W : Bool} (works : Works HPCC S W T n a l l' cs fs) :
    ∃ h, scalar.dispatch_target l.image.nodes.deref a = ok (.Ok (n, h)) := by
  cases HPCC with
  | true => obtain ⟨_, ⟨h, _, _, _, look, _⟩, _⟩ := works; exact ⟨h, look⟩
  | false => obtain ⟨⟨h, _, look, _⟩, _⟩ := works; exact ⟨h, look⟩

/-- Handing over packets only takes packets out of the table. -/
theorem Hands.fewer {kept : Option event.PayloadId} {l l' : State} {bs : List Raw} {fs : List Mail} (H : Hands S kept l bs fs l') (stored : Stored l) :
    swifted l' = swifted l ∧ l'.image = l.image ∧ l'.spray = l.spray ∧ ∀ q y, packets l' q = some y → packets l q = some y := by
  induction H with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ h => h⟩
  | @cons l b bs d ps c r o fs l' run _ _ ih =>
    obtain ⟨inv, _, rfl, step⟩ := stepped (StoreProof.shipped_hand_over _ stored ⟨0, by decide⟩ b.payload _) run
    unfold StoreSpec.handOver at step
    cases here : StoreProof.specOf StoreProof.storeView l.packets b.payload.val with
    | none => rw [here] at step; cases step
    | some z =>
    simp only [here, Except.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨_, view⟩ := step
    obtain ⟨one, two, three, four⟩ := ih inv
    refine ⟨one, two, three, fun q y h => ?_⟩
    have := four q y h
    change StoreProof.specOf StoreProof.storeView ps q = _ at this
    change StoreProof.specOf StoreProof.storeView l.packets q = _
    rw [← view] at this
    split at this
    · unfold StoreSpec.Map.erase at this; split at this
      · cases this
      · exact this
    · exact this

open Classical in
/-- What a step of the serial engine and the turn of its LP leave, for the rest of a round. -/
theorem Whole.steps {Stands : Node → Step → Prop} {s : Step} {n : Node} {y : Seat} {fs₁ : List Mail} (agree : Agree m HPCC S F T left pin horizon Stands)
    (apart : ∀ n ∈ s.before.image.nodes.val, ∀ k ∈ s.before.image.nodes.val, k ≠ n → Apart n k) (ids : s.before.image.nodes.val.Nodup)
    (D : During HPCC horizon s.before s.pending flight flight k) (W : Whole m left pin o k s.pending flight x) (late : ∀ f ∈ flight, horizon ≤ f.event.key.time_ns.val) (off : S = false → s.before.spray = none) (form : Formed F n (x n).state)
    (hosted : ∀ q, pin n q → n.kind = .Switch → s.before.image.spray = none)
    (least : s.pending.head? = some (project m s.parent)) (near : s.Near horizon) (call : Calls HPCC S F T n s.parent s.before s.called s.children)
    (settled : Settled left s.before s.pending) (after : Settled left s.after (s.next m)) (passes : Passes F left n s) (stands : Stands n s)
    (turn : Turn m HPCC S (flag HPCC (x n).state) T (pin n) n s.parent (x n) y fs₁) :
    (∃ k', During HPCC horizon s.after (s.next m) (flight ++ fs₁) (flight ++ fs₁) k' ∧ Whole m left pin o k' (s.next m) (flight ++ fs₁) (Function.update x n y)) ∧ s.after.image = s.before.image ∧ (∀ f ∈ fs₁, f.event ∈ s.sent) ∧
      swifted y.state = swifted (x n).state ∧ Formed F n y.state ∧ (S = false → s.after.spray = none) := by
  obtain ⟨h, _, look, _⟩ := id call
  obtain ⟨member, owner, _⟩ := dispatch_target look
  have member : n ∈ s.before.image.nodes.val := by simpa using member
  have owner : n.id = s.parent.target := UScalar.eq_of_val_eq owner
  have merged : project m s.parent ∉ flight.map (Mail.shown m) := fun inside => by
    obtain ⟨f, mem, eq⟩ := List.mem_map.mp inside
    have := late f mem; have := near.1
    rw [project_injective eq] at *; omega
  have due : project m s.parent ∈ s.pending := List.mem_of_mem_head? least
  obtain ⟨l₁, l₂, l₃, kept, j, cs, _, works, back, hands, takes, events'⟩ := turn
  have A := D.alike
  have inside : ∀ {i}, i ∈ s.before.image.nodes.val → i ∈ k.image.nodes.val := fun mem => A.image ▸ mem
  -- Both engines look up the same node.
  obtain rfl : j = n := by
    obtain ⟨h', look'⟩ := works.looks
    rw [(W.part n (inside member)).net, A.image] at look'
    exact (congrArg Prod.fst (core.result.Result.Ok.inj (ok_injective (look'.symm.trans look))))
  obtain ⟨rfl, k', y', passed, D', handled⟩ := agree D (fun f mem => ⟨(W.flies.2 f mem).1, (W.flies.2 f mem).2.1, late f mem⟩) near (W.part j (inside member)) form stands owner (fun kind' y here => by
      have := W.counts j (inside member) s.parent.payload.val
      rw [here, A.serves] at this
      exact this.trans (settled.quiet _ due (kind'.imp (congrArg kind) (Or.imp (congrArg kind) (congrArg kind))) j member (.inl (congrArg UScalar.val owner))))
    (W.counts j (inside member)) (fun ready q old => passes.ordered ready j q (A.image ▸ W.earlier j (inside member) q old))
    (fun q is => by obtain ⟨_, _, y, here, _⟩ := W.pins j (inside member) q is; simp [here]) hands.sends call works
  have B := D'.alike.trans passed.rowed.alike.symm
  have next : (s.on k k').next m = s.next m := by unfold Step.next Step.timers; rw [show (s.on k k').called.superseded_timers = _ from B.timers]; rfl
  have O : Once m F left pin o (s.on k k') j flight x l₁ :=
    ⟨W, A.settled settled, next ▸ B.untimed.settled after, inside member, owner, due, merged, fun i mem ne => apart j member i (A.image ▸ mem) ne, A.image ▸ ids, handled, A.passes B passes⟩
  have sent : (s.children.filter fun b => b.target ≠ j.id) = s.sent := by rw [Step.sent, owner]
  have off' : S = false → k'.spray = none := fun no => by
    obtain ⟨_, T, _⟩ := handled
    have := T.steered.on
    rw [show ((k, (x j).state) : State × State).1.spray = none from A.spray.trans (off no)] at this
    simpa using this
  have net' : s.called.image = s.before.image := B.image.symm.trans (O.image.trans A.image)
  have done := next ▸ O.turn (y := ⟨l₃, y.events⟩) back (sent ▸ hands) off' events'
  obtain ⟨V, R, one, two⟩ := D'
  have image : s.after.image = s.before.image := net'
  have once : (fs₁.map Mail.event).Nodup := by
    rw [hands.sends]
    exact ((settle_new after.order).1.of_map.of_map).filter _
  obtain ⟨R', z₁, one', done', moved⟩ := one.untimed.takes passed.untimed done (by rw [show (untimed s.called).image = _ from image]; exact member) (by rw [show (untimed s.called).image = _ from image]; exact apart) hands.sends once (by rw [Function.update_self]; exact takes)
  rw [Function.update_self, Function.update_idem] at done'
  rw [Function.update_self] at moved
  have moved := moved.rested y.events
  refine ⟨⟨z₁, ⟨V, R', one', two⟩, done'⟩, net', fun f mem => (sent ▸ hands).sends ▸ List.mem_map_of_mem mem, and_assoc.mp ⟨?_, fun no => B.spray.symm.trans (off' no)⟩⟩
  have same : swifted l₂ = swifted l₁ := by
    rcases back with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨_, T, _⟩ := handled
  have before := W.part j (inside member)
  have stored : Stored (untimed l₂) := by
    rcases back with ⟨_, _, _, _, _, rfl, does⟩ | ⟨_, _, rfl⟩
    · exact (does T.lstore).1
    · exact T.lstore
  have image : l₂.image = l₁.image := by rcases back with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨one, two, three, four⟩ := Hands.fewer hands stored
  have still := moved.form.trans (one.trans (same.trans T.same_form))
  have two := moved.image.trans two
  have three := moved.spray.trans three
  have four : ∀ q z, packets y.state q = some z → _ := fun q z h => four q z (moved.packets ▸ h)
  refine ⟨still, form.kept still (two.trans (image.trans (T.net.trans (T.still.1.trans before.net.symm)))) fun switch p z here => ?_⟩
  have net : l₂.image = k.image := image.trans (T.net.trans T.still.1)
  rcases back with ⟨pinned, _⟩ | ⟨_, _, rfl⟩
  · intro no
    rw [two, show (untimed l₂).image = _ from net, A.image, HostArm.sprays, hosted _ pinned switch] at no
    simp at no
  have here : packets l₂ p = some z := four p z here
  have := T.steered.routed (fun q y at' _ => (Decided.part before (by simp [show packets (x j).state q = _ from at'])).mp (form.routed switch q y at')) p z here (.inl switch)
  rw [two, three]
  change Decided l₂.image l₂.spray p _
  rw [net]
  intro sprayed
  rw [(T.sprays.same p).presence (by simp [here])]
  exact this sprayed

/-- **A round.** At its start no message on the way is before the horizon. The serial engine takes its steps before the horizon, and the
    worker of each LP handles the events of this LP before the horizon. Then all workers together are the serial engine again, but for
    the messages, with their telemetry records in a run with HPCC (`During`): those that were on the way and those that the LPs sent. -/
theorem Whole.round {Stands : Node → Step → Prop} {fs : Node → List Mail} (agree : Agree m HPCC S F T left pin horizon Stands)
    (apart : ∀ n ∈ g.image.nodes.val, ∀ k ∈ g.image.nodes.val, k ≠ n → Apart n k) (ids : g.image.nodes.val.Nodup)
    (D : During HPCC horizon g es flight flight k) (W : Whole m left pin o k es flight x) (late : ∀ f ∈ flight, horizon ≤ f.event.key.time_ns.val) (off : S = false → g.spray = none)
    (form : ∀ n ∈ g.image.nodes.val, Formed F n (x n).state)
    (hosted : ∀ n ∈ g.image.nodes.val, ∀ q, pin n q → n.kind = .Switch → g.image.spray = none) (run : Serial m HPCC S F T horizon g es log g' es') (course : Course m F left Stands horizon log g' es')
    (turns : ∀ n ∈ g.image.nodes.val, Turns m HPCC S (flag HPCC (x n).state) T horizon (pin n) n (x n) (fs n) (z n)) :
    (∃ k', During HPCC horizon g' es' (flight ++ g.image.nodes.val.flatMap fs) (flight ++ g.image.nodes.val.flatMap fs) k' ∧ Whole m left pin o k' es' (flight ++ g.image.nodes.val.flatMap fs) z) ∧ ∀ n ∈ g'.image.nodes.val, Formed F n (z n).state := by
  classical
  induction run generalizing x flight fs k with
  | @over g es over =>
    have stop : ∀ n ∈ g.image.nodes.val, fs n = [] ∧ z n = x n := fun n mem => by
      have events := W.events n (D.alike.image ▸ mem)
      have one := turns n mem
      revert one events
      generalize flag HPCC (x n).state = w
      generalize x n = a, fs n = b, z n = c
      intro events one
      cases one with
      | over => exact ⟨rfl, rfl⟩
      | turn early turn _ =>
        obtain ⟨_, _, _, _, _, _, first, _⟩ := turn
        have inside := List.mem_of_mem_head? first
        rw [events] at inside
        exact absurd (over _ (List.mem_filter.mp inside).1) (Nat.not_le.mpr early)
    have none' : g.image.nodes.val.flatMap fs = [] := List.flatMap_eq_nil_iff.mpr fun n mem => (stop n mem).1
    rw [none', List.append_nil]
    exact ⟨⟨k, D, W.of (.refl _) fun n mem => (stop n (D.alike.image ▸ mem)).2⟩, fun n mem => by rw [(stop n mem).2]; exact form n mem⟩
  | @step g es log g' es' s n first least early call rest ih =>
    obtain ⟨rfl, rfl⟩ := first
    obtain ⟨member, owner⟩ := called call
    have after : Settled left s.after (s.next m) := course.next rest
    obtain ⟨passes, stands⟩ := course.passes s List.mem_cons_self n member owner
    have settled := course.settled s List.mem_cons_self
    have events := W.head late least early (D.alike.image ▸ member) owner
    obtain ⟨y, fs₁, hs, eq, turn, more⟩ : ∃ y fs₁ hs, fs n = fs₁ ++ hs ∧ Turn m HPCC S (flag HPCC (x n).state) T (pin n) n s.parent (x n) y fs₁ ∧
        Turns m HPCC S (flag HPCC (x n).state) T horizon (pin n) n y hs (z n) := by
      have one := turns n member
      revert one events
      generalize flag HPCC (x n).state = w
      generalize x n = a, fs n = b, z n = c
      intro events one
      cases one with
      | over late' => exact absurd (late' _ (List.mem_of_mem_head? events)) (Nat.not_le.mpr early)
      | turn _ turn more =>
        obtain ⟨l₁, l₂, l₃, kept, k, cs, first', others⟩ := turn
        obtain rfl := project_injective (Option.some.inj (first'.symm.trans events))
        exact ⟨_, _, _, rfl, ⟨l₁, l₂, l₃, kept, k, cs, first', others⟩, more⟩
    obtain ⟨⟨k', D', next⟩, image, sends, still, formed, off'⟩ := W.steps agree apart ids D late off (form n member) (hosted n member) least ⟨early, course.later s List.mem_cons_self⟩ call settled after passes stands turn
    obtain ⟨⟨k'', D'', done⟩, last⟩ := ih (x := Function.update x n y) (fs := Function.update fs n hs) (flight := flight ++ fs₁)
      (by rw [image]; exact apart) (by rw [image]; exact ids) D' next
      (fun f mem => (List.mem_append.mp mem).elim (late f) fun mem => course.later s List.mem_cons_self _ (sends f mem)) off'
      (fun j mem => by
        rw [image] at mem
        by_cases eq : j = n
        · subst eq; rw [Function.update_self]; exact formed
        · rw [Function.update_of_ne eq]; exact form j mem) (by rw [image]; exact hosted) course.rest
      fun j mem => by
        rw [image] at mem
        by_cases eq : j = n
        · subst eq; rw [Function.update_self, Function.update_self, show flag HPCC y.state = flag HPCC (x j).state from congrArg (!HPCC && ·) still]; exact more
        · rw [Function.update_of_ne eq, Function.update_of_ne eq]; exact turns j mem
    suffices same : (flight ++ fs₁ ++ s.after.image.nodes.val.flatMap (Function.update fs n hs)).Perm (flight ++ s.before.image.nodes.val.flatMap fs) by
      obtain ⟨V, R, one, two⟩ := D''
      exact ⟨⟨k'', ⟨V, R, one.perm same same, two⟩, done.of same fun _ _ => rfl⟩, last⟩
    rw [image, List.append_assoc]
    refine List.Perm.append_left _ ?_
    have split : ∀ f : Node → List Mail, (s.before.image.nodes.val.flatMap f).Perm (f n ++ (s.before.image.nodes.val.erase n).flatMap f) := fun f => by
      have := (List.perm_cons_erase member).flatMap_right f
      rwa [List.flatMap_cons] at this
    refine ((split _).append_left _).trans (.trans ?_ (split _).symm)
    rw [Function.update_self, eq, List.flatMap_congr fun k mem => Function.update_of_ne (ids.mem_erase_iff.mp mem).1 .., List.append_assoc]

end RoundProof
