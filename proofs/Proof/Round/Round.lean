import Proof.Round.Turn

/-! # A round

The serial engine takes its steps before the horizon in the order of their keys. The worker of each LP takes the steps of this
LP, and it does not know what the others do. `Whole.round`: at the end all workers together are the serial engine again, but for the
messages that they sent. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets)

variable {m : Mark} {S F : Bool} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {g g' : State} {es es' : List Event}
  {flight : List Mail} {x z : Node → Seat} {horizon : Nat} {log : List Step}

/-- **What the theorems about the handlers give for a round.** `Stands` are their premises about the serial run alone. The worker does not
    transmit the packet of an arrival or of a pacing timer, and it has the token of a timeout. -/
def Agree (m : Mark) (S F : Bool) (left : Nat → Prop) (pin : Node → Nat → Prop) (Stands : Node → Step → Prop) : Prop :=
  ∀ {n : Node} {s : Step} {l l' : State} {cs : List Raw}, Part n s.before l → Stands n s → n.id = s.parent.target →
    (s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0) →
    (∀ q, pin n q → packets l q ≠ none) → Calls S F n s.parent s.before s.called s.children → Calls S (swifted l) n s.parent l l' cs →
    cs = s.children ∧ Handled left n (project m s.parent) s.before l s.called l'

/-- **What a round needs of the serial run**, for each of its steps and at its end. -/
structure Course (m : Mark) (left : Nat → Prop) (Stands : Node → Step → Prop) (horizon : Nat) (log : List Step) (g' : State) (es' : List Event) : Prop where
  settled : ∀ s ∈ log, Settled left s.before s.pending
  passes : ∀ s ∈ log, ∀ n ∈ s.before.image.nodes.val, n.id = s.parent.target → Passes left n s ∧ Stands n s
  /-- An event for another LP is not before the horizon. -/
  later : ∀ s ∈ log, ∀ b ∈ s.sent, horizon ≤ b.key.time_ns.val
  final : Settled left g' es'

/-- `Whole` does not depend on the order of the messages, and it speaks of the LPs of the image only. -/
theorem Whole.of (W : Whole m left pin o g es flight x) {flight' : List Mail} (perm : flight.Perm flight')
    (same : ∀ n ∈ g.image.nodes.val, z n = x n) : Whole m left pin o g es flight' z := by
  have mem : ∀ e, e ∈ flight'.map (Mail.shown m) ↔ e ∈ flight.map (Mail.shown m) := fun e => (perm.map _).symm.mem_iff
  refine ⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, ?_, ?_⟩
  all_goals try rw [same n h]
  · exact W.part n h
  · exact W.clean n h
  · rw [W.events n h]; simp only [here, mem]
  · exact W.counts n h
  · intro q idle
    obtain ⟨t, is, at'⟩ := W.reason n h q idle
    refine ⟨t, is, ?_⟩
    cases t with
    | way e => exact ⟨at'.1, fun inside => at'.2 ((mem e).mp inside)⟩
    | _ => exact at'
  · exact W.pins n h
  · exact ⟨(perm.map _).nodup_iff.mp W.flies.1, fun f h => W.flies.2 f (perm.mem_iff.mpr h)⟩
  · obtain ⟨all, all', r, one, two, three, four⟩ := W.books
    exact ⟨all, all', r, one, two, three, fun n h => by rw [same n h]; exact four n h⟩

theorem head_filter {p : Event → Bool} {e : Event} {es : List Event} (first : es.head? = some e) (is : p e = true) : (es.filter p).head? = some e := by
  cases es with
  | nil => cases first
  | cons a es => cases first; simp [is]

/-- **A round.** At its start no message on the way is before the horizon. The serial engine takes its steps before the horizon, and the
    worker of each LP handles the events of this LP before the horizon. Then all workers together are the serial engine again, but for
    the messages: those that were on the way and those that the LPs sent. -/
theorem Whole.round {Stands : Node → Step → Prop} {fs : Node → List Mail} (agree : Agree m S F left pin Stands)
    (apart : ∀ n ∈ g.image.nodes.val, ∀ k ∈ g.image.nodes.val, k ≠ n → Apart n k) (ids : g.image.nodes.val.Nodup)
    (W : Whole m left pin o g es flight x) (late : ∀ f ∈ flight, horizon ≤ f.event.key.time_ns.val)
    (run : Serial m S F horizon g es log g' es') (course : Course m left Stands horizon log g' es')
    (turns : ∀ n ∈ g.image.nodes.val, Turns m S horizon (pin n) n (x n) (fs n) (z n)) :
    Whole m left pin o g' es' (flight ++ g.image.nodes.val.flatMap fs) z := by
  classical
  induction run generalizing x flight fs with
  | @over g es over =>
    have stop : ∀ n ∈ g.image.nodes.val, fs n = [] ∧ z n = x n := fun n mem => by
      have events := W.events n mem
      have one := turns n mem
      revert one events
      generalize x n = a, fs n = b, z n = c
      intro events one
      cases one with
      | over => exact ⟨rfl, rfl⟩
      | turn early turn _ =>
        obtain ⟨_, _, _, _, first, _⟩ := turn
        have inside := List.mem_of_mem_head? first
        rw [events] at inside
        exact absurd (over _ (List.mem_filter.mp inside).1) (Nat.not_le.mpr early)
    have none' : g.image.nodes.val.flatMap fs = [] := List.flatMap_eq_nil_iff.mpr fun n mem => (stop n mem).1
    rw [none', List.append_nil]
    exact W.of (.refl _) fun n mem => (stop n mem).2
  | @step g es log g' es' s n first least early call rest ih =>
    obtain ⟨rfl, rfl⟩ := first
    obtain ⟨h, _, look, _⟩ := id call
    obtain ⟨member, owner, _⟩ := dispatch_target look
    have member : n ∈ s.before.image.nodes.val := by simpa using member
    have owner : n.id = s.parent.target := UScalar.eq_of_val_eq owner
    have after : Settled left s.after (s.next m) := by
      cases rest with
      | over => exact course.final
      | step s' n' first' => rw [← first'.1, ← first'.2]; exact course.settled s' (List.mem_cons_of_mem _ List.mem_cons_self)
    have merged : project m s.parent ∉ flight.map (Mail.shown m) := fun inside => by
      obtain ⟨f, mem, eq⟩ := List.mem_map.mp inside
      have := late f mem
      rw [project_injective eq] at this; omega
    have settled := course.settled s List.mem_cons_self
    obtain ⟨passes, stands⟩ := course.passes s List.mem_cons_self n member owner
    have due : project m s.parent ∈ s.pending := List.mem_of_mem_head? least
    have events : (x n).events.head? = some (project m s.parent) := by
      rw [W.events n member]
      exact head_filter least (by simp only [decide_eq_true_eq]; exact ⟨congrArg UScalar.val owner.symm, merged⟩)
    obtain ⟨y, fs₁, hs, eq, turn, more⟩ : ∃ y fs₁ hs, fs n = fs₁ ++ hs ∧ Turn m S (pin n) n s.parent (x n) y fs₁ ∧ Turns m S horizon (pin n) n y hs (z n) := by
      have one := turns n member
      revert one events
      generalize x n = a, fs n = b, z n = c
      intro events one
      cases one with
      | over late' => exact absurd (late' _ (List.mem_of_mem_head? events)) (Nat.not_le.mpr early)
      | turn _ turn more =>
        obtain ⟨l₁, l₂, kept, cs, first', others⟩ := turn
        obtain rfl := project_injective (Option.some.inj (first'.symm.trans events))
        exact ⟨_, _, _, rfl, ⟨l₁, l₂, kept, cs, first', others⟩, more⟩
    obtain ⟨l₁, l₂, kept, cs, _, call', back, hands, events'⟩ := turn
    obtain ⟨rfl, handled⟩ := agree (W.part n member) stands owner (fun kind' y here => by
        have := W.counts n member s.parent.payload.val
        rw [here] at this
        exact this.trans (settled.quiet _ due (kind'.imp (congrArg kind) (Or.imp (congrArg kind) (congrArg kind))) n member (.inl (congrArg UScalar.val owner)))) (fun q is => by obtain ⟨_, _, y, here, _⟩ := W.pins n member q is; simp [here]) call call'
    have O : Once m left pin o s n flight x l₁ :=
      ⟨W, settled, after, member, owner, due, merged, fun k mem ne => apart n member k mem ne, ids, handled, passes⟩
    have sent : (s.children.filter fun b => b.target ≠ n.id) = s.sent := by rw [Step.sent, owner]
    have next := O.turn back (sent ▸ hands) events'
    have image : s.after.image = s.before.image := O.image
    have sends : ∀ f ∈ fs₁, f.event ∈ s.sent := fun f mem => (sent ▸ hands).sends ▸ List.mem_map_of_mem mem
    have done := ih (x := Function.update x n y) (fs := Function.update fs n hs) (flight := flight ++ fs₁)
      (by rw [image]; exact apart) (by rw [image]; exact ids) next
      (fun f mem => (List.mem_append.mp mem).elim (late f) fun mem => course.later s List.mem_cons_self _ (sends f mem))
      ⟨fun s mem => course.settled s (List.mem_cons_of_mem _ mem), fun s mem => course.passes s (List.mem_cons_of_mem _ mem),
        fun s mem => course.later s (List.mem_cons_of_mem _ mem), course.final⟩
      fun k mem => by
        rw [image] at mem
        by_cases eq : k = n
        · subst eq; rw [Function.update_self, Function.update_self]; exact more
        · rw [Function.update_of_ne eq, Function.update_of_ne eq]; exact turns k mem
    refine done.of ?_ fun _ _ => rfl
    rw [image, List.append_assoc]
    refine List.Perm.append_left _ ?_
    have split : ∀ f : Node → List Mail, (s.before.image.nodes.val.flatMap f).Perm (f n ++ (s.before.image.nodes.val.erase n).flatMap f) := fun f => by
      have := (List.perm_cons_erase member).flatMap_right f
      rwa [List.flatMap_cons] at this
    refine ((split _).append_left _).trans (.trans ?_ (split _).symm)
    rw [Function.update_self, eq, List.flatMap_congr fun k mem => Function.update_of_ne (ids.mem_erase_iff.mp mem).1 .., List.append_assoc]

end RoundProof
