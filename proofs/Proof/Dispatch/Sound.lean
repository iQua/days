import Proof.Dispatch.State
import DaysExecutor.ReplayInvariant

/-! # The machine invariant that every arm reads and keeps

An arm reads facts that no single LP state holds: that a completion's packet
is in service with the CE bit the event carries, and that an arriving packet
is not already at the LP. `Sound` states them once, over the whole machine.
`Keeps` is what each arm owes for its own call. `Sound.step` proves, once
for all nine arms, that `Effects` and `Keeps` preserve `Sound`. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily}

/-- The event brings a packet to its target. -/
def Arrives (e : Event) : Prop := e.kind = .remoteArrival ∨ e.kind = .packetArrival

/-- Two events of the same wire role: both completions, or both arrivals. -/
def Peers (a b : Event) : Prop :=
  (a.kind = .txComplete ∧ b.kind = .txComplete) ∨ (Arrives a ∧ Arrives b)

structure Sound (image : SimulationImage S) (s : MachineState S) : Prop where
  /-- Marks name data that is queued or in service here. -/
  marks : ∀ n ∈ image.nodes, LocalMarksValid image (s.localState n)
  /-- An LP holds a packet at most once, queued or in service. -/
  copies : ∀ n ∈ image.nodes, (s.localState n).wireCopies.Nodup
  phases : ∀ e ∈ s.pending, e.key.phase = eventPhase e.kind
  /-- A pending completion names a packet in service at its target, with its mark. -/
  serving : ∀ e ∈ s.pending, e.kind = .txComplete → ∀ n ∈ image.nodes, n.id = e.target →
    e.payload ∈ (s.localState n).committedService ∧
      e.ecnMarked = (s.localState n).marked.contains e.payload
  /-- A packet has at most one pending completion, and one pending arrival, per LP. -/
  alone : ∀ a ∈ s.pending, ∀ b ∈ s.pending, Peers a b → a.target = b.target →
    a.payload = b.payload → a = b
  /-- An arriving packet is not at its target yet. -/
  coming : ∀ e ∈ s.pending, Arrives e → ∀ n ∈ image.nodes, n.id = e.target →
    e.payload ∉ (s.localState n).wireCopies

/-- No LP holds the payload, and no arrival of it is pending. -/
def Unused (image : SimulationImage S) (s : MachineState S) (p : Nat) : Prop :=
  (∀ m ∈ image.nodes, p ∉ (s.localState m).wireCopies) ∧
    ∀ b ∈ s.pending, Arrives b → b.payload ≠ p

/-- **What each arm owes for one call** at LP `n`, for event `e`. -/
structure Keeps (image : SimulationImage S) (s : MachineState S) (n : NodeDescriptor) (e : Event)
    (r : TransitionResult S n.kind) : Prop where
  copies : r.nextState.wireCopies.Nodup
  /-- Only its own completion takes a packet out of service. -/
  stays : ∀ p ∈ (s.localState n).committedService, ¬(e.kind = .txComplete ∧ e.payload = p) →
    p ∈ r.nextState.committedService
  /-- A packet comes to the LP with the event, or is new: nothing pending brings it here. -/
  gains : ∀ p ∈ r.nextState.wireCopies, p ∈ (s.localState n).wireCopies ∨
    (Arrives e ∧ p = e.payload) ∨
    ∀ b ∈ s.pending, Arrives b → b.target = n.id → b.payload ≠ p
  phases : ∀ c ∈ r.children, c.key.phase = eventPhase c.kind
  /-- A service starts here, for a packet that was queued before the call, or for a new one. -/
  starts : ∀ c ∈ r.children, c.kind = .txComplete → c.target = n.id ∧
    c.payload ∈ r.nextState.committedService ∧ (c.payload ∈ (s.localState n).serviceQueue ∨ Unused image s c.payload)
  /-- A packet is sent only to an LP that neither holds it nor awaits it. -/
  sends : ∀ c ∈ r.children, Arrives c →
    (∀ m ∈ image.nodes, m.id = c.target → m ≠ n → c.payload ∉ (s.localState m).wireCopies) ∧
    (c.target = n.id → c.payload ∉ r.nextState.wireCopies) ∧
    ∀ b ∈ s.pending, b ≠ e → Arrives b → b.target = c.target → b.payload ≠ c.payload
  once : ∀ a ∈ r.children, ∀ b ∈ r.children, Peers a b → a.target = b.target →
    a.payload = b.payload → a = b

variable {image : SimulationImage S} {s : MachineState S} {n : NodeDescriptor} {e : Event}
  {r : TransitionResult S n.kind}

variable {snapshot : RoleState S n.kind}

/-- A packet held in the service snapshot and after the call keeps its mark, unless the event
    itself carries that packet. -/
private theorem same_mark (wire : WireEffectsValid image n e snapshot r) {p : Nat}
    (held : p ∈ snapshot.wireCopies) (here : p ∈ r.nextState.wireCopies)
    (other : ¬(e.payload = p ∧ (Arrives e ∨ e.kind = .txComplete))) :
    r.nextState.marked.contains p = snapshot.marked.contains p := by
  obtain ⟨valid, _, _, _, keep, new, _, _⟩ := wire
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  constructor
  · intro mem
    rcases new p mem with old | ⟨_, kind, eq, _⟩ | echo
    · simp only [incomingMark, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
        beq_iff_eq] at old
      rcases old with old | ⟨eq, mark⟩
      · exact old
      · refine absurd ⟨eq, ?_⟩ other
        rcases (valid mark).2 with ⟨k, _⟩ | k | k
        · exact .inl (.inr k)
        · exact .inl (.inl k)
        · exact .inr k
    · exact absurd ⟨eq, .inl (.inl kind)⟩ other
    · exact absurd held echo.2.2.2.2.2.2.1
  · intro mem
    exact keep p here (by simp [incomingMark, mem])

/-- A new packet in service has no mark, unless the event itself carries that packet. -/
private theorem new_mark (wire : WireEffectsValid image n e snapshot r) (copies : r.nextState.wireCopies.Nodup)
    {p : Nat} (absent : p ∉ snapshot.wireCopies) (serves : p ∈ r.nextState.committedService)
    (other : ¬(e.payload = p ∧ (Arrives e ∨ e.kind = .txComplete))) :
    r.nextState.marked.contains p = snapshot.marked.contains p := by
  obtain ⟨valid, _, before, _, _, new, _, _⟩ := wire
  have clean : p ∉ snapshot.marked := fun mem => absent (before.2 p mem).1
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  refine ⟨fun mem => ?_, fun mem => absurd mem clean⟩
  rcases new p mem with old | ⟨_, kind, eq, _⟩ | echo
  · simp only [incomingMark, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at old
    refine old.resolve_right fun ⟨eq, mark⟩ => other ⟨eq, ?_⟩
    rcases (valid mark).2 with ⟨k, _⟩ | k | k
    · exact .inl (.inr k)
    · exact .inl (.inl k)
    · exact .inr k
  · exact absurd ⟨eq, .inl (.inl kind)⟩ other
  · exact (List.disjoint_of_nodup_append copies echo.2.2.2.2.2.2.2 serves).elim

/-- A pending event after the call is a child, or it was pending and is not `e`. -/
theorem pending_after (canonical : CanonicalPending s.pending) :
    ∀ b ∈ (materializeScalarResult image n e r s).pending,
      b ∈ r.children ∨ (b ∈ s.pending ∧ b ≠ e) := by
  have distinct : s.pending.Nodup :=
    canonical.imp fun less eq => by subst eq; exact EventKey.lt_irrefl _ less
  intro b mem
  rcases (mem_insertEvents_iff ..).mp mem with child | old
  · exact .inl child
  · have old := mem_erase_of_mem_dispatchResidue old
    exact .inr ⟨List.mem_of_mem_erase old, (List.Nodup.mem_erase_iff distinct).mp old |>.1⟩

/-- **Every arm keeps `Sound`** once it has its `Effects` and its `Keeps`. -/
theorem Sound.step (sound : Sound image s) (canonical : CanonicalPending s.pending)
    (ids : UniqueNodeIds image) (member : n ∈ image.nodes) (live : e ∈ s.pending)
    (target : n.id = e.target) (step : WireStepValid image n e (s.localState n) r)
    (keeps : Keeps image s n e r) : Sound image (materializeScalarResult image n e r s) := by
  have wire := step.1
  have heldKeys : (serviceSnapshot image n e (s.localState n) r).wireCopies =
      (s.localState n).wireCopies := by
    unfold serviceSnapshot
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  have here : (materializeScalarResult image n e r s).localState n = r.nextState := by
    simp [materializeScalarResult]
  have away : ∀ m, m ≠ n → (materializeScalarResult image n e r s).localState m = s.localState m :=
    fun m ne => by simp [materializeScalarResult, ne]
  have pending := @pending_after _ image s n e r canonical
  have unique : ∀ m ∈ image.nodes, m.id = n.id → m = n := fun m mem eq =>
    List.inj_on_of_nodup_map ids mem member eq
  have apart : ∀ {p : Nat}, p ∈ (s.localState n).serviceQueue →
      p ∈ (s.localState n).committedService → False := fun q c =>
    List.disjoint_of_nodup_append (sound.copies n member) q c
  -- A packet that starts service here was neither the arriving nor the completed one.
  have started : ∀ c ∈ r.children, c.kind = .txComplete →
      ¬(e.payload = c.payload ∧ (Arrives e ∨ e.kind = .txComplete)) := by
    rintro c mem kind ⟨eq, came | done⟩ <;> rcases (keeps.starts c mem kind).2.2 with queued | unused
    · exact sound.coming e live came n member target (eq ▸ List.mem_append_left _ queued)
    · exact unused.2 e live came eq
    · exact apart queued (eq ▸ (sound.serving e live done n member target).1)
    · exact unused.1 n member (eq ▸ List.mem_append_right _ (sound.serving e live done n member target).1)
  have mixed : ∀ c ∈ r.children, ∀ b ∈ s.pending, b ≠ e → Peers c b → c.target = b.target →
      c.payload = b.payload → False := by
    rintro c child b old ne (⟨kc, kb⟩ | ⟨ac, ab⟩) aim eq
    · obtain ⟨home, _, queued | unused⟩ := keeps.starts c child kc
      · exact apart queued (eq ▸ (sound.serving b old kb n member (home.symm.trans aim)).1)
      · exact unused.1 n member (eq ▸ List.mem_append_right _ (sound.serving b old kb n member (home.symm.trans aim)).1)
    · exact (keeps.sends c child ac).2.2 b old ne ab aim.symm eq.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m mem
    by_cases eq : m = n
    · subst eq; rw [here]; exact wire.2.2.2.1
    · rw [away m eq]; exact sound.marks m mem
  · intro m mem
    by_cases eq : m = n
    · subst eq; rw [here]; exact keeps.copies
    · rw [away m eq]; exact sound.copies m mem
  · intro b mem
    rcases pending b mem with child | ⟨old, _⟩
    · exact keeps.phases b child
    · exact sound.phases b old
  · intro b mem kind m declared aim
    rcases pending b mem with child | ⟨old, ne⟩
    · obtain ⟨home, held, from'⟩ := keeps.starts b child kind
      obtain rfl := unique m declared (aim.trans home)
      rw [here]
      refine ⟨held, ?_⟩
      have same : r.nextState.marked.contains b.payload =
          (serviceSnapshot image m e (s.localState m) r).marked.contains b.payload := by
        rcases from' with queued | unused
        · exact same_mark wire (by rw [heldKeys]; exact List.mem_append_left _ queued)
            (List.mem_append_right _ held) (started b child kind)
        · exact new_mark wire keeps.copies (by rw [heldKeys]; exact unused.1 m declared)
            held (started b child kind)
      rw [same, wire.2.2.2.2.2.2.1 b child]
      simp [emittedMark, kind]
    · obtain ⟨held, mark⟩ := sound.serving b old kind m declared aim
      by_cases eq : m = n
      · subst eq
        have mine : ¬(e.kind = .txComplete ∧ e.payload = b.payload) := fun ⟨done, same⟩ =>
          ne (sound.alone b old e live (.inl ⟨kind, done⟩) (aim.symm.trans target) same.symm)
        have held' := keeps.stays _ held mine
        rw [here]
        have kept : (serviceSnapshot image m e (s.localState m) r).marked.contains b.payload =
            (s.localState m).marked.contains b.payload := by
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, serviceSnapshot_marked_iff]
          exact or_iff_left (fun h => h.1.2.2.2.2.2.2.2.1 held)
        refine ⟨held', mark.trans ((same_mark wire
          (by rw [heldKeys]; exact List.mem_append_right _ held)
          (List.mem_append_right _ held') ?_).trans kept).symm⟩
        rintro ⟨same, came | done⟩
        · exact sound.coming e live came m member target (same ▸ List.mem_append_right _ held)
        · exact mine ⟨done, same⟩
      · rw [away m eq]; exact ⟨held, mark⟩
  · intro a ha b hb peers aim eq
    rcases pending a ha with ca | ⟨oa, na⟩ <;> rcases pending b hb with cb | ⟨ob, nb⟩
    · exact keeps.once a ca b cb peers aim eq
    · exact (mixed a ca b ob nb peers aim eq).elim
    · refine (mixed b cb a oa na ?_ aim.symm eq.symm).elim
      rcases peers with ⟨x, y⟩ | ⟨x, y⟩
      · exact .inl ⟨y, x⟩
      · exact .inr ⟨y, x⟩
    · exact sound.alone a oa b ob peers aim eq
  · intro b mem came m declared aim
    rcases pending b mem with child | ⟨old, ne⟩
    · by_cases eq : m = n
      · subst eq; rw [here]; exact (keeps.sends b child came).2.1 aim.symm
      · rw [away m eq]; exact (keeps.sends b child came).1 m declared aim eq
    · by_cases eq : m = n
      · subst eq
        rw [here]
        intro inside
        rcases keeps.gains _ inside with before | ⟨came', same⟩ | fresh
        · exact sound.coming b old came m declared aim before
        · exact ne (sound.alone b old e live (.inr ⟨came, came'⟩) (aim.symm.trans target) same)
        · exact fresh b old came aim.symm rfl
      · rw [away m eq]; exact sound.coming b old came m declared aim

end DispatchProof
