import Proof.Dispatch.Sound

/-! # A packet never returns to an LP

`Sound.step` asks each arm that sends for a target that neither holds nor
awaits the packet. No arm can see that locally. It follows from the packet's
course, the LPs of its route in order, which are all different
(`validate_route` in `executor/src/validate.rs`).

`OnCourse` says where the copies of a packet are. A queued or arriving copy
is ahead of every other copy. `Travels` is what each arm owes, and
`OnCourse.step` proves once that every arm keeps `OnCourse`. `Travels.sends`
gives the field `sends` of `Keeps`. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily}

/-- The LPs that a payload passes, from its source to its destination. -/
abbrev Course := Nat → List Nat

/-- `b` comes after `a` on the course of `p`. -/
def After (course : Course) (p a b : Nat) : Prop :=
  a ∈ course p ∧ b ∈ course p ∧ (course p).idxOf a < (course p).idxOf b

/-- `b` is the LP right after `a`. -/
def Next (course : Course) (p a b : Nat) : Prop :=
  ∃ front back, course p = front ++ a :: b :: back

structure OnCourse (image : SimulationImage S) (course : Course) (s : MachineState S) : Prop where
  held : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).wireCopies, m.id ∈ course p
  /-- A queued packet is ahead of its other copies, and it is not in flight. -/
  queued : ∀ n ∈ image.nodes, ∀ p ∈ (s.localState n).serviceQueue,
    (∀ m ∈ image.nodes, m ≠ n → p ∈ (s.localState m).wireCopies → After course p m.id n.id) ∧
      ∀ b ∈ s.pending, Arrives b → b.payload ≠ p
  /-- An arriving packet is ahead of all its copies. -/
  flying : ∀ b ∈ s.pending, Arrives b → b.target ∈ course b.payload ∧
    ∀ m ∈ image.nodes, b.payload ∈ (s.localState m).wireCopies → After course b.payload m.id b.target
  /-- A packet is in flight to one LP at a time. -/
  single : ∀ a ∈ s.pending, ∀ b ∈ s.pending, Arrives a → Arrives b → a.payload = b.payload → a = b

/-- **What each arm owes for one call** at LP `n`, for event `e`, about where
    packets go. -/
structure Travels (image : SimulationImage S) (course : Course) (s : MachineState S)
    (n : NodeDescriptor) (e : Event) (r : TransitionResult S n.kind) : Prop where
  /-- A packet joins the queue with the event, or it is new and starts here. -/
  joins : ∀ p ∈ r.nextState.serviceQueue, p ∈ (s.localState n).serviceQueue ∨
    (Arrives e ∧ p = e.payload) ∨ (Unused image s p ∧ n.id ∈ course p)
  /-- Service takes a packet of this LP, or one that this call sends. -/
  serves : ∀ p ∈ r.nextState.committedService, p ∈ (s.localState n).wireCopies ∨
    ∃ c ∈ r.children, Arrives c ∧ c.payload = p
  /-- A packet leaves for the next LP from the queue, or it is new. A new one may be in service
      here at the same time. -/
  leaves : ∀ c ∈ r.children, Arrives c → c.payload ∉ r.nextState.serviceQueue ∧
    ((c.payload ∈ (s.localState n).serviceQueue ∧ Next course c.payload n.id c.target) ∨
      (Unused image s c.payload ∧ c.target ∈ course c.payload ∧
        (c.payload ∈ r.nextState.wireCopies → After course c.payload n.id c.target)))
  /-- One call sends a packet once. -/
  once : ∀ a ∈ r.children, ∀ b ∈ r.children, Arrives a → Arrives b → a.payload = b.payload → a = b

variable {image : SimulationImage S} {course : Course} {s : MachineState S} {n : NodeDescriptor}
  {e : Event} {r : TransitionResult S n.kind}

theorem Next.after {p a b : Nat} (distinct : (course p).Nodup) (next : Next course p a b) :
    After course p a b := by
  obtain ⟨front, back, eq⟩ := next
  rw [eq] at distinct
  obtain ⟨_, tail, apart⟩ := List.nodup_append.mp distinct
  have a' : a ∉ front := fun mem => apart a mem a (by simp) rfl
  have b' : b ∉ front := fun mem => apart b mem b (by simp) rfl
  have ne : a ≠ b := fun same => (List.nodup_cons.mp tail).1 (by simp [same])
  refine ⟨by simp [eq], by simp [eq], ?_⟩
  rw [eq, List.idxOf_append_of_notMem a', List.idxOf_append_of_notMem b']
  simp [List.idxOf_cons_ne _ ne]

theorem After.trans {p a b c : Nat} (left : After course p a b) (right : After course p b c) :
    After course p a c := ⟨left.1, right.2.1, Nat.lt_trans left.2.2 right.2.2⟩

theorem After.ne {p a b : Nat} (after : After course p a b) : a ≠ b := by
  rintro rfl; exact Nat.lt_irrefl _ after.2.2

/-- **What `Keeps` asks of the arms that send.** -/
theorem Travels.sends (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup)
    (member : n ∈ image.nodes) (travels : Travels image course s n e r) :
    ∀ c ∈ r.children, Arrives c →
      (∀ m ∈ image.nodes, m.id = c.target → m ≠ n → c.payload ∉ (s.localState m).wireCopies) ∧
      (c.target = n.id → c.payload ∉ r.nextState.wireCopies) ∧
      ∀ b ∈ s.pending, b ≠ e → Arrives b → b.target = c.target → b.payload ≠ c.payload := by
  intro c child came
  rcases (travels.leaves c child came).2 with ⟨here, next⟩ | ⟨unused, _, gone⟩
  · have ahead := next.after (distinct _)
    obtain ⟨behind, still⟩ := on.queued n member _ here
    refine ⟨fun m declared aim ne holds => ?_, fun home => absurd home.symm ahead.ne,
      fun b old _ comes _ => still b old comes⟩
    exact ((behind m declared ne holds).trans ahead).ne aim
  · exact ⟨fun m declared _ _ => unused.1 m declared, fun home held => (gone held).ne home.symm,
      fun b old _ comes _ => unused.2 b old comes⟩

/-- **Every arm keeps `OnCourse`** once it has its `Travels`. -/
theorem OnCourse.step (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup)
    (canonical : CanonicalPending s.pending) (ids : UniqueNodeIds image)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (target : n.id = e.target)
    (travels : Travels image course s n e r) :
    OnCourse image course (materializeScalarResult image n e r s) := by
  have here : (materializeScalarResult image n e r s).localState n = r.nextState := by
    simp [materializeScalarResult]
  have away : ∀ m, m ≠ n → (materializeScalarResult image n e r s).localState m = s.localState m :=
    fun m ne => by simp [materializeScalarResult, ne]
  have pending := @pending_after _ image s n e r canonical
  -- A copy that LP `n` holds after the call was here, came with the event, or is new.
  have origin : ∀ p ∈ r.nextState.wireCopies, p ∈ (s.localState n).wireCopies ∨
      (Arrives e ∧ p = e.payload) ∨ (Unused image s p ∧ n.id ∈ course p) := by
    intro p mem
    rcases List.mem_append.mp mem with waits | sends
    · rcases travels.joins p waits with old | rest
      · exact .inl (List.mem_append_left _ old)
      · exact .inr rest
    · rcases travels.serves p sends with old | ⟨c, child, came, rfl⟩
      · exact .inl old
      · rcases (travels.leaves c child came).2 with ⟨queued, _⟩ | ⟨unused, _, ahead⟩
        · exact .inl (List.mem_append_left _ queued)
        · exact .inr (.inr ⟨unused, (ahead mem).1⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m declared p mem
    by_cases eq : m = n
    · subst eq
      rw [here] at mem
      rcases origin p mem with old | ⟨came, rfl⟩ | ⟨_, starts⟩
      · exact on.held m declared p old
      · exact target ▸ (on.flying e live came).1
      · exact starts
    · rw [away m eq] at mem; exact on.held m declared p mem
  · intro k declared p mem
    by_cases eq : k = n
    · subst eq
      rw [here] at mem
      have quiet : ∀ c ∈ r.children, Arrives c → c.payload ≠ p := fun c child came same =>
        (travels.leaves c child came).1 (same ▸ mem)
      rcases travels.joins p mem with old | ⟨came, rfl⟩ | ⟨unused, _⟩
      · obtain ⟨behind, still⟩ := on.queued k declared p old
        refine ⟨fun m dm ne holds => behind m dm ne (away m ne ▸ holds), fun b mb comes => ?_⟩
        rcases pending b mb with child | ⟨old, _⟩
        · exact quiet b child comes
        · exact still b old comes
      · refine ⟨fun m dm ne holds => target ▸ (on.flying e live came).2 m dm (away m ne ▸ holds),
          fun b mb comes same => ?_⟩
        rcases pending b mb with child | ⟨old, ne⟩
        · exact quiet b child comes same
        · exact ne (on.single b old e live comes came same)
      · refine ⟨fun m dm ne holds => absurd (away m ne ▸ holds) (unused.1 m dm),
          fun b mb comes => ?_⟩
        rcases pending b mb with child | ⟨old, _⟩
        · exact quiet b child comes
        · exact unused.2 b old comes
    · rw [away k eq] at mem
      obtain ⟨behind, still⟩ := on.queued k declared p mem
      have holdsK := List.mem_append_left (s.localState k).committedService mem
      refine ⟨fun m dm ne holds => ?_, fun b mb comes same => ?_⟩
      · by_cases at' : m = n
        · subst at'
          rw [here] at holds
          rcases origin p holds with old | ⟨came, rfl⟩ | ⟨unused, _⟩
          · exact behind m dm ne old
          · exact absurd rfl (still e live came)
          · exact absurd holdsK (unused.1 k declared)
        · exact behind m dm ne (away m at' ▸ holds)
      · rcases pending b mb with child | ⟨old, _⟩
        · rcases (travels.leaves b child comes).2 with ⟨queued, _⟩ | ⟨unused, _⟩
          · rw [same] at queued
            have one := behind n member (Ne.symm eq) (List.mem_append_left _ queued)
            have two := (on.queued n member p queued).1 k declared eq holdsK
            exact (one.trans two).ne rfl
          · exact unused.1 k declared (same ▸ holdsK)
        · exact still b old comes same
  · intro b mb comes
    rcases pending b mb with child | ⟨old, ne⟩
    · rcases (travels.leaves b child comes).2 with ⟨queued, next⟩ | ⟨unused, starts, gone⟩
      · have ahead := next.after (distinct _)
        refine ⟨ahead.2.1, fun m dm holds => ?_⟩
        by_cases eq : m = n
        · subst eq; exact ahead
        · exact ((on.queued n member _ queued).1 m dm eq (away m eq ▸ holds)).trans ahead
      · refine ⟨starts, fun m dm holds => ?_⟩
        by_cases eq : m = n
        · subst eq; rw [here] at holds; exact gone holds
        · exact absurd (away m eq ▸ holds) (unused.1 m dm)
    · obtain ⟨inside, behind⟩ := on.flying b old comes
      refine ⟨inside, fun m dm holds => ?_⟩
      by_cases eq : m = n
      · subst eq
        rw [here] at holds
        rcases origin _ holds with before | ⟨came, same⟩ | ⟨unused, _⟩
        · exact behind m dm before
        · exact absurd (on.single b old e live comes came same) ne
        · exact absurd rfl (unused.2 b old comes)
      · exact behind m dm (away m eq ▸ holds)
  · have cross : ∀ c ∈ r.children, ∀ b ∈ s.pending, Arrives c → Arrives b →
        c.payload = b.payload → False := by
      intro c child b old came comes same
      rcases (travels.leaves c child came).2 with ⟨queued, _⟩ | ⟨unused, _⟩
      · exact (on.queued n member _ queued).2 b old comes same.symm
      · exact unused.2 b old comes same.symm
    intro a ma b mb ca cb same
    rcases pending a ma with x | ⟨x, _⟩ <;> rcases pending b mb with y | ⟨y, _⟩
    · exact travels.once a x b y ca cb same
    · exact (cross a x b y ca cb same).elim
    · exact (cross b y a x cb ca same.symm).elim
    · exact on.single a x b y ca cb same

end DispatchProof
