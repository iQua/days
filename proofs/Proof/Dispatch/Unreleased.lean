import Proof.Dispatch.TcpCounts

/-! # A TCP stage that is not released has sent nothing

What a call owes for this fact. The shipped code sets `activated` before it starts the sender
of a stage. Only TCP needs the fact: a released TCP sender arms its first timer, and the effect
of an ACK says that this sender had none before. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime

variable {l l' : List image.FlowGeneratorState} {stages stages' : List (Option image.CollectiveStage)} {o : Scores}

/-- A host without stage records. -/
theorem Unreleased.bare (none' : ∀ o ∈ stages, o = none) : Unreleased o l stages :=
  fun _ _ _ _ _ there => nomatch none' _ (List.mem_of_getElem? there)

/-- **A call that writes any number of senders and no stage record** owes the fact for each TCP
    sender that it may have changed. -/
theorem Unreleased.kept (old : Unreleased o l stages)
    (each : ∀ (i : Nat) (g' : image.FlowGeneratorState), l'[i]? = some g' → ∃ g : image.FlowGeneratorState,
      l[i]? = some g ∧ ∀ t', g'.kind = .Tcp t' → ∃ t, g.kind = .Tcp t ∧ (AtRest o g → AtRest o g')) :
    Unreleased o l' stages := by
  intro i g' s t' at' stage waits tcp
  obtain ⟨g, before, keeps⟩ := each i g' at'
  obtain ⟨t, kind, keeps⟩ := keeps t' tcp
  exact keeps (old i g s t before stage waits kind)

/-- A sender keeps its transport, so one that is not TCP does not become TCP. -/
theorem not_tcp {g g' : image.FlowGeneratorState} (same : fixedOf g' = fixedOf g)
    (other : ∀ t, g.kind ≠ .Tcp t) : ∀ t, g'.kind ≠ .Tcp t := by
  intro t is
  have same := congrArg Prod.snd same
  simp only [fixedOf, is] at same
  cases kind : g.kind <;> rw [kind] at same <;> first | exact other _ kind | cases same

/-- **A call that writes one sender which is not TCP owes nothing more.** `same` is what the arm
    proves for `Renewed.fixed`. -/
theorem Unreleased.set (old : Unreleased o l stages) {i : Nat} {g g' : image.FlowGeneratorState}
    (at' : l[i]? = some g) (same : fixedOf g' = fixedOf g) (other : ∀ t, g.kind ≠ .Tcp t) :
    Unreleased o (l.set i g') stages := by
  refine old.kept fun j h' there => ?_
  by_cases eq : i = j
  · subst eq
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
    obtain rfl := Option.some.inj ((List.getElem?_set_self inside).symm.trans there)
    exact ⟨g, at', fun t is => absurd is (not_tcp same other t)⟩
  · rw [List.getElem?_set_ne eq] at there
    exact ⟨h', there, fun t is => ⟨t, is, id⟩⟩

/-- **A call that writes one TCP sender**: an ACK, a timeout or a first segment. -/
theorem Unreleased.set_tcp (old : Unreleased o l stages) {i : Nat} {g g' : image.FlowGeneratorState}
    {t : image.TcpGenerator} (at' : l[i]? = some g) (kind : g.kind = .Tcp t)
    (keeps : ∀ s, stages[i]? = some (some s) → s.activated = false → AtRest o g → AtRest o g') :
    Unreleased o (l.set i g') stages := by
  intro j h s u there stage waits tcp
  by_cases eq : i = j
  · subst eq
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
    obtain rfl := Option.some.inj ((List.getElem?_set_self inside).symm.trans there)
    exact keeps s stage waits (old i g s t at' stage waits kind)
  · rw [List.getElem?_set_ne eq] at there
    exact old j h s u there stage waits tcp

/-- **A call that writes stage records**, if it takes back no release. -/
theorem Unreleased.released (old : Unreleased o l stages)
    (back : ∀ (i : Nat) (s' : image.CollectiveStage), stages'[i]? = some (some s') → s'.activated = false →
      ∃ s : image.CollectiveStage, stages[i]? = some (some s) ∧ s.activated = false) : Unreleased o l stages' := by
  intro i g s' t at' stage waits tcp
  obtain ⟨s, before, off⟩ := back i s' stage waits
  exact old i g s t at' before off tcp

/-- A sender that has sent nothing has no timer, by its counters. -/
theorem Unsent.unarmed {g : image.FlowGeneratorState} {t : image.TcpGenerator} {sel : Option roce_selective.HostSelectiveRoceState}
    (unsent : Unsent g) (kind : g.kind = .Tcp t) (counted : Counted sel g) : t.active_timer = none := by
  have zero := unsent.2 t kind
  unfold Counted at counted
  rw [kind] at counted
  cases armed : t.active_timer with
  | none => rfl
  | some timer => have := (counted.2.2.2.2.1 timer armed).1; omega

/-- **A sender without BBR that waits for its stage has no timer.** -/
theorem Unreleased.unarmed (old : Unreleased o l stages) {i : Nat} {g : image.FlowGeneratorState}
    {s : image.CollectiveStage} {t : image.TcpGenerator} {sel : Option roce_selective.HostSelectiveRoceState}
    (at' : l[i]? = some g) (stage : stages[i]? = some (some s)) (waits : s.activated = false)
    (kind : g.kind = .Tcp t) (counted : Counted sel g) (free : ¬ WithBbr o g.flow) : t.active_timer = none :=
  ((old i g s t at' stage waits kind).1 free).unarmed kind counted

/-- **A TCP sender at rest without a timer has nothing in flight.** -/
theorem AtRest.calm {g : image.FlowGeneratorState} {sel : Option roce_selective.HostSelectiveRoceState}
    (rest : AtRest o g) (counted : Counted sel g) : Watched g := by
  by_cases on : WithBbr o g.flow
  · exact rest.2 on
  · intro t kind _
    have zero := (rest.1 on).2 t kind
    have := ((TcpCounts.counted_tcp kind).mp counted).1.flight
    omega

end DispatchProof.HostArm
