import Proof.Selective.Restart

/-! # When a selective sender waits for the link of its host

The link stops the pacer of a sender that has data to send. The sender then has no next tick, and its window did not stop it.
`Held` says this of the state of the code, and the lemmas here say which steps of the specification can leave a sender so: a
restart never does. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status restartTime)

/-- The sender has data to send and no next tick. -/
def waitsOn (c : Config) (x : SelectiveSenderState) : Bool := x.pacer = .parked && hasSendWork c x

/-- **The sender waits for the link**: it has data to send and no next tick, and its window did not stop it. -/
def Held (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop :=
  waitsOn (selectiveConfig r s 0) (selectiveSenderState g r s) = true ∧ r.window_parked = false

/-- A choice of the pacer after which the sender has data to send and no next tick. -/
def Rested (c : Config) (y : SelectiveSenderState) : Prop :=
  y.pacer ≠ .armed ∧ hasSendWork c y = true ∧ y.status ≠ .stopped

theorem settle_waits_at {c : Config} {b : Nat} {y : SelectiveSenderState} {q : Status}
    (waits : waitsOn c (settleSelective c b y q) = true) : y.pacer ≠ .armed ∧ hasSendWork c y = true ∧ q ≠ .stopped := by
  simp only [waitsOn, Bool.and_eq_true, decide_eq_true_eq, settle_work] at waits
  obtain ⟨parked, work⟩ := waits
  have off : y.pacer ≠ .armed := fun on => by
    rw [(settle_armed c b y q).mpr on] at parked; cases parked
  refine ⟨off, work, fun stop => ?_⟩
  rw [settle_parked c b y q work off, ite_eq_left stop] at parked
  cases parked

theorem settle_waits {c : Config} {b : Nat} {y : SelectiveSenderState}
    (waits : waitsOn c (settleSelective c b y y.status) = true) : Rested c y := settle_waits_at waits

theorem state_waits {g r s} {c : Config} :
    waitsOn c (selectiveSenderState g r s) = true ↔ Rested c (selectiveSenderState g r s) := by
  simp only [waitsOn, Rested, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨parked, work⟩
    refine ⟨fun on => (by rw [on] at parked; cases parked), work, fun stop => ?_⟩
    simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at work
    have live : s.exhausted = false := work.1.1
    have stop : status g.next_emission.status = .stopped := stop
    simp only [selectiveSenderState, selectivePacer, live] at parked
    cases is : g.next_emission.status <;> rw [is] at stop parked <;> cases stop <;>
      cases on : r.pacer_armed <;> simp [on, status] at parked
  · rintro ⟨off, work, going⟩
    refine ⟨?_, work⟩
    simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at work
    have live : s.exhausted = false := work.1.1
    have going : status g.next_emission.status ≠ .stopped := going
    have arm : r.pacer_armed = false := Bool.eq_false_iff.mpr fun on => off (state_armed.mpr on)
    simp only [selectiveSenderState, selectivePacer, live, arm]
    cases is : g.next_emission.status <;> rw [is] at going <;> simp [status] at going ⊢

theorem restart_never (c : Config) (now : Nat) (w clocked : Bool) (x : SelectiveSenderState) :
    ¬Rested c (restartSelective c now w clocked x).1 := by
  rintro ⟨off, work, going⟩
  unfold restartSelective at off work going
  split at off
  · rename_i idle
    rw [ite_eq_left idle] at work
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at idle
    rcases idle with on | none'
    · exact off on
    · rw [none'] at work; cases work
  · rename_i idle
    rw [ite_eq_right idle] at going
    cases w
    · exact going rfl
    · exact off rfl

theorem restartFeedback_never (c : Config) (b now due : Nat) (w : Bool) (x : SelectiveSenderState) :
    ¬Rested c (restartFeedback c b now due w none x).1 := by
  have grid : restartFeedback c b now due w none x = restartSelective c now w false x := by
    unfold restartFeedback restartSelective
    split <;> rfl
  rw [grid]; exact restart_never _ _ _ _ _

section
variable {α β : Type} {P : β → Prop}

private def Gives (m : Result β) (P : β → Prop) : Prop := ∀ v, m = ok v → P v

private theorem Gives.pure {v : β} (h : P v) : Gives (ok v) P := fun w eq => by
  rw [ok.injEq] at eq; subst eq; exact h

private theorem Gives.bind {m : Result α} {f : α → Result β} (h : ∀ a, m = ok a → Gives (f a) P) : Gives (m >>= f) P := fun v eq => by
  obtain ⟨a, one, two⟩ := bind_eq_ok eq
  exact h a one v two

private theorem Gives.either {c : Prop} [Decidable c] {m n : Result β} (yes : c → Gives m P) (no : ¬c → Gives n P) :
    Gives (if c then m else n) P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

end

/-- The restart arms the pacer, or stops at the end of the run, or leaves it to the window, or there is nothing to send. -/
private theorem restart_gives {g r s} {now stop : U64} {feedback : Bool} :
    Gives (restart_selective_pacer g r s now stop feedback) fun v => ∀ o, v.1 = .Ok o →
      v.2.2.pacer_armed = true ∨ v.2.1.next_emission.status = .Stopped ∨ v.2.2 = r ∧ r.window_parked = true ∨
      has_send_work {r with window_parked := false} s = ok false ∧ v.2.1 = g ∧ v.2.2 = {r with window_parked := false} := by
  unfold restart_selective_pacer
  repeat' first
    | refine Gives.either (fun _ => ?_) (fun _ => ?_)
    | refine Gives.bind fun _ _ => ?_
    | refine Gives.pure ?_
    | split
  all_goals intro o is
  all_goals first
    | exact .inl ‹_›
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl ⟨rfl, ‹_›⟩))
    | (rename_i residual _ v refused
       obtain rfl : v = .Ok o := is
       cases residual with
        | Ok x => cases x
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at refused)
    | (rename_i no; obtain rfl := Bool.eq_false_iff.mpr no; exact .inr (.inr (.inr ⟨‹_›, rfl, rfl⟩)))

/-- **The code that restarts a pacer leaves no sender that waits for the link.** -/
theorem restart_leaves {g r s g1 r1} {now stop : U64} {feedback : Bool} {o : Option U64} (ack : Nat) (inv : SenderInv g r s)
    (run : restart_selective_pacer g r s now stop feedback = ok (.Ok o, g1, r1))
    (rested : Rested (selectiveConfig r s ack) (selectiveSenderState g1 r1 s)) : r1.window_parked = r.window_parked ∧ r.window_parked = true := by
  rcases restart_gives _ run o rfl with on | stopped | ⟨rfl, parked⟩ | ⟨none', eq, eq'⟩
  · exact absurd (state_armed.mpr on) rested.1
  · exact absurd (by change status g1.next_emission.status = _; rw [show g1.next_emission.status = _ from stopped]; rfl) rested.2.2
  · exact ⟨rfl, parked⟩
  · dsimp only at eq eq'
    subst eq eq'
    rw [has_send_work_refines (g := g1) (r := {r with window_parked := false}) (ackSize := ack) (facts_iff.mpr {inv.facts with}), ok.injEq] at none'
    exact absurd (rested.2.1.symm.trans none') (by simp)

/-- A sender that gave up does not wait. -/
theorem dead_waits {g r s} (c : Config) (dead : s.exhausted = true) : ¬waitsOn c (selectiveSenderState g r s) = true := by
  intro waits
  simp only [waitsOn, hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at waits
  exact absurd (dead.symm.trans (show s.exhausted = false from waits.2.1.1)) (by simp)

/-- The sides of `Reacted.held` when the step leaves a sender that does not wait. -/
theorem held_off {g g' r r' s s'} {y : SelectiveSenderState} (state : selectiveSenderState g' r' s' = y)
    (config : selectiveConfig r' s' 0 = selectiveConfig r s 0) (off : ¬waitsOn (selectiveConfig r s 0) y = true) :
    Held g' r' s' ↔ Held g r s ∧ waitsOn (selectiveConfig r s 0) y = true := by
  unfold Held
  rw [state, config]
  exact ⟨fun h => absurd h.1 off, fun h => absurd h.2 off⟩

/-- The sides of `Reacted.held` when the step leaves a sender that waits. -/
theorem held_on {g g' r r' s s'} {y : SelectiveSenderState} (state : selectiveSenderState g' r' s' = y)
    (config : selectiveConfig r' s' 0 = selectiveConfig r s 0) (window : r'.window_parked = r.window_parked)
    (before : r.window_parked = false → waitsOn (selectiveConfig r s 0) (selectiveSenderState g r s) = true) :
    Held g' r' s' ↔ Held g r s ∧ waitsOn (selectiveConfig r s 0) y = true := by
  unfold Held
  rw [state, config, window]
  exact ⟨fun h => ⟨⟨before h.2, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

end SelectiveProof
