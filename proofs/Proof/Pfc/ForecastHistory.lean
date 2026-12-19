import Proof.Pfc.Threshold

namespace PfcControl.Validated.Forecast

open LeanGuard.Days.LinkReplay (Monitor)
open LeanGuard.Days.Semantics
open Threshold

/-- Count requests, including repeated requests separated by silent
updates, and never count an occupancy-only record as a frame. -/
def emitted (u : Update) : Nat :=
  (u.record.bind Record.request).isSome.toNat

/-- A finite execution projected to one priority of one ingress.
The policy may vary on every step. A veto or policy drop still consumes
an arrival opportunity. Drains are unrestricted in number. -/
inductive History : Monitor → Nat → Nat → Prop
  | stop (m : Monitor) : History m 0 0
  | arrival {ε : Type} {m n : Monitor} {t : Trigger} {policy : Except ε Aqm.Action}
      {a : Arrival} {packets frames : Nat}
      (step : arrive t (some m) policy = .ok a) (state : a.update.state = some n)
      (tail : History n packets frames) :
      History m (packets + 1) (emitted a.update + frames)
  | service {m n : Monitor} {t : Trigger} {u : Update} {packets frames : Nat}
      (step : drain t (some m) = some u) (state : u.state = some n)
      (tail : History n packets frames) :
      History m packets (emitted u + frames)

private theorem changed {m n : Monitor} {t : Trigger} {action : Movement} {depth : Nat}
    (valid : Valid m) (space : depth ≤ m.capacity)
    (state : (change t m action depth).state = some n) :
    Valid n ∧ n.xoff = m.xoff := by
  cases held : m.asserted <;>
    simp [change, Pfc.occupancyTransition, held] at state <;> split at state <;>
    rw [← state] <;> simp [Valid, held] at valid ⊢ <;> omega

private theorem arrived {ε : Type} {m n : Monitor} {t : Trigger}
    {policy : Except ε Aqm.Action} {a : Arrival}
    (step : arrive t (some m) policy = .ok a) (state : a.update.state = some n)
    (valid : Valid m) : Valid n ∧ n.xoff = m.xoff ∧
      (m.xoff = 0 → emitted a.update = 0) := by
  unfold arrive at step
  split at step
  case isTrue =>
    cases step
    cases state
    exact ⟨valid, rfl, fun _ => rfl⟩
  case isFalse fits =>
    cases policy with
    | error _ => cases step
    | ok choice =>
      cases step
      simp only at state ⊢
      split
      case isTrue skip =>
        rw [ite_eq_left skip] at state
        cases state
        exact ⟨valid, rfl, fun _ => rfl⟩
      case isFalse committed =>
        rw [ite_eq_right committed] at state
        have on : m.xoff ≠ 0 := fun off => committed (.inl off)
        have space : m.occupancy + t.bytes ≤ m.capacity := by
          simpa [overflow, on] using fits
        exact ⟨(changed valid space state).1, (changed valid space state).2,
          fun off => (on off).elim⟩

private theorem drained {m n : Monitor} {t : Trigger} {u : Update}
    (step : drain t (some m) = some u) (state : u.state = some n)
    (valid : Valid m) :
    Valid n ∧ n.xoff = m.xoff ∧
      (m.xoff = 0 → emitted u = 0) ∧
      emitted u + n.asserted.toNat ≤ m.asserted.toNat := by
  rw [drain] at step
  split at step
  case isTrue =>
    cases step
    cases state
    exact ⟨valid, rfl, fun _ => rfl, by simp [emitted]⟩
  case isFalse on =>
    split at step
    case isFalse => contradiction
    case isTrue =>
      cases step
      obtain ⟨preserved, same⟩ :=
        changed valid (Nat.le_trans (Nat.sub_le _ _) (valid.resolve_left on).2.2.1) state
      refine ⟨preserved, same, fun off => (on off).elim, ?_⟩
      cases held : m.asserted
      · have below : m.occupancy - t.bytes < m.xoff := by
          have clear := (valid.resolve_left on).2.2.2
          simp [held] at clear
          omega
        simp [change, Pfc.occupancyTransition, held, Nat.not_le.mpr below] at state
        rw [← state]
        simp [emitted, change, Pfc.occupancyTransition, held, Nat.not_le.mpr below, Record.request]
      · simp [change, Pfc.occupancyTransition, held] at state
        split at state <;> rw [← state] <;>
          simp [emitted, change, Pfc.occupancyTransition, Record.request, *]

/-- A PAUSE can only consume an arrival. A RESUME spends the matching
assertion, including one that predates the checkpoint. -/
theorem History.spent {m : Monitor} {packets frames : Nat}
    (h : History m packets frames) (valid : Valid m) :
    frames ≤ if m.xoff = 0 then 0 else 2 * packets + m.asserted.toNat := by
  induction h with
  | stop => exact Nat.zero_le _
  | @arrival _ m n _ _ a _ _ step state _ ih =>
    obtain ⟨next, same, off⟩ := arrived step state valid
    have bound := ih next
    rw [same] at bound
    split
    case isTrue idle =>
      rw [off idle]
      simp [idle] at bound
      omega
    case isFalse on =>
      rw [ite_eq_right on] at bound
      have single : emitted a.update ≤ 1 := by
        unfold emitted
        cases (a.update.record.bind Record.request).isSome <;> decide
      cases bit : n.asserted <;> rw [bit] at bound <;> simp at bound <;> omega
  | service step state _ ih =>
    obtain ⟨next, same, off, release⟩ := drained step state valid
    have bound := ih next
    rw [same] at bound
    split
    case isTrue idle =>
      rw [off idle]
      simp [idle] at bound
      omega
    case isFalse on =>
      rw [ite_eq_right on] at bound
      omega

end PfcControl.Validated.Forecast
