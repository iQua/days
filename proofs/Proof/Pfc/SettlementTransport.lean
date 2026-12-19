import Proof.Pfc.HostRole

/-! Backpressure across a transport decision. The two frontiers, pacer
and window floor come from the ordinary RoCE transition. No choice of
controller, class gate or set update is a transport input. -/

namespace PfcControl.HostRole

open LeanGuard.Days LeanGuard.Days.Semantics

/-- A restart still has work to do, and no tick is pending. -/
def ParkedWork (cfg : Roce.SenderConfig) (s : Roce.SenderState) : Prop :=
  s.pacer = .parked ∧ s.nextPsn < cfg.totalBytes ∧ s.sndUna < cfg.totalBytes

variable {cfg : Roce.SenderConfig} {s : Roce.SenderState} {rate : Nat}

private theorem settled {k : Roce.Status}
    (h : ParkedWork cfg (Roce.settle cfg rate s k)) :
    s.pacer ≠ .armed ∧ k ≠ .stopped ∧ s.nextPsn < cfg.totalBytes ∧ s.sndUna < cfg.totalBytes := by
  have work : s.nextPsn < cfg.totalBytes ∧ s.sndUna < cfg.totalBytes := h.2
  have park := h.1
  simp only [Roce.settle, Nat.not_le_of_lt work.2, ite_false] at park
  split at park
  · contradiction
  · rename_i off
    exact ⟨off, fun hs => by simp [hs] at park, work⟩

private theorem restarted (cfg : Roce.SenderConfig) (rate now : Nat)
    (withinStop reanchor : Bool) (s : Roce.SenderState) :
    let r := (Roce.restart cfg now withinStop reanchor s).1
    ¬ ParkedWork cfg (Roce.settle cfg rate r r.status) := by
  intro r h
  obtain ⟨off, live, pending, unfinished⟩ := settled h
  unfold r Roce.restart at off live pending unfinished
  split at off <;> rename_i test
  · simp only [test, ↓reduceIte] at live pending unfinished
    simp [off, Nat.not_le_of_lt pending, Nat.not_le_of_lt unfinished] at test
  · cases withinStop <;> simp [test] at off live

private theorem feedback_source (cfg : Roce.SenderConfig) (s : Roce.SenderState)
    (rate now ack due : Nat) (nack echo withinStop : Bool)
    (stop : s.pacer = .stopped → s.status = .stopped) :
    ParkedWork cfg (Roce.onFeedback cfg rate now ack due nack (some echo) withinStop none s).state →
      ParkedWork cfg s := by
  rw [Roce.onFeedback]
  by_cases stale : (if nack then ack < s.sndUna else ack ≤ s.sndUna)
  · rw [ite_eq_left stale]
    intro h
    obtain ⟨off, live, work⟩ := settled h
    refine ⟨?_, work⟩
    cases hp : s.pacer <;> simp_all
  · rw [ite_eq_right stale]
    let timed := Roce.withDeadline cfg
      { s with
        sndUna := max s.sndUna ack
        nextPsn := if nack then max s.sndUna ack else max s.nextPsn (max s.sndUna ack) }
      (some (now + cfg.rtoNs))
    have once : (if timed.pacer = .armed || timed.nextPsn ≥ cfg.totalBytes ||
        timed.sndUna ≥ cfg.totalBytes then (timed, none)
        else Roce.restart cfg now withinStop false timed) =
        Roce.restart cfg now withinStop false timed := by
      split
      · rename_i held
        rw [Roce.restart, ite_eq_left held]
      · rfl
    change ParkedWork cfg (Roce.settle cfg rate
      (if timed.pacer = .armed || timed.nextPsn ≥ cfg.totalBytes ||
        timed.sndUna ≥ cfg.totalBytes then (timed, none)
        else Roce.restart cfg now withinStop false timed).1
      (if timed.pacer = .armed || timed.nextPsn ≥ cfg.totalBytes ||
        timed.sndUna ≥ cfg.totalBytes then (timed, none)
        else Roce.restart cfg now withinStop false timed).1.status) → _
    rw [once]
    exact fun h => False.elim (restarted cfg rate now withinStop false timed h)

theorem member_work {t : Roce.SenderState} {window active : Bool}
    {mask : Pfc.PauseMask} {priority : Nat} :
    Host.member active window mask priority cfg t ↔
      active ∧ window = false ∧ Pfc.eligible mask priority = false ∧ ParkedWork cfg t := by
  simp [Host.member, ParkedWork, and_assoc]

/-- A transport response cannot create a pause park. A parked sender
can stay in its previous class, or leave if restarted or finished.
The result includes stale feedback and window parks during a pause. -/
theorem Response.inventory (action : Response) (cfg : Roce.SenderConfig) (s : Roce.SenderState)
    (rate now due : Nat) (withinStop : Bool) (floor : Option Nat)
    (stop : s.pacer = .stopped → s.status = .stopped)
    (active : Bool) (mask : Pfc.PauseMask) (priority : Nat) :
    let (t, window) := action.outcome cfg s rate now due withinStop floor
    Host.member active window mask priority cfg t ↔
      Host.member active floor.isSome mask priority cfg s ∧ ParkedWork cfg t := by
  dsimp only
  rw [member_work, member_work]
  cases action with
  | timeout =>
    have clear := restarted cfg rate now withinStop false
      (Roce.withDeadline cfg {s with nextPsn := s.sndUna} (some (now + cfg.rtoNs)))
    simp [Response.outcome, Roce.onTimeout, clear]
  | feedback nack ack echo =>
    cases floor with
    | none =>
      let t := (Roce.onFeedback cfg rate now ack due nack (some echo) withinStop none s).state
      have source : ParkedWork cfg t → ParkedWork cfg s :=
        feedback_source cfg s rate now ack due nack echo withinStop stop
      simp only [Response.outcome, Option.isSome_none, Bool.false_and]
      exact ⟨fun ⟨a, _, p, w⟩ => ⟨⟨a, trivial, p, source w⟩, w⟩,
        fun ⟨⟨a, _, p, _⟩, w⟩ => ⟨a, trivial, p, w⟩⟩
    | some f =>
      simp only [Response.outcome, Option.isSome_some, Bool.true_and,
        Bool.true_eq_false, and_false, false_and, iff_false]
      rintro ⟨_, quiet, _, parked, _, unfinished⟩
      simp [parked, unfinished] at quiet

end PfcControl.HostRole
