import Proof.RoceTick.Exact

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- Ticks alone cannot remove a pending timeout. A fresh send only
    starts a timeout if no earlier packet was outstanding. -/
theorem keep_deadline (c : SenderConfig) (rate now due : Nat) (inside : Bool)
    (s : SenderState) (why : Option TickPark) (t : Nat)
    (valid : validSenderState c s) (old : s.rtoDeadlineNs = some t) :
    (reference c rate now due inside s why).state.rtoDeadlineNs = some t := by
  have outstanding : c.rtoNs ≠ 0 ∧ s.sndUna < s.bytesEmitted := by
    simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
    have timed := valid.2.2.2.2.2.2.2.2.1
    simpa [old] using timed.symm
  have paid : (debit c rate now s).1.rtoDeadlineNs = some t := by
    simp only [debit, withDeadline]
    split
    · split
      · have advance : s.sndUna <
          (if s.nextPsn < s.bytesEmitted then s.bytesEmitted else s.nextPsn + packetSize c s.nextPsn) := by
          split <;> omega
        simp [old, outstanding.1, outstanding.2, advance]
      · exact old
    · exact old
  match why with
  | some .ClassPaused | some .WindowBlocked => exact old
  | none =>
    rw [reference, factor, finish_cases]
    dsimp only
    split_ifs <;> exact paid

def Stable (s : World) : Prop :=
  ∀ id a, s.pairs id = some a → Steady a

def Timeout (s : World) (id t : Nat) : Prop :=
  ∃ a, s.pairs id = some a ∧ a.view.rtoDeadlineNs = some t

theorem Dispatch.ready {d : Network} {s : World} {a : Pair} {k : event.EventKey}
    (arrive : Dispatch d s a k) (stable : Stable s) :
    Steady a ∧ Ready (params d s a k) a.g a.r k := by
  have h := arrive.previous
  have active : Steady a := by
    cases hp : s.pairs a.flow with
    | none =>
      rw [hp] at h
      exact h.1
    | some b =>
      rw [hp] at h
      change b = a at h
      exact h ▸ stable _ _ hp
  exact ⟨active, active.config, active.state, arrive.armed, arrive.departure, rfl, arrive.phase⟩

theorem Stable.after {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    (stable : Stable s) (arrive : Dispatch d s a k)
    (h : Faithful (params d s a k) a.g a.r false o) : Stable (write d s a o) := by
  obtain ⟨before, ready⟩ := arrive.ready stable
  intro id b eq
  by_cases same : id = a.flow
  · simp [write, same] at eq
    rw [← eq]
    exact steady_next _ _ _ _ before ready h
  · simp [write, same] at eq
    exact stable _ _ eq

theorem carries_deadline {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    (steady : Steady a) (h : Faithful (params d s a k) a.g a.r false o)
    {t : Nat} (ht : a.view.rtoDeadlineNs = some t) :
    Timeout (write d s a o) a.flow t := by
  refine ⟨advance a o, by simp [write], ?_⟩
  change (senderState o.landing.g o.landing.r).rtoDeadlineNs = _
  rw [h.scheduled.observed.state]
  exact keep_deadline _ _ _ _ _ _ _ _ steady.state ht

theorem Dispatch.bounded {d : Network} {s : World} {a : Pair} {k : event.EventKey}
    (arrive : Dispatch d s a k) : k.time_ns.val ≤ limit d.stop.val d.horizon := by
  unfold limit
  cases hh : d.horizon with
  | none => exact arrive.within
  | some x =>
    have bound := arrive.early _ hh
    simp only [Option.any_some, Option.getD_some]
    split
    · omega
    · exact arrive.within

end RoceTickProof
