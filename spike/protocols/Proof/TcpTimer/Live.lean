import Proof.TcpTimer.Feedback
import Proof.TcpTimer.Minimum

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel RustTcpTimer.scalar
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog
open private Timer Timer.attempt Timer.deadline Flow Flow.state State.timer feedback matchesTimer
  from LeanGuard.Days.TcpWitness

/-- A time-only query needs the same set of pending timestamps. It is
    insensitive to multiplicity, phase, and order among equal times. -/
def SameTimes (s : FutureEvents) (r : RadixFutureEvents) : Prop :=
  ∀ t, (∃ k ∈ pendingKeys s, k.time_ns = t) ↔ queuedAt r t ∨ timerAt r.timers t

theorem peek_agrees (s : FutureEvents) (r : RadixFutureEvents)
    (hs : Ordered s.timers) (hh : HeapOrdered s.heap.entries)
    (hr : Ordered r.timers) (valid : RadixValid r) (same : SameTimes s r) :
    ScalarFutureEvents.peek_min_time_ns (.Small s) =
      ScalarFutureEvents.peek_min_time_ns (.Radix r) := by
  obtain ⟨a, small, left⟩ := small_minimum s hh hs
  obtain ⟨b, radix, right⟩ := radix_minimum r valid hr
  rw [small, radix]
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact False.elim (left b ((same b).mpr right.1))
  | some a =>
    cases b with
    | none => exact False.elim (right a ((same a).mp left.1))
    | some b =>
      have ab := left.2 b ((same b).mpr right.1)
      have ba := right.2 a ((same a).mp left.1)
      rw [(UScalar.eq_equiv a b).mpr (Nat.le_antisymm ab ba)]

/-- In the small queue a selected timer key identifies the first map
    entry. No constraints on the relative ordering of equal heap keys. -/
theorem selected_timer (s : FutureEvents) (x : Entry)
    (hs : Ordered s.timers)
    (mem : x ∈ s.timers) (selected : s.peek_key = ok (some x.1)) :
    s.timers = x :: s.timers.tail := by
  rw [small_peek] at selected
  cases tm : s.timers with
  | nil => simp [tm] at mem
  | cons y ys =>
    rw [tm] at mem hs selected
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    have lt := (List.pairwise_cons.mp hs).1 x mem
    have ne : y.1 ≠ x.1 := by
      intro eq
      rw [eq] at lt
      exact DaysExecutor.EventKey.lt_irrefl _ lt
    cases hp : s.heap.entries with
    | nil => simp [hp, nextKey, ne] at selected
    | cons p ps =>
      simp [hp, nextKey] at selected
      split at selected
      · exact False.elim (ne selected)
      · rename_i h
        rw [selected] at h
        exact False.elim (h lt)

theorem timeout_total (src : Source) (f : Flow) (step : Step) (rows : List Row)
    (ht : step.row.event.kind = "timeout") (out : Flow × List Row × Bool × Bool) :
    feedback src f step rows = .ok out ↔
      ∃ p r rs old, step.packet = some p ∧ rows = r :: rs ∧
        State.timer (Flow.state f) = some old ∧ timeoutRow src f step r ∧
        matchesTimer src old step.row.event = true ∧ out = (expired f r, rs, true, false) := by
  cases hp : step.packet with
  | none => simp [feedback, hp, throw, throwThe]
  | some p =>
    cases rows with
    | nil => simp [feedback, hp, ht, throw, throwThe]
    | cons r rs =>
      rw [timeout_feedback_iff src f step r rs p hp ht out]
      cases State.timer (Flow.state f) <;> simp [and_assoc]

private theorem head_test {q : ScalarFutureEvents} {e : Event} {xs : List Entry}
    {src : Source} {old : Timer} {t : SupersededTimer}
    (head : timers q = (e.key, e) :: xs) (hs : Ordered ((e.key, e) :: xs))
    (id : Describes t src old) :
    ScalarFutureEvents.remove_superseded_timer q t = ok (.Ok e, replace q xs) ↔
      matchesTimer src old (view e) = true ∧ e.key.phase.val = 1 := by
  let x := (e.key, e)
  have ix : Indexed [x] := by simp [Indexed, x]
  have test := eligible_iff id ix x List.mem_cons_self
  have run : ScalarFutureEvents.remove_superseded_timer q t =
      ok (reply t ((x :: xs).find? (eligible t)), replace q ((x :: xs).eraseP (eligible t))) := by
    have rm := remove_refines t ((e.key, e) :: xs) hs
    cases q <;> simp only [timers] at head <;>
      simp [ScalarFutureEvents.remove_superseded_timer, FutureEvents.remove_superseded_timer,
        RadixFutureEvents.remove_superseded_timer, rm, head, replace, x]
  rw [run, ← test]
  by_cases matched : eligible t x = true
  · rw [List.find?_cons_of_pos matched, List.eraseP_cons_of_pos matched]
    exact ⟨fun _ => matched, fun _ => rfl⟩
  · rw [List.eraseP_cons_of_neg matched]
    refine ⟨fun eq => False.elim ?_, fun h => False.elim (matched h)⟩
    rw [Result.ok.injEq, Prod.mk.injEq] at eq
    have rest := congrArg timers eq.2
    have project (ys : List Entry) : timers (replace q ys) = ys := by cases q <;> rfl
    simp only [project] at rest
    have mem : x ∈ xs := by rw [← rest]; exact List.mem_cons_self
    exact DaysExecutor.EventKey.lt_irrefl _ ((List.pairwise_cons.mp hs).1 x mem)

/-- The trigger is a queued timeout whose key is the actual minimum.
    The phase check plus LeanGuard feedback accepts it exactly when the
    checked row is valid and the extracted queue operation would remove
    this head as the live timer. This compares identity tests, without
    claiming that timeout dispatch itself cancels the timer. -/
theorem peek_feedback_iff (s : FutureEvents) (q : ScalarFutureEvents)
    (same : timers q = s.timers) (hs : Ordered s.timers)
    (e : Event) (kind : e.kind = .RetransmissionTimeout) (mem : (e.key, e) ∈ s.timers)
    (selected : s.peek_key = ok (some e.key)) (src : Source) (f : Flow) (step : Step)
    (row : step.row.event = view e) (rows : List Row) (out : Flow × List Row × Bool × Bool) :
    feedback src f step rows = .ok out ∧ e.key.phase.val = 1 ↔
      ∃ p r rs old t, step.packet = some p ∧ rows = r :: rs ∧
        State.timer (Flow.state f) = some old ∧ timeoutRow src f step r ∧ Describes t src old ∧
        ScalarFutureEvents.remove_superseded_timer q t =
          ok (.Ok e, replace q s.timers.tail) ∧ out = (expired f r, rs, true, false) := by
  have ht : step.row.event.kind = "timeout" := by simp [row, view, kind, label]
  have head := selected_timer s (e.key, e) hs mem selected
  have sorted : Ordered ((e.key, e) :: s.timers.tail) := by rw [← head]; exact hs
  rw [timeout_total src f step rows ht out, row]
  constructor
  · rintro ⟨⟨p, r, rs, old, packet, rowsEq, live, valid, hit, post⟩, phase⟩
    let t : SupersededTimer := ⟨e.target, e.payload, e.key.time_ns⟩
    have desc : Describes t src old := by
      simp only [matchesTimer, view, witnessKey, Bool.and_eq_true, beq_iff_eq] at hit
      exact ⟨hit.2, hit.1.1.2, hit.1.1.1.2⟩
    exact ⟨p, r, rs, old, t, packet, rowsEq, live, valid, desc,
      (head_test (same.trans head) sorted desc).mpr ⟨hit, phase⟩, post⟩
  · rintro ⟨p, r, rs, old, t, packet, rowsEq, live, valid, desc, removed, post⟩
    obtain ⟨hit, phase⟩ := (head_test (same.trans head) sorted desc).mp removed
    exact ⟨⟨p, r, rs, old, packet, rowsEq, live, valid, hit, post⟩, phase⟩

end TcpTimerProof
