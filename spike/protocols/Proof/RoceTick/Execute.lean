import Proof.RoceTick.Expiry

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- A word execution has no recorded rows, repeated validity conditions
    or pending-event assumptions. Each sender's first arrival supplies
    its initial state. Subsequent arrivals consume the stored outputs. -/
inductive Execution (d : Network) : World → List DaysExecutor.EventKey → World → Prop
  | done (s) : Execution d s [] s
  | step {s z a k o keys} (arrival : Dispatch d s a k)
      (run : tick (params d s a k) a.g a.r false = ok (.Ok o))
      (tail : Execution d (write d s a o) keys z) :
      Execution d s (rowKey k :: keys) z

def Beyond (d : Network) (s : World) : Prop :=
  ∀ id t, Timeout s id t → limit d.stop.val d.horizon < t

theorem Ends.beyond {d : Network} {s : World} (ending : Ends d s) : Beyond d s := by
  rintro id t ⟨a, present, timed⟩
  have bound := (ending id a present).2
  rw [timed, Option.all_some, decide_eq_true_eq] at bound
  exact bound

/-- Running the RTO argument backwards. Any timeout at the current
    sender survives into the next world, so it cannot already be late. -/
theorem Beyond.before {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    (later : Beyond d (write d s a o)) (arrival : Dispatch d s a k) (steady : Steady a)
    (h : Faithful (params d s a k) a.g a.r false o) : Beyond d s ∧ Arrives d s a k := by
  have bound : ∀ t, a.view.rtoDeadlineNs = some t → limit d.stop.val d.horizon < t :=
    fun _ ht => later _ _ (carries_deadline steady h ht)
  constructor
  · rintro id t ⟨b, present, timed⟩
    by_cases same : id = a.flow
    · subst id
      have old := arrival.previous
      rw [present] at old
      change b = a at old
      subst b
      exact bound t timed
    · exact later id t ⟨b, by simp [write, same, present], timed⟩
  · refine ⟨arrival, ?_⟩
    cases ht : a.view.rtoDeadlineNs with
    | none => rfl
    | some t =>
      rw [Option.all_some, decide_eq_true_eq]
      exact arrival.bounded.trans (bound t ht).le

/-- Source lines are arbitrary consecutive labels. Extracted records are
    constructed from the word execution. Terminal RTO bounds imply all
    intermediate pending-event tests. -/
theorem Execution.history {d : Network} {s z : World} {keys : List DaysExecutor.EventKey}
    (exec : Execution d s keys z) (stable : Stable s) (ending : Ends d z) (line : Nat) :
    Beyond d s ∧ ∃ rows, History d s rows z ∧ rows.map (·.key) = keys ∧
      rows.map (·.srcLine) = List.range' line keys.length := by
  induction exec generalizing line with
  | done s => exact ⟨ending.beyond, [], .done _, rfl, rfl⟩
  | @step s z a k o keys arrival run _ ih =>
    obtain ⟨steady, ready⟩ := arrival.ready stable
    obtain ⟨h, rec, observed, checked⟩ :=
      tick_record _ _ _ a.r.controller _ a.dataClass false ready _ run
    obtain ⟨next, rows, tail, tags, lines⟩ := ih (stable.after arrival h) ending (line + 1)
    obtain ⟨prev, onTime⟩ := next.before arrival steady h
    refine ⟨prev, _, .step line onTime run observed tail, ?_, ?_⟩
    · rw [List.map_cons, tags, (checked line).fields]
      rfl
    · rw [List.map_cons, lines, List.length_cons, List.range'_succ]
      rfl

theorem stable_start (hosts : Nat → Counters) : Stable (start hosts) := by
  intro id a present
  contradiction

/-- Existence of an accepted machine-record history at precisely the
    supplied event keys. No checker call or emitted record is a premise. -/
theorem Execution.trace_iff {d : Network} {z : World} {keys : List DaysExecutor.EventKey}
    {hosts : Nat → Counters} (exec : Execution d (start hosts) keys z)
    (count : 0 < d.count.val) (line : Nat) :
    (∃ rows, History d (start hosts) rows z ∧ rows.map (·.key) = keys ∧
      rows.map (·.srcLine) = List.range' line keys.length ∧
      checkTrace (some d.stop.val) d.horizon rows [] [] (some []) = .ok ()) ↔
    keys.IsChain (· < ·) ∧ Ends d z := by
  constructor
  · rintro ⟨rows, history, events, _, checked⟩
    obtain ⟨ordered, drained⟩ := (history.trace_iff count).mp checked
    rw [← events, List.isChain_map]
    exact ⟨ordered, drained⟩
  · rintro ⟨ordered, drained⟩
    obtain ⟨_, rows, history, events, labels⟩ := exec.history (stable_start hosts) drained line
    rw [← events, List.isChain_map] at ordered
    exact ⟨rows, history, events, labels, history.trace count ordered drained⟩

end RoceTickProof
