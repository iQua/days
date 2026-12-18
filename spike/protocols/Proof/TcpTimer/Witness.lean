import Proof.TcpTimer.Removal

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar
open LeanGuard.Days.Transport
open private Timer Timer.attempt Timer.deadline matchesTimer from LeanGuard.Days.TcpWitness
open private LeanGuard.Days.Transport.phase from LeanGuard.Days.Transport

/-- These are the only three fields of the live timer and its source read
    by the LeanGuard witness predicate. -/
def Describes (t : SupersededTimer) (src : Source) (old : Timer) : Prop :=
  t.target.val = src.node ∧ t.payload.val = Timer.attempt old ∧ t.deadline_ns.val = Timer.deadline old

def requested (src : Source) (old : Timer) (x : Entry) : Bool :=
  matchesTimer src old (view x.2)

/-- Mapping invariant needed only on timeout entries. -/
def Indexed (xs : List Entry) : Prop :=
  ∀ x ∈ xs, label x.2.kind = "timeout" → x.1 = x.2.key

/-- This is the phase check in Transport.dispatches, restricted to timeouts. -/
def Phased (xs : List Entry) : Prop :=
  ∀ x ∈ xs, label x.2.kind = "timeout" →
    LeanGuard.Days.Transport.phase (view x.2).kind = .ok x.2.key.phase.val

variable {t : SupersededTimer} {src : Source} {old : Timer} {xs : List Entry}

private theorem timeout_of_requested {x : Entry} (h : requested src old x = true) :
    label x.2.kind = "timeout" := by
  simp only [requested, matchesTimer, view, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem eligible_iff (id : Describes t src old) (ix : Indexed xs) (x : Entry) (hx : x ∈ xs) :
    eligible t x = true ↔ matchesTimer src old (view x.2) = true ∧ x.1.phase.val = 1 := by
  obtain ⟨hn, hp, hd⟩ := id
  by_cases timeout : label x.2.kind = "timeout"
  · simp [eligible, candidate, window, matchesTimer, view, witnessKey, timeout, ix x hx timeout,
      hn, hp, hd, and_assoc, and_comm, and_left_comm]
  · simp [eligible, candidate, matchesTimer, view, timeout]

/-- Exact domain of agreement. Later duplicate carriers do not need a
    phase constraint, even if they pass the TCP witness predicate. -/
theorem selection_iff (id : Describes t src old) (ix : Indexed xs) :
    (xs.find? (eligible t) = xs.find? (requested src old) ∧
      xs.eraseP (eligible t) = xs.eraseP (requested src old)) ↔
      ∀ x, xs.find? (requested src old) = some x → x.1.phase.val = 1 := by
  constructor
  · rintro ⟨same, _⟩ x found
    exact ((eligible_iff id ix x (List.mem_of_find?_eq_some found)).mp
      (List.find?_some (same.trans found))).2
  intro phase
  cases found : xs.find? (requested src old) with
  | none =>
    have absent := List.find?_eq_none.mp found
    have miss : ∀ x ∈ xs, ¬ eligible t x := fun x hx h =>
      absent x hx ((eligible_iff id ix x hx).mp h).1
    rw [List.find?_eq_none.mpr miss, List.eraseP_of_forall_not miss, List.eraseP_of_forall_not absent]
    exact ⟨rfl, rfl⟩
  | some x =>
    have hit := (eligible_iff id ix x (List.mem_of_find?_eq_some found)).mpr
      ⟨show requested src old x = true from List.find?_some found, phase x found⟩
    obtain ⟨asked, pre, post, rfl, before⟩ := List.find?_eq_some_iff_append.mp found
    have earlier : ∀ y ∈ pre, ¬ requested src old y := by simpa using before
    have miss : ∀ y ∈ pre, ¬ eligible t y := fun y hy h =>
      earlier y hy ((eligible_iff id ix y (List.mem_append_left _ hy)).mp h).1
    constructor
    · exact List.find?_eq_some_iff_append.mpr ⟨hit, pre, post, rfl, by simpa using miss⟩
    rw [List.eraseP_append_right _ miss, List.eraseP_cons_of_pos hit,
      List.eraseP_append_right _ earlier, List.eraseP_cons_of_pos asked]

/-- The extracted helper returns the exact first witness match and erases
    just that entry. With no match it returns the missing identity and
    leaves the entire map unchanged. -/
theorem cancellation_refines (id : Describes t src old) (hs : Ordered xs) (ix : Indexed xs)
    (phase : ∀ x, xs.find? (requested src old) = some x → x.1.phase.val = 1) :
    remove_superseded_timer xs t =
      ok (reply t (xs.find? (requested src old)), xs.eraseP (requested src old)) := by
  obtain ⟨find, erase⟩ := (selection_iff id ix).mpr phase
  rw [remove_refines t xs hs, find, erase]

theorem cancellation_phased (id : Describes t src old) (hs : Ordered xs)
    (ix : Indexed xs) (ph : Phased xs) :
    remove_superseded_timer xs t =
      ok (reply t (xs.find? (requested src old)), xs.eraseP (requested src old)) := by
  apply cancellation_refines id hs ix
  intro x found
  have hx := List.mem_of_find?_eq_some found
  have timeout := timeout_of_requested (List.find?_some found)
  rw [ix x hx timeout]
  have h := ph x hx timeout
  change LeanGuard.Days.Transport.phase (label x.2.kind) = .ok x.2.key.phase.val at h
  rw [timeout, show LeanGuard.Days.Transport.phase "timeout" = .ok 1 from rfl] at h
  exact (Except.ok.inj h).symm

theorem cancellation_missing (id : Describes t src old) (hs : Ordered xs)
    (ix : Indexed xs) (ph : Phased xs) :
    remove_superseded_timer xs t = ok
        (.Err (.SupersededTimerMissing t.target t.payload t.deadline_ns), xs) ↔
      (xs.map fun x => view x.2).any (matchesTimer src old) = false := by
  rw [cancellation_phased id hs ix ph, List.any_map]
  change _ ↔ xs.any (requested src old) = false
  rw [← List.isSome_find?]
  cases found : xs.find? (requested src old) with
  | none => simp [reply, List.eraseP_of_forall_not (List.find?_eq_none.mp found)]
  | some x => simp [reply]

/-- A successful cancellation supplies LeanGuard's required row. Every
    remaining carrier is later, even with duplicate timer identities. -/
theorem cancellation_success (id : Describes t src old) (hs : Ordered xs)
    (ix : Indexed xs) (ph : Phased xs) {e : Event} {ys : List Entry}
    (run : remove_superseded_timer xs t = ok (.Ok e, ys)) :
    matchesTimer src old (view e) = true ∧ (e.key, e) ∈ xs ∧
    (∀ step : Step, view e ∈ step.cancelled → step.cancelled.any (matchesTimer src old) = true) ∧
    Ordered ys ∧ Indexed ys ∧ Phased ys ∧
    ∀ y ∈ ys, matchesTimer src old (view y.2) = true →
      key e.key < key y.2.key := by
  rw [cancellation_phased id hs ix ph] at run
  cases found : xs.find? (requested src old) with
  | none => simp [found, reply] at run
  | some x =>
    simp [found, reply] at run
    obtain ⟨rfl, rfl⟩ := run
    obtain ⟨hit, hx, sorted, least⟩ := least_key _ hs found
    have kx := ix x hx (timeout_of_requested hit)
    refine ⟨hit, ?_, ?_, sorted, ?_, ?_, ?_⟩
    · rw [← kx]
      exact hx
    · exact fun step he => List.any_eq_true.mpr ⟨_, he, hit⟩
    · exact fun y hy => ix y (List.mem_of_mem_eraseP hy)
    · exact fun y hy => ph y (List.mem_of_mem_eraseP hy)
    · intro y hy other
      have ky := ix y (List.mem_of_mem_eraseP hy) (timeout_of_requested (src := src) (old := old)
        (x := y) other)
      rw [← kx, ← ky]
      exact least y hy other

end TcpTimerProof
