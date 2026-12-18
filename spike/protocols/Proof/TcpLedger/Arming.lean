import Proof.TcpLedger.Counters
import Proof.Time.Origin

namespace TcpSendProof

open Aeneas.Std Result RustTcpLedger.image RustTime.event EventProof
open LeanGuard.Days.Transport
open private Flow Flow.state State State.last State.ack State.next State.generation
  State.timer State.rto Timer Timer.mk Timer.attempt Timer.sequence Timer.deadline
  Timer.generation Timer.rto matchesTimer from LeanGuard.Days.TcpWitness

structure Clock where
  active : Option TcpTimerState
  generation : U64
  rto : U64

def timer (a : TcpTimerState) : Timer :=
  Timer.mk a.attempt.val a.sequence.val a.deadline_ns.val a.generation.val a.rto_ns.val

def Consistent (c : Clock) (f : Flow) (cancel : Bool) : Prop :=
  let s := Flow.state f
  c.active.map timer = (if cancel then none else State.timer s) ∧
  c.generation.val = State.generation s ∧ c.rto.val = State.rto s

def Wanted (z : SenderWords) (c : Clock) (preserve : Bool) : Prop :=
  preserve = false ∧ c.active.isNone = true ∧ z.flight.val ≠ 0

inductive ArmResult
  | keep
  | generationOverflow
  | deadlineOverflow
  | install (t : TcpTimerState)

/-- Arithmetic in prepare_tcp_attempts at scalar.rs:8114–8134, with the
    incoming clock taken after any supersession or expiry. -/
def arm (r : Request) (z : SenderWords) (c : Clock) (preserve : Bool) : ArmResult :=
  if !preserve && c.active.isNone && z.flight.val != 0 then
    match U64.checked_add c.generation 1#u64 with
    | none => .generationOverflow
    | some gen =>
      match U64.checked_add r.now c.rto with
      | none => .deadlineOverflow
      | some deadline => .install ⟨z.last, r.ack, deadline, gen, c.rto⟩
  else .keep

def Headroom (r : Request) (z : SenderWords) (c : Clock) (preserve : Bool) : Prop :=
  Wanted z c preserve →
    c.generation.val < U64.max ∧ r.now.val + c.rto.val ≤ U64.max

theorem arm_exact (r : Request) (z : SenderWords) (c : Clock) (preserve : Bool) :
    (arm r z c preserve = .keep ↔ ¬Wanted z c preserve) ∧
    (arm r z c preserve = .generationOverflow ↔
      Wanted z c preserve ∧ c.generation.val = U64.max) ∧
    (arm r z c preserve = .deadlineOverflow ↔ Wanted z c preserve ∧
      c.generation.val < U64.max ∧ U64.max < r.now.val + c.rto.val) ∧
    (∀ a, arm r z c preserve = .install a ↔ Wanted z c preserve ∧
      a.attempt = z.last ∧ a.sequence = r.ack ∧
      a.deadline_ns.val = r.now.val + c.rto.val ∧ a.generation.val = c.generation.val + 1 ∧
      a.rto_ns = c.rto) := by
  have hg := U64.checked_add_bv_spec c.generation 1#u64
  have ht := U64.checked_add_bv_spec r.now c.rto
  have lim := U64.le_max c.generation
  rw [← U64.max_eq] at lim
  rw [show (1#u64).val = 1 from rfl] at hg
  have guard : (!preserve && c.active.isNone && z.flight.val != 0) = true ↔ Wanted z c preserve := by
    simp [Wanted, and_assoc]
  unfold arm
  by_cases wait : Wanted z c preserve
  · simp only [guard.mpr wait, wait, ↓reduceIte, true_and, not_true]
    cases gen : U64.checked_add c.generation 1#u64 <;> rw [gen] at hg
    · simp only [reduceCtorEq, iff_self, true_and, false_iff, true_iff]
      refine ⟨by omega, by omega, fun a => ?_⟩
      have := U64.le_max a.generation
      rw [← U64.max_eq] at this
      omega
    cases time : U64.checked_add r.now c.rto <;> rw [time] at ht
    · simp only [reduceCtorEq, iff_self, true_and, false_iff, true_iff]
      refine ⟨by omega, ⟨by omega, by omega⟩, fun a => ?_⟩
      have := U64.le_max a.deadline_ns
      rw [← U64.max_eq] at this
      omega
    · simp only [reduceCtorEq, false_iff, ArmResult.install.injEq, true_and]
      refine ⟨by omega, by omega, fun a => ?_⟩
      cases a
      simp only [TcpTimerState.mk.injEq, UScalar.eq_equiv]
      omega
  · simp [wait, mt guard.mp wait]

def Armed (r : Request) (z : SenderWords) (c : Clock) (preserve : Bool)
    (out : Option TcpTimerState) : Prop :=
  arm r z c preserve = out.elim ArmResult.keep ArmResult.install

theorem arming_iff (r : Request) (z : SenderWords) (c : Clock) (preserve : Bool) :
    (∃ t, Armed r z c preserve t) ↔ Headroom r z c preserve := by
  obtain ⟨kept, gen, time, placed⟩ := arm_exact r z c preserve
  constructor
  · rintro ⟨_ | t, result⟩ condition
    · exact (kept.mp result condition).elim
    · obtain ⟨_, _, _, deadline, generation, _⟩ := (placed t).mp result
      have h1 := U64.le_max t.generation
      have h2 := U64.le_max t.deadline_ns
      rw [← U64.max_eq] at h1 h2
      omega
  · intro room
    cases run : arm r z c preserve with
    | keep => exact ⟨none, run⟩
    | generationOverflow =>
      obtain ⟨needed, large⟩ := gen.mp run
      exact (Nat.ne_of_lt (room needed).1 large).elim
    | deadlineOverflow =>
      obtain ⟨needed, _, large⟩ := time.mp run
      exact (Nat.not_lt.mpr (room needed).2 large).elim
    | install t => exact ⟨some t, run⟩

/-- The installation expression at TcpWitness.lean:306–312. The flag
    records whether the surrounding cancellation branch cleared the timer. -/
def expected (now : Nat) (g : Flow) (cancel : Bool) : Option Timer :=
  let s := Flow.state g
  if (if cancel then none else State.timer s).isNone ∧ State.ack s < State.next s then
    some (Timer.mk (State.last s) (State.ack s) (now + State.rto s)
      (State.generation s + 1) (State.rto s))
  else none

theorem arming_refines {r : Request} {z : SenderWords} {c : Clock} {cancel : Bool}
    {f g : Flow} {t : Option TcpTimerState}
    (done : Complete r z g) (carried : Retained f g) (same : Consistent c f cancel)
    (result : Armed r z c false t) :
    t.map timer = expected r.now.val g cancel := by
  obtain ⟨old, generation, rto⟩ := same
  obtain ⟨active, generation', rto', _⟩ := carried
  obtain ⟨_, ack, next, last, _, _, _, _, flight⟩ := done.1
  have test : Wanted z c false ↔
      (if cancel then none else State.timer (Flow.state g)).isNone ∧
        State.ack (Flow.state g) < State.next (Flow.state g) := by
    rw [active, ← old, ack, next, Wanted, flight]
    cases c.active <;> simp
    omega
  obtain ⟨keep, _, _, place⟩ := arm_exact r z c false
  unfold expected
  dsimp only
  cases t with
  | none =>
    rw [ite_eq_right (mt test.mpr (keep.mp result))]
    rfl
  | some a =>
    obtain ⟨enabled, attempt, seq, deadline, gen, timeout⟩ := (place a).mp result
    rw [ite_eq_left (test.mp enabled)]
    simp only [Option.map_some, timer, attempt, seq, deadline, gen, timeout, last, ack,
      generation', rto', generation, rto]

end TcpSendProof
