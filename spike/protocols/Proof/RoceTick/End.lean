import Proof.RoceTick.Continue

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

def limit (stop : Nat) (horizon : Option Nat) : Nat :=
  if horizon.any (fun t => t - 1 < stop) then horizon.getD 1 - 1 else stop

/-- Both types of live timers must fall beyond the stop or prefix bound.
    A stopped tick stores a time in the state but is no longer pending. -/
def Drained (bound : Nat) (s : SenderState) : Prop :=
  (s.pacer = .armed → s.nextTickNs.all (bound < ·)) ∧ s.rtoDeadlineNs.all (bound < ·)

structure Closed (stop : Nat) (horizon : Option Nat) (p : SenderTrack) : Prop where
  stopKnown : p.stop = {}
  settled : p.expectation = none
  flows : ∀ k f, p.flows.get? k = some f →
    validNoccInterval f.config ∧ Drained (limit stop horizon) f.state

private theorem later (f : FlowTrack) (bound : Nat) (h : Drained bound f.state) :
    ∀ a ∈ pendingEvents f, bound < a.1 := by
  obtain ⟨tick, timer⟩ := h
  cases hr : f.state.rtoDeadlineNs <;> cases ht : f.state.nextTickNs <;>
    by_cases armed : f.state.pacer = .armed <;>
      simp [pendingEvents, hr, ht, armed] at tick timer ⊢ <;> simp_all

theorem loop_same {α β γ : Type} (xs : List α) (start : β)
    (f : α → β → Except String (ForInStep β)) (k : β → Except String γ) (out : Except String γ)
    (same : ∀ x ∈ xs, f x start = .ok (.yield start)) (rest : k start = out) :
    (forIn xs start f >>= k) = out := by
  have run : forIn xs start f = .ok start := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨step, tail⟩ := List.forall_mem_cons.mp same
      rw [List.forIn_cons, step]
      exact ih tail
  rw [run]
  exact rest

theorem closed_end (stop latest : Nat) (horizon : Option Nat) (p : SenderTrack)
    (h : Closed stop horizon p) :
    checkPendingAtEnd (some stop) horizon latest p = .ok () := by
  unfold checkPendingAtEnd
  rw [h.stopKnown]
  extract_lets _ _ _ bound first run
  change run () = _
  unfold run
  apply loop_same
  · rintro ⟨k, f⟩ mem
    obtain ⟨interval, quiet⟩ := h.flows k f
      (Std.HashMap.get?_eq_getElem?.trans (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem))
    simp only [interval, ite_true]
    apply loop_same
    · rintro ⟨time, _, _⟩ belongs
      have late : bound < time := later f _ quiet _ belongs
      simp only [Nat.not_le.mpr late, ite_false]
      rfl
    · rfl
  · rfl

end RoceTickProof
