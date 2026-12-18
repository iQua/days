import Proof.RoceTick.Interleave

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

theorem after_ok {α β : Type} {first : Except String α}
    {k : α → Except String β} {u : β} (pass : (first >>= k) = .ok u) :
    ∃ v, first = .ok v ∧ k v = .ok u := by
  cases first with
  | error => contradiction
  | ok v => exact ⟨v, rfl, pass⟩

private theorem before_clear {α β : Type} {xs : List α} {start : Option β}
    {f : α → Option β → Except String (ForInStep (Option β))} (P : α → Prop)
    (run : forIn xs start f = .ok none)
    (step : ∀ x s r, f x s = .ok r →
      ∃ t, r = .yield t ∧ (t = none → s = none ∧ P x)) :
    start = none ∧ ∀ x ∈ xs, P x := by
  induction xs generalizing start with
  | nil =>
    cases run
    simp
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r, head, tail⟩ := after_ok run
    obtain ⟨t, rfl, prev⟩ := step x _ _ head
    obtain ⟨clear, rest⟩ := ih tail
    obtain ⟨before, now⟩ := prev clear
    exact ⟨before, List.forall_mem_cons.mpr ⟨now, rest⟩⟩

private theorem cleared (f : FlowTrack) (bound : Nat)
    (h : ∀ a ∈ pendingEvents f, bound < a.1) : Drained bound f.state := by
  cases hr : f.state.rtoDeadlineNs <;> cases ht : f.state.nextTickNs <;>
    by_cases armed : f.state.pacer = .armed <;>
      simp [Drained, pendingEvents, hr, ht, armed] at h ⊢ <;> simp_all

theorem end_forces (stop latest : Nat) (horizon : Option Nat) (p : SenderTrack)
    (given : p.stop = {}) (pass : checkPendingAtEnd (some stop) horizon latest p = .ok ()) :
    ∀ k f, p.flows.get? k = some f →
      validNoccInterval f.config ∧ Drained (limit stop horizon) f.state := by
  unfold checkPendingAtEnd at pass
  rw [given] at pass
  extract_lets _ _ _ bound first run at pass
  change run () = _ at pass
  unfold run at pass
  obtain ⟨earliest, loop, accepted⟩ := after_ok pass
  have none : earliest = none := by
    cases earliest with
    | none => rfl
    | some t =>
      rcases t with ⟨time, node, flow, rank, label⟩
      simp only at accepted
      split at accepted <;> contradiction
  subst earliest
  let P (x : (Nat × Nat) × FlowTrack) : Prop :=
    validNoccInterval x.2.config ∧ Drained bound x.2.state
  suffices all : ∀ x ∈ p.flows.toList, P x by
    intro k f present
    exact all (k, f) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
      (Std.HashMap.get?_eq_getElem?.symm.trans present))
  refine (before_clear P loop ?_).2
  rintro ⟨key, f⟩ s r body
  simp only at body
  split at body
  · rename_i valid
    obtain ⟨t, scanned, final⟩ := after_ok body
    cases final
    refine ⟨t, rfl, ?_⟩
    intro clear
    subst t
    have next : s = none ∧ ∀ a ∈ pendingEvents f, bound < a.1 := by
      apply before_clear _ scanned
      rintro ⟨time, rank, label⟩ old u result
      simp only at result
      split at result
      · cases result
        refine ⟨_, rfl, ?_⟩
        cases old <;> simp
        split <;> simp
      · rename_i passed
        cases result
        exact ⟨_, rfl, fun clear => ⟨clear, Nat.lt_of_not_ge passed⟩⟩
    exact ⟨next.1, valid, cleared f bound next.2⟩
  · contradiction

/-- In the paired world the final checker is exact. Every stored flow
    contributes the very timers observed in the machine endpoint. -/
theorem Aligned.end_iff {d : Network} {s : World} {p : SenderTrack}
    (h : Aligned d s p) (latest : Nat) :
    checkPendingAtEnd (some d.stop.val) d.horizon latest p = .ok () ↔ Ends d s := by
  constructor
  · intro ok id a entry
    have pair := h.flow ((d.owner id).val, id)
    simp only [lookup, ite_true, entry] at pair
    cases hf : p.flows.get? ((d.owner id).val, id) with
    | none => simp only [hf, copies] at pair
    | some f =>
      simp only [hf, copies] at pair
      have final := (end_forces _ _ _ _ h.given ok _ _ hf).2
      rw [pair.state] at final
      exact final
  · intro ending
    exact closed_end _ _ _ _ (h.closed ending)

end RoceTickProof
