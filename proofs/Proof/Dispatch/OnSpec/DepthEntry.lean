import Proof.Dispatch.OnSpec.DepthGate
import Proof.Dispatch.OnSpec.DepthLine

/-! # The admission rule preserves both occupancy sums -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchArrive Assembly

private theorem take_low {T : Type} (v : T) (i : Nat) : ∀ (h : Nat) (xs : List T), h ≤ xs.length →
    (xs.insertIdx (h + i) v).take h = xs.take h
  | 0, _, _ => by simp
  | h + 1, [], fits => absurd fits (by simp)
  | h + 1, x :: xs, fits => by
    rw [Nat.succ_add, List.insertIdx_succ_cons, List.take_succ_cons, List.take_succ_cons,
      take_low v i h xs (by simpa using fits)]

private theorem take_high {T : Type} (v : T) : ∀ (h : Nat) (xs : List T), h ≤ xs.length →
    (xs.insertIdx h v).take (h + 1) = xs.take h ++ [v]
  | 0, _, _ => by simp
  | h + 1, [], fits => absurd fits (by simp)
  | h + 1, x :: xs, fits => by
    rw [List.insertIdx_succ_cons, List.take_succ_cons, List.take_succ_cons,
      take_high v h xs (by simpa using fits)]
    rfl

private theorem same_classes {net : image.SimulationImage} {q after : image.SwitchQueueState}
    {line : List Seen} {d : image.PacketDescriptor} {now : U64} {i : Nat}
    (placed : Placed net q after line d now i) : after.pfc = q.pfc := by
  unfold Placed at placed
  split at placed <;> first
    | rw [placed.2]
    | obtain ⟨_, _, _, rfl, _⟩ := placed; rfl

variable {j : Nat} {a : Raw} {mark : Bool} {view : RoleState Rows .switch}
  {l : Landing Kept} {content : Nat → Nat → Option Content}

theorem Entry.totals (joined : Entry j content a mark view l)
    (counts : Totals view.privateState.rest view.privateState.waiting)
    (within : ∀ i, l.place = some i → i ≤ view.privateState.waiting.length) :
    Totals l.rest (l.waiting view.privateState.waiting) := by
  obtain ⟨q, time, d, v, bytes, arrived, out, one, _, _, row, first, _, decision, effect⟩ := joined
  obtain ⟨q', qs, fit, top, m, read, data⟩ := counts
  have same := one.symm.trans qs
  obtain rfl := List.singleton_inj.mp same
  rw [row, Option.bind_some, first] at read
  cases Option.some.inj read
  have h : SwitchArm.headers view.privateState.rest = (high q.pfc).length := by simp only [SwitchArm.headers, one]
  cases out with
  | high port cut =>
    obtain ⟨place, _, seen, _, kept⟩ := effect
    obtain ⟨t, which, append, charge⟩ := decision.high_change
    have longer : (high (withPort q.pfc port)).length = (high q.pfc).length + 1 := by
      have written := trimOf_withPort which port
      have eq := AdaptiveArm.high_list {q with pfc := withPort q.pfc port}
      simp only [written, Option.map_some, Option.getD_some] at eq
      rw [eq, AdaptiveArm.high_list, which, Option.map_some, Option.getD_some, append, List.length_append]; rfl
    rw [kept, Landing.waiting, place, h]
    refine ⟨_, rfl, ?_⟩
    simp only [longer, List.length_insertIdx_of_le_length fit, take_high _ _ _ fit, drop_insert_high _ _ _ fit]
    refine ⟨Nat.succ_le_succ fit, ?_, bytes, by rw [row]; exact first, data⟩
    rw [AdaptiveArm.high, trimOf_withPort which, Option.map_some, Option.getD_some, charge, seen]
    simp only [AdaptiveArm.high, which, Option.map_some, Option.getD_some] at top
    rw [top]
    simp [volume, sizeOfCopy]
  | low act =>
    simp only [GateEffect] at effect
    split at effect
    · obtain ⟨i, after, charged, at', amount, place, _, seen, _, kept⟩ := effect
      have inside := within _ place
      rw [h] at inside
      have low : i ≤ (view.privateState.waiting.drop (high q.pfc).length).length := by
        rw [List.length_drop]; omega
      rw [kept, Landing.waiting, place, h]
      refine ⟨after, rfl, ?_⟩
      simp only [same_classes at', List.length_insertIdx_of_le_length inside, take_low _ _ _ _ fit,
        drop_insert_low _ _ _ _ fit]
      refine ⟨by omega, ?_, charged, ?_, ?_⟩
      · rw [AdaptiveArm.high, same_classes at']; exact top
      · simp [alloc.vec.Vec.set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp first).1]
      · rw [amount, data, insert_volume low, seen]; rfl
    · obtain ⟨_, _, place, _, _, _, kept⟩ := effect
      rw [kept, Landing.waiting, place]
      exact ⟨q, one, fit, top, bytes, by rw [row]; exact first, data⟩

end DispatchProof.OnSpec
