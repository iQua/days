import Proof.Pfc.SwitchMonitor

/-! Accounting is independent of packet order. Marking or inserting in
the middle does not change the class or wire bytes of a packet. -/

namespace PfcControl.Switch

open Aeneas.Std RustTime.event RustTime.image SwitchRole

def matchesClass (x : Traffic) (link p : Nat) : Bool :=
  x.incoming == some link && x.priority == p

structure Delta (q q' : List Traffic) (x : Traffic) (added removed : Nat) : Prop where
  total : depth q' + removed = depth q + added
  class_bytes : ∀ l p, waitingBytes q' l p + (if matchesClass x l p then removed else 0) =
    waitingBytes q l p + (if matchesClass x l p then added else 0)

variable {q q' : List Traffic} {x : Traffic} {a b : Nat}

theorem Delta.same (q : List Traffic) (x : Traffic) : Delta q q x 0 0 := by
  exact ⟨rfl, fun _ _ => rfl⟩

theorem Delta.insert (place : q'.Perm (x :: q)) : Delta q q' x x.bytes 0 := by
  constructor
  · rw [depth, (place.map Traffic.bytes).sum_eq]
    simp [depth, Nat.add_comm]
  · intro l p
    unfold waitingBytes matchesClass
    rw [((place.filter _).map Traffic.bytes).sum_eq]
    simp [List.filter_cons, apply_ite List.sum, apply_ite (List.map Traffic.bytes),
      Nat.add_comm]
    split <;> simp

private theorem extract {i : Nat} (atPos : q[i]? = some x) :
    q.Perm (x :: q.eraseIdx i) := by
  induction q generalizing i with
  | nil => simp at atPos
  | cons y ys ih =>
    cases i with
    | zero => simp at atPos; subst y; exact List.Perm.refl _
    | succ i =>
      have tail := ih (i := i) (by simpa using atPos)
      exact (tail.cons y).trans (List.Perm.swap _ _ _)

theorem Delta.erase {i : Nat} (atPos : q[i]? = some x) :
    Delta q (q.eraseIdx i) x 0 x.bytes := by
  obtain ⟨total, amount⟩ := Delta.insert (extract atPos)
  exact ⟨total.symm, fun l p => (amount l p).symm⟩

theorem Delta.contains (balance : Delta q q' x 0 b) {l : Nat}
    (source : x.incoming = some l) :
    b ≤ depth q ∧ b ≤ waitingBytes q l x.priority := by
  have total := balance.total
  have bytes := balance.class_bytes l x.priority
  simp [matchesClass, source] at bytes
  omega

theorem chosen_position {m : LeanGuard.Days.Semantics.Pfc.PauseMask} {i : Nat}
    (hit : (x, i) ∈ contenders m q) :
    q[i]? = some x ∧ LeanGuard.Days.Semantics.Pfc.eligible m x.priority := by
  obtain ⟨inQ, free⟩ := List.mem_filter.mp hit
  obtain ⟨j, bound, eq⟩ := List.getElem_of_mem inQ
  simp only [List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨List.getElem?_eq_getElem _, free⟩

end PfcControl.Switch
