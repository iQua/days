import Proof.Dispatch.Trace

/-! # The mark of a completed packet in the records of a run

On a link without propagation delay, the next switch can mark a packet before the sender's
completion runs, at the same instant. Scalar has one packet table, so the completion then
records the packet with the new mark. The model's completion has the mark with which the
packet left the queue.

Both give the same records. The switch that marked the packet has recorded the new mark
already, no later record removes it (`Marked.install`), and a second record of the packet adds
only its mark (`Marked.same`, `Later.same`). -/

namespace DispatchProof.Trace

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec QueueRecord

private theorem absent {k : Nat} {xs : List PacketDescriptor} (above : ∀ x ∈ xs, k < x.id) : lookup k xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, if_neg (Nat.ne_of_lt (above x (by simp)))]
    exact ih fun y mem => above y (List.mem_cons_of_mem x mem)

/-- A record that is found has the id. -/
theorem found {k : Nat} {xs : List PacketDescriptor} {q : PacketDescriptor} (look : lookup k xs = some q) :
    q ∈ xs ∧ q.id = k := by
  induction xs with
  | nil => cases look
  | cons x xs ih =>
    rw [lookup] at look
    split at look
    · next here => obtain rfl := Option.some.inj look; exact ⟨by simp, here.symm⟩
    · exact ⟨List.mem_cons_of_mem x (ih look).1, (ih look).2⟩

/-- The records have the packet `k`, with a mark. -/
def Marked (xs : List PacketDescriptor) (k : Nat) : Prop :=
  ∃ q, lookup k xs = some q ∧ q.ecnMarked = true

/-- No record of a packet removes a mark. -/
theorem Marked.install {xs : List PacketDescriptor} {k : Nat} (h : Marked xs k) (sorted : Sorted xs)
    (p : PacketDescriptor) : Marked (installDescriptor p xs) k := by
  obtain ⟨q, found, mark⟩ := h
  rw [Marked, Trace.install sorted, found]
  split
  · exact ⟨_, rfl, by simp [retain, joinedObservation, mark]⟩
  · exact ⟨q, rfl, mark⟩

/-- A record of a marked packet leaves the mark. -/
theorem Marked.new {xs : List PacketDescriptor} (sorted : Sorted xs) {p : PacketDescriptor}
    (mark : p.ecnMarked = true) : Marked (installDescriptor p xs) p.id := by
  rw [Marked, Trace.install sorted, if_pos rfl]
  exact ⟨_, rfl, by cases lookup p.id xs <;> simp [retain, joinedObservation, mark]⟩

theorem Marked.fold {k : Nat} (ps : List PacketDescriptor) {xs : List PacketDescriptor} (h : Marked xs k)
    (sorted : Sorted xs) : Marked (ps.foldl (fun xs p => installDescriptor p xs) xs) k := by
  induction ps generalizing xs with
  | nil => exact h
  | cons p ps ih => exact ih (h.install sorted p) (ordered sorted p)

/-- A new record with a mark leaves it. -/
theorem Marked.among {k : Nat} (ps : List PacketDescriptor) {xs : List PacketDescriptor} (sorted : Sorted xs)
    (one : ∃ q ∈ ps, q.id = k ∧ q.ecnMarked = true) : Marked (ps.foldl (fun xs p => installDescriptor p xs) xs) k := by
  induction ps generalizing xs with
  | nil => obtain ⟨_, mem, _⟩ := one; cases mem
  | cons p ps ih =>
    obtain ⟨q, mem, rfl, mark⟩ := one
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (Marked.new sorted mark).fold ps (ordered sorted _)
    · exact ih (ordered sorted p) ⟨q, mem, rfl, mark⟩

/-- A recorded packet was recorded before, or it is a new record. -/
theorem recorded_fold {k : Nat} (ps : List PacketDescriptor) {xs : List PacketDescriptor} (sorted : Sorted xs)
    (now : lookup k (ps.foldl (fun xs p => installDescriptor p xs) xs) ≠ none) :
    lookup k xs ≠ none ∨ ∃ q ∈ ps, q.id = k := by
  induction ps generalizing xs with
  | nil => exact .inl now
  | cons p ps ih =>
    rcases ih (ordered sorted p) now with old | ⟨q, mem, is⟩
    · rw [Trace.install sorted] at old
      split at old
      · next here => exact .inr ⟨p, by simp, by first | exact here | exact here.symm⟩
      · exact .inl old
    · exact .inr ⟨q, List.mem_cons_of_mem p mem, is⟩

/-- **Once the mark is recorded, a record of the packet is the same with and without it.** -/
theorem Marked.same {xs : List PacketDescriptor} {p : PacketDescriptor} (h : Marked xs p.id)
    (sorted : Sorted xs) (bit : Bool) : installDescriptor { p with ecnMarked := bit } xs = installDescriptor p xs := by
  induction xs with
  | nil => obtain ⟨_, bad, _⟩ := h; cases bad
  | cons x xs ih =>
    obtain ⟨q, found, mark⟩ := h
    rw [lookup] at found
    rw [installDescriptor, installDescriptor]
    by_cases hit : p.id = x.id
    · rw [if_pos hit] at found
      cases found
      by_cases h : x.kind = .roceTrimmed ∧ p.kind ≠ .roceTrimmed <;>
        simp [hit, mark, joinedObservation, h]
    · rw [if_neg hit] at found
      have order := List.pairwise_cons.mp sorted
      by_cases first : descriptorLE p x
      · exfalso
        have strict : p.id < x.id := Nat.lt_of_le_of_ne first hit
        have none := absent fun y mem => Nat.lt_trans strict (order.1 y mem)
        rw [none] at found
        cases found
      · have first' : ¬ descriptorLE { p with ecnMarked := bit } x := first
        simp only [if_neg hit, if_neg first, if_neg first', ih ⟨q, found, mark⟩ order.2]

/-- `q` is what Rust records for the model's packet `p`: the same, or with a newer mark that the
records `xs` have already. -/
def Later (xs : List PacketDescriptor) (p q : PacketDescriptor) : Prop :=
  q = p ∨ q = { p with ecnMarked := true } ∧ Marked xs p.id

theorem sorted_fold (ps : List PacketDescriptor) {xs : List PacketDescriptor} (sorted : Sorted xs) :
    Sorted (ps.foldl (fun xs p => installDescriptor p xs) xs) := by
  induction ps generalizing xs with
  | nil => exact sorted
  | cons p ps ih => exact ih (ordered sorted p)

/-- **The newer marks change nothing in the records.** -/
theorem Later.same {xs ps raw : List PacketDescriptor} (later : List.Forall₂ (Later xs) ps raw) (sorted : Sorted xs) :
    raw.foldl (fun xs p => installDescriptor p xs) xs = ps.foldl (fun xs p => installDescriptor p xs) xs := by
  suffices ∀ ys, Sorted ys → (∀ k, Marked xs k → Marked ys k) →
      raw.foldl (fun xs p => installDescriptor p xs) ys = ps.foldl (fun xs p => installDescriptor p xs) ys from
    this xs sorted fun _ h => h
  clear sorted
  induction later with
  | nil => intros; rfl
  | @cons p q ps raw one _ ih =>
    intro ys sorted holds
    have equal : installDescriptor q ys = installDescriptor p ys := by
      rcases one with rfl | ⟨rfl, mark⟩
      · rfl
      · exact Marked.same (holds _ mark) sorted true
    simp only [List.foldl_cons, equal]
    exact ih _ (ordered sorted p) fun k mark => (holds k mark).install sorted p

end DispatchProof.Trace
