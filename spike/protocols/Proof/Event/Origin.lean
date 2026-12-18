import Proof.Event.Batch

namespace EventProof

open Aeneas.Std (U64 Usize)
open RustEvent.event
open LeanGuard.Days.LinkReplay (Node)
open LeanGuard.Shared (require)
open private LeanGuard.Days.LinkReplay.checkOrigin LeanGuard.Days.LinkReplay.earlier
  LeanGuard.Days.LinkReplay.phase from LeanGuard.Days.LinkReplay

/-- The extra check on non-service children belongs to the witness,
    not the low-level append. It permits no hop and no remote target. -/
def Destination (parent : Event) (r : Recorded) : Prop :=
  r.event.kind = .RemoteArrival ∨ r.event.kind = .TxComplete ∨
    (r.event.target.val = parent.target.val ∧ r.hop = none)

private def allowed (parent : Event) (r : Recorded) : Bool :=
  witnessKind r.event.kind == "remote_arrival" || witnessKind r.event.kind == "tx_complete" ||
    (r.event.target.val == parent.target.val && r.hop.isNone)

private theorem local_iff (parent : Event) (r : Recorded) :
    allowed parent r = true ↔ Destination parent r := by
  unfold allowed Destination
  cases r.event.kind <;> simp [witnessKind]

private theorem phase_eq (k : EventKind) :
    LeanGuard.Days.LinkReplay.phase (witnessKind k) =
      .ok (DaysExecutor.eventPhase (kind k)) := by
  cases k <;> rfl

private theorem earlier_eq (a b : EventKey) :
    LeanGuard.Days.LinkReplay.earlier (witnessKey a) (witnessKey b) = decide (key a < key b) := rfl

private theorem stream (start stop : Nat) (lt : start < stop) :
    Std.Stream.next? [start:stop] = some (start, [start+1:stop]) := by
  simp only [Std.Stream.next?, lt, ↓reduceIte]

private abbrev Row := LeanGuard.Shared.Witness.Event
private abbrev Range := Std.Legacy.Range

open scoped Classical
private theorem rows (parent : Event) (xs : List Recorded)
    (f : Row → Range → Except String (ForInStep Range))
    (law : ∀ (r : Recorded) (j k : Nat), j < k →
      (∃ err, f r.witness [j:k] =
        if KeyAt parent r.event j ∧ Destination parent r then .ok (.yield [j+1:k]) else .error err))
    (start stop : Nat) (room : start + xs.length ≤ stop) :
    (forIn (xs.map Recorded.witness) [start:stop] f >>= fun _ => pure ()) =
        (Except.ok () : Except String Unit) ↔
      Keys parent start xs ∧ ∀ r ∈ xs, Destination parent r := by
  induction xs generalizing start with
  | nil => simp [Keys, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | cons r xs ih =>
    rw [List.length_cons] at room
    obtain ⟨err, one⟩ := law r start stop (by omega)
    rw [List.map_cons, List.forIn_cons, one]
    split
    next pass =>
      refine Iff.trans (ih (start + 1) (by omega)) ?_
      simp only [Keys, List.forall_mem_cons, pass.1, pass.2, true_and]
    next fail =>
      simp only [Bind.bind, Except.bind, reduceCtorEq, Keys, List.forall_mem_cons]
      tauto

theorem origin_iff (line : Nat) (n : Node) (parent : Event) (hop : Option Nat)
    (children : List Recorded) :
    LeanGuard.Days.LinkReplay.checkOrigin line n (witness parent hop)
      (children.map Recorded.witness) = .ok () ↔
      Keys parent n.origin children ∧ ∀ r ∈ children, Destination parent r := by
  unfold LeanGuard.Days.LinkReplay.checkOrigin
  refine rows parent children _ ?_ _ _ (by simp)
  intro r i stop lt
  simp only [Recorded.witness, witness, stream i stop lt, phase_eq,
    Bind.bind, Except.bind, earlier_eq]
  simp only [witnessKey]
  by_cases causal : KeyAt parent r.event i
  · by_cases ok : allowed parent r
    · have dest := (local_iff parent r).mp ok
      simp only [causal, dest, and_self, ↓reduceIte]
      unfold KeyAt at causal
      unfold allowed at ok
      simp only [require, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
      split_ifs <;> first | exact ⟨"", rfl⟩ | grind
    · have bad := mt (local_iff parent r).mpr ok
      simp only [bad, and_false, ↓reduceIte]
      unfold KeyAt at causal
      unfold allowed at ok
      simp only [require, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
      split_ifs <;> first | exact ⟨_, rfl⟩ | grind
  · simp only [causal, false_and, ↓reduceIte]
    unfold KeyAt at causal
    simp only [require, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> first | exact ⟨_, rfl⟩ | grind

/-- Equivalence on a proposed batch. The witness has unbounded counters
    and an extra local-destination check. The Aeneas execution has word
    and vector limits but no hop field. -/
theorem emission_iff (line : Nat) (n : Node) (parent : Event) (hop : Option Nat)
    (seq : U64) (before : Children) (children : List Recorded) (cursor : n.origin = seq.val) :
    (LeanGuard.Days.LinkReplay.checkOrigin line n (witness parent hop)
      (children.map Recorded.witness) = .ok () ∧
      seq.val + children.length ≤ U64.max ∧ before.val.length + children.length ≤ Usize.max) ↔
    ((∃ last out, Batch parent seq before children last out) ∧
      ∀ r ∈ children, Destination parent r) := by
  rw [origin_iff, batch_iff, cursor]
  tauto

end EventProof
