import Proof.Pfc.ValidatedControls

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control

/-- The actual successful imports, commencing at the empty table. The
lookup returns the unprojected ingress, keyed exactly as the caller wrote
it after lane validation. No command grouping is assumed. -/
structure Journal {I S : Type} {ops : Actions S} (log : Log ops)
    (index : Index I) (ctx : I) (table : Address → Option PfcIngressState)
    (initial final : S) (xs : List Command) : Prop where
  empty : ∀ k, log.atKey initial k = none
  lookup : ∀ a ∈ xs, index.call ctx (address a) = ok (table (address a))
  run : Collected ops index ctx initial xs final

def assignments (table : Address → Option PfcIngressState) (xs : List Command) (k : LaneClass) :=
  (xs.filter (belongs table k)).map fun a => a.2.pause

variable {I S : Type} {ops : Actions S} {log : Log ops} {index : Index I} {ctx : I}
  {initial final : S} {table : Address → Option PfcIngressState} {xs : List Command}

theorem Journal.retained (j : Journal log index ctx table initial final xs) (k : LaneClass) :
    bits (log.atKey final k) = assignments table xs k := by
  have all := (imported log j.lookup j.run).2 k
  simpa [j.empty, bits, assignments] using all.1

/-- The same raw input sequence, with repetitions, feeds both the
controller-state comparison and the count of control frames. -/
theorem Journal.replayed (j : Journal log index ctx table initial final xs)
    {B H : Type} {held : Held B} {history : History H} {b : B} {hist : H}
    {owner : NodeId} {m : PfcIngressState} {qs : Slice SwitchQueueState} (p : Usize) (h : p.val < 8)
    {paused : Bool} {row : Slice Bool}
    (holding : held.call b (p, owner) = ok paused)
    (pending : history.call hist (m.control_channel_index, UScalar.cast .U8 p) = ok row)
    (reads : row.val = bits (log.atKey final (m.control_channel_index, UScalar.cast .U8 p)))
    (enabled : (Admission.monitors m p.val).xoff ≠ 0)
    (run : mismatch held history owner qs m b hist = ok none) :
    Agrees qs m p.val paused
      (assignments table xs (m.control_channel_index, UScalar.cast .U8 p)) := by
  rw [← j.retained, ← reads]
  exact mismatch_free p h paused row holding pending enabled run

/-- The validator visits every port. For a given link these visits read
    the same upstream bit and lane history. A disabled class has no vote,
    by the disabled-priority check of the ingress validator. -/
theorem Journal.shared (j : Journal log index ctx table initial final xs)
    {B H : Type} {held : Held B} {history : History H} {b : B} {hist : H}
    {owner : NodeId} {qs : Slice SwitchQueueState} {m : PfcIngressState} {q : SwitchQueueState}
    (p : Usize) (h : p.val < 8) {paused : Bool} {row : Slice Bool}
    (holding : held.call b (p, owner) = ok paused)
    (pending : history.call hist (m.control_channel_index, UScalar.cast .U8 p) = ok row)
    (reads : row.val = bits (log.atKey final (m.control_channel_index, UScalar.cast .U8 p)))
    (member : q ∈ qs.val) (site : atLink q m.controlled_link = some m)
    (enabled : (Admission.monitors m p.val).xoff ≠ 0)
    (checked : ∀ v ∈ qs.val, ∀ i, atLink v m.controlled_link = some i →
      i.control_channel_index = m.control_channel_index ∧
      (∃ a b c, Admission.validPriority (Admission.monitors i p.val) a b c) ∧
      mismatch held history owner qs i b hist = ok none) :
    reconciled paused (qs.val.any (asks m.controlled_link p.val))
      (assignments table xs (m.control_channel_index, UScalar.cast .U8 p)) := by
  have base := j.replayed p h holding pending reads enabled (checked q member m site).2.2
  cases asksSome : qs.val.any (asks m.controlled_link p.val) with
  | false =>
    have off : (Admission.monitors m p.val).asserted = false := by
      have no := List.any_eq_false.mp asksSome q member
      simpa [asks, site] using no
    rcases base with equal | shared
    · rwa [off] at equal
    · simp [asksSome] at shared
  | true =>
    obtain ⟨v, mem, vote⟩ := List.any_eq_true.mp asksSome
    unfold asks at vote
    cases found : atLink v m.controlled_link with
    | none => simp [found] at vote
    | some i =>
      simp only [found, Option.any_some] at vote
      obtain ⟨same, ⟨a, n, c, valid⟩, run⟩ := checked v mem i found
      have on : (Admission.monitors i p.val).xoff ≠ 0 := by
        intro off
        simp [Admission.validPriority, off, vote] at valid
      have other := j.replayed p h holding (m := i) (row := row)
        (by rw [same]; exact pending) (by rw [same]; exact reads) on run
      rw [same] at other
      rcases other with equal | shared
      · rwa [vote] at equal
      · exact shared.1

/-- Natural indices used by the count of control frames, extending by empty outside
the representable key space. The Rust lane cast happens before lookup. -/
def pendingBits (table : Address → Option PfcIngressState) (xs : List Command) : Commands :=
  fun l p =>
    if hl : l < 2^UScalarTy.U32.numBits then
      if hp : p < 2^UScalarTy.U8.numBits then
        assignments table xs (UScalar.ofNatCore l hl, UScalar.ofNatCore p hp)
      else []
    else []

theorem Journal.commands (j : Journal log index ctx table initial final xs)
    {H : Type} {history : History H} {cur : Option H}
    (reads : match cur with
      | none => ∀ k, log.atKey final k = none
      | some h => ∀ k row, history.call h k = ok row → row.val = bits (log.atKey final k)) :
    ReadsCommands history cur (pendingBits table xs) := by
  cases cur with
  | none =>
    intro l p
    unfold pendingBits
    split_ifs <;> try rfl
    rw [← j.retained, reads]
    rfl
  | some h =>
    intro l p row call
    have hl : l.val < 2^UScalarTy.U32.numBits := by scalar_tac
    have hp : p.val < 2^UScalarTy.U8.numBits := by scalar_tac
    have ll : UScalar.ofNatCore (ty := .U32) l.val hl = l :=
      (UScalar.eq_equiv _ _).mpr (UScalar.ofNatCore_val_eq hl)
    have pp : UScalar.ofNatCore (ty := .U8) p.val hp = p :=
      (UScalar.eq_equiv _ _).mpr (UScalar.ofNatCore_val_eq hp)
    rw [reads _ _ call, j.retained, pendingBits, dite_eq_left hl, dite_eq_left hp, ll, pp]

end PfcControl.Validated
