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
    {owner : NodeId} {m : PfcIngressState} (p : Usize) (h : p.val < 8)
    {paused : Bool} {row : Slice Bool}
    (holding : held.call b (p, owner) = ok paused)
    (pending : history.call hist (m.control_channel_index, UScalar.cast .U8 p) = ok row)
    (reads : row.val = bits (log.atKey final (m.control_channel_index, UScalar.cast .U8 p)))
    (enabled : (Admission.monitors m p.val).xoff ≠ 0)
    (run : mismatch held history owner m b hist = ok none) :
    reconciled paused (Threshold.monitor m p h).asserted
      (assignments table xs (m.control_channel_index, UScalar.cast .U8 p)) := by
  rw [← j.retained, ← reads]
  exact mismatch_free p h paused row holding pending enabled run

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
