import Proof.Rate.Reference
import Proof.Rate.Tick

namespace RateProof
open Aeneas.Std RustRate LeanGuard.Days Semantics
open LeanGuard.Days.MechanismEventLog.RateLog

def describes (w : Row) (r : image.RateGenerator) (n : U64) : Prop :=
  rowState w = state r w.beforeBytesEmitted ∧ w.currentPacketSizeBytes = n.val

def beforeLabel (emitted : Nat) (v : Rate.Status) : Prop :=
  label (if emitted = 0 then .Blocked else .Scheduled) v

/-- Only the operands used by the extracted calls and the arithmetic that
    can fail need to fit. In particular a terminal tick needs no next cost. -/
def fits (w : Row) : Prop :=
  ∃ r n, describes w r n ∧ chargeFits r n ∧
    scheduleFits r w.afterBytesEmitted w.afterCreditQuanta w.key.timeNs w.stopTimeNs

def rowStep (w : Row) : Prop :=
  validInput w ∧ ∃ r n, describes w r n ∧
    ∃ emitted, beforeLabel emitted w.beforeStatus ∧ packets w emitted ∧
      runTick r n w.beforeBytesEmitted w.key.timeNs w.stopTimeNs emitted
        w.afterBytesEmitted w.afterCreditQuanta w.afterNextTimeNs w.afterStatus

private theorem before_iff (e : Nat) (v : Rate.Status) :
    beforeLabel e v ↔
      validStatus e v := by
  cases v <;> cases e <;> simp [validStatus, beforeLabel, label_iff, statusValue]

theorem row_iff (w : Row) :
    checkRow w = .ok () ∧ fits w ↔ rowStep w := by
  have ref := reference_iff w
  simp only [← before_iff] at ref
  constructor
  · rintro ⟨check, r, n, desc, hc, hs⟩
    rw [desc.1, desc.2] at ref
    obtain ⟨valid, before, count, bytes, balance, time, status⟩ := ref.mp check
    refine ⟨valid, r, n, desc, _, before, count, ?_⟩
    exact (tick_iff ..).mpr ⟨hc, hs, rfl, bytes, balance, time, status⟩
  · rintro ⟨valid, r, n, desc, emitted, before, count, run⟩
    rw [desc.1, desc.2] at ref
    obtain ⟨hc, hs, rfl, bytes, balance, time, status⟩ :=
      (tick_iff ..).mp run
    exact ⟨ref.mpr ⟨valid, before, count, bytes, balance, time, status⟩, r, n, desc, hc, hs⟩

end RateProof
