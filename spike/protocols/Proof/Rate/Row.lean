import Proof.Rate.Tick

namespace RateProof
open Aeneas.Std RustRate LeanGuard.Days Semantics
open LeanGuard.Days.MechanismEventLog.RateLog

def rowState (w : Row) : Rate.State :=
  ⟨w.rateNumeratorBitsPerSecond, w.rateDenominator, w.pacingIntervalNs, w.packetSizeBytes,
    w.totalBytes, w.beforeBytesEmitted, w.beforeCreditQuanta⟩

def describes (w : Row) (r : image.RateGenerator) (n : U64) : Prop :=
  rowState w = state r w.beforeBytesEmitted ∧ w.currentPacketSizeBytes = n.val

/-- All local checks except the statuses and outputs of the tick. -/
def validInput (w : Row) : Prop :=
  w.key.phase = 1 ∧ 0 < w.pacingIntervalNs ∧ 0 < w.packetSizeBytes ∧ w.key.timeNs ≤ w.stopTimeNs ∧
  0 < w.rateNumeratorBitsPerSecond ∧ 0 < w.rateDenominator ∧
  Nat.gcd w.rateNumeratorBitsPerSecond w.rateDenominator = 1 ∧
  w.beforeBytesEmitted < w.totalBytes ∧ w.beforeNextTimeNs = w.key.timeNs ∧
  w.currentPacketSizeBytes = min w.packetSizeBytes (w.totalBytes - w.beforeBytesEmitted)

def beforeLabel (emitted : Nat) (v : Rate.Status) : Prop :=
  label (if emitted = 0 then .Blocked else .Scheduled) v

def packets (w : Row) (emitted : Nat) : Prop :=
  w.afterPacketsEmitted = w.beforePacketsEmitted + if emitted = 0 then 0 else 1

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

theorem require_then (line : Nat) (c : Bool) (msg : String)
    (k : Unit → Except String Unit) :
    (LeanGuard.Shared.require line c msg >>= k) = .ok () ↔ c ∧ k () = .ok () := by
  cases c
  · exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem require_last (line : Nat) (c : Bool) (msg : String) :
    LeanGuard.Shared.require line c msg = .ok () ↔ c := by
  cases c
  · exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  · exact iff_of_true rfl rfl

private theorem before_iff (e : Nat) (v : Rate.Status) :
    beforeLabel e v ↔
      (v = .scheduled ∨ v = .blocked) ∧ (v == .scheduled) = decide (0 < e) := by
  cases v <;> cases e <;> simp [beforeLabel, label_iff, statusValue]

private theorem reference_iff (w : Row) :
    let t := Rate.tick (rowState w) w.currentPacketSizeBytes w.key.timeNs w.stopTimeNs
    checkRow w = .ok () ↔
      validInput w ∧ beforeLabel t.emittedBytes w.beforeStatus ∧ packets w t.emittedBytes ∧
      w.afterBytesEmitted = t.state.emittedBytes ∧ w.afterCreditQuanta = t.state.creditQuanta ∧
      w.afterNextTimeNs = t.nextTimeNs.getD w.key.timeNs ∧ w.afterStatus = t.nextStatus := by
  simp only [checkRow, require_then, require_last, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, gt_iff_lt, validInput, before_iff, packets, rowState, and_assoc]
  iterate 8 (apply and_congr_right; intro)
  constructor
  · rintro ⟨active, time, size, emitted, count, bytes, credit, status, deadline⟩
    rw [time] at deadline
    exact ⟨time, size, active, emitted, count, bytes, credit, deadline, status⟩
  · rintro ⟨time, size, active, emitted, count, bytes, credit, deadline, status⟩
    rw [time]
    exact ⟨active, rfl, size, emitted, count, bytes, credit, status, deadline⟩

theorem row_iff (w : Row) :
    checkRow w = .ok () ∧ fits w ↔ rowStep w := by
  have ref := reference_iff w
  dsimp only at ref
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
