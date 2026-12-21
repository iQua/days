import Proof.Roce.Forecast

/-! Ordinary timing at the stage boundary. The stage supplies the
release time. Its first emitted tick is charged against the same
reservation as subsequent pacing events. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

def released (n : Nat) : ClockState := ⟨0, 0, n, some n, none, none⟩

def unused : ClockState := ⟨0, 0, 0, none, none, none⟩

theorem empty_cut (c : SenderConfig) (stop k replies : Nat) (held : Bool)
    (x : ClockState) (empty : booked stop x ≤ k) (off : k = 0) :
    Funded c x stop none k replies held ⟨0, 0, 0, 0⟩ := by
  subst k
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · simp [Nat.eq_zero_of_le_zero empty]
  · simp [wakeCredit, RoceSpec.installations]

theorem release_funded {c : SenderConfig} {stop first n replies : Nat} {bill : Usage}
    (hp : 0 < c.pacingIntervalNs) (mtu : 0 < c.mtuBytes)
    (time : first ≤ n) (inside : n ≤ stop)
    (hist : History c stop (released n) first first bill)
    (feedback : bill.replies ≤ replies)
    (fits : let k := slots first stop c.pacingIntervalNs
            k + RoceSpec.extra c.windowBytes c.totalBytes 0 c.mtuBytes k false ≤ maxU64) :
    Funded c unused stop (some first) (slots first stop c.pacingIntervalNs) replies false
      (addUsage ⟨0, 1, 0, 0⟩ bill) := by
  have h := history_funded (held := false) hp mtu hist (release_band c first n time) feedback fits
  have pace := h.pacing
  refine ⟨by simpa [addUsage] using h.data, ?_, by simpa [addUsage, released, unused] using h.timeout⟩
  simp only [booked, released, unused, addUsage, Option.any_some, inside, decide_true,
    Bool.toNat_true, Option.any_none, Bool.toNat_false, Nat.add_zero] at pace ⊢
  rwa [Nat.add_comm]

theorem waiting_release (c : SenderConfig) (stop first replies : Nat) :
    Funded c unused stop (some first) (slots first stop c.pacingIntervalNs) replies false
      ⟨0, 0, 0, 0⟩ := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  simp only [unused, wakeCredit, RoceSpec.installations, Nat.zero_add]
  split_ifs <;> omega

open Aeneas Aeneas.Std RustTime.image
open PfcControl.Grid (senderConfig senderState)

theorem Admitted.gated_clock {g : FlowGeneratorState} {r : RoceGenerator} {i : Inventory}
    {first : U64} (entry : Admitted g r i) (gated : i.gated = true) (start : i.first = some first) :
    initialState g r = unused ∧
    opportunityCount g r i.gated i.stop i.first =
      RoceSpec.slots first.val i.stop.val (senderConfig r).pacingIntervalNs := by
  obtain ⟨_, high, _, cursor, una, _, _, disarmed, clear, blocked, _, anchor, _⟩ :=
    entry.pristine gated
  simp [initialState, clocksOf, pendingTick, windowFloor, unused, opportunityCount,
    RoceSpec.opportunities, senderState, PfcControl.Grid.pacerFor,
    clear, disarmed, blocked, high, cursor, una, anchor, gated, start]

end RoceProof
