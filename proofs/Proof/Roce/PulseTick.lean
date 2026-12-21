import Proof.Roce.Released

/-! Projection of the ordinary sender tick into the accounting proof. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

def timedRight (c : SenderConfig) (s : SenderState) : Prop :=
  s.rtoDeadlineNs.isSome = true ↔ c.rtoNs ≠ 0 ∧ s.sndUna < s.bytesEmitted

theorem timed_right (g : RustTime.image.FlowGeneratorState) (r : RustTime.image.RoceGenerator) :
    timedRight (PfcControl.Grid.senderConfig r) (PfcControl.Grid.senderState g r) := by
  simp [timedRight, PfcControl.Grid.senderState, PfcControl.Grid.senderConfig]

theorem settle_pending (c : SenderConfig) (s : SenderState) (rate : Nat) (st : Status) :
    pendingTick (settle c rate s st) = pendingTick s := by
  unfold pendingTick settle
  by_cases active : s.pacer = .armed
  · simp [active]
  · simp [active]
    grind

theorem settle_clocks (c : SenderConfig) (s : SenderState) (rate : Nat) (st : Status)
    (f : Option Nat) : clocksOf (settle c rate s st) f = clocksOf s f := by
  simp only [clocksOf, settle_pending]
  rfl

def tickCost (c : SenderConfig) (s : SenderState) (e : Option Emission) :=
  if e.isSome ∧ c.rtoNs ≠ 0 ∧ ¬s.sndUna < s.bytesEmitted then 1 else 0

theorem pay_alarm (c : SenderConfig) (s : SenderState) (rate n : Nat)
    (mtu : 0 < c.mtuBytes) (order : s.sndUna ≤ s.nextPsn) (ht : timedRight c s) :
    let out := pay c rate n s
    out.1.gridAnchorNs = s.gridAnchorNs ∧ out.1.sndUna = s.sndUna ∧
      Alarm c.rtoNs n s.rtoDeadlineNs out.1.rtoDeadlineNs 1 0 (tickCost c s out.2) := by
  simp only [pay]
  split
  · rename_i data
    split
    · have pos : 0 < packetSize c s.nextPsn := by unfold packetSize; omega
      have live : s.sndUna < (if s.nextPsn < s.bytesEmitted then s.bytesEmitted
          else s.nextPsn + packetSize c s.nextPsn) := by split <;> omega
      refine ⟨rfl, rfl, ?_⟩
      have clear (h : ¬(c.rtoNs ≠ 0 ∧ s.sndUna < s.bytesEmitted)) : s.rtoDeadlineNs = none :=
        Option.not_isSome_iff_eq_none.mp (mt ht.mp h)
      simp only [withDeadline, tickCost, live, decide_true, Bool.and_true, bne_iff_ne,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Option.isSome_some, true_and]
      by_cases disabled : c.rtoNs = 0
      · simp [disabled, clear (by simp [disabled])]
        exact .idle
      by_cases owing : s.sndUna < s.bytesEmitted
      · simp [owing, disabled]
        exact .idle
      · simp [owing, disabled, clear (by simp [owing])]
        exact .first (Nat.pos_of_ne_zero disabled)
    · exact ⟨rfl, rfl, .idle⟩
  · exact ⟨rfl, rfl, .idle⟩

def tickClocks (c : SenderConfig) (n : Nat) (blocked : Bool) (out : SenderResult) :=
  clocksOf out.state (RoceSpec.tickFloor c n false blocked out)

theorem finish_clocks (c : SenderConfig) (rate n due : Nat) (within : Bool)
    (s : SenderState) (e : Option Emission) :
    let out := finishTick c rate n due within s e
    let y := tickClocks c n false out
    y.anchor = s.gridAnchorNs ∧ y.una = s.sndUna ∧ y.timer = s.rtoDeadlineNs ∧ out.emission = e ∧
      ((y.tick = none ∧ (y.floor = none ∨ y.floor = some (n + c.pacingIntervalNs))) ∨
        (y.tick = some (n + c.pacingIntervalNs) ∧ y.floor = none)) ∧
      (∀ t, y.tick = some t → within ∧ t = n + c.pacingIntervalNs) := by
  cases within <;>
    simp only [finishTick, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> simp only [tickClocks, RoceSpec.tickFloor, clocksOf, pendingTick]
  all_goals simp [settle]
  all_goals grind


theorem open_pulse (c : SenderConfig) (s : SenderState) (rate n due stop phase : Nat)
    (mtu : 0 < c.mtuBytes) (order : s.sndUna ≤ s.nextPsn) (ht : timedRight c s)
    (armed : pendingTick s = some n) :
    let out := onTick c rate rate n due (decide (n + c.pacingIntervalNs ≤ stop)) s
    let y := tickClocks c n false out
    Pulse c stop (clocksOf s none) y n phase (n + 1)
      ⟨1, booked stop y, 0, tickCost c s out.emission⟩ ∧
    booked stop y = (pendingTick out.state).isSome.toNat := by
  rw [tick_parts]
  have paid := pay_alarm c s rate n mtu order ht
  obtain ⟨mid, e, h⟩ : ∃ mid e, pay c rate n s = (mid, e) := ⟨_, _, rfl⟩
  rw [h] at paid ⊢
  intro out y
  obtain ⟨base, una, timer, emitted, opened, limit⟩ :=
    finish_clocks c rate n due (decide (n + c.pacingIntervalNs ≤ stop)) mid e
  constructor
  · refine .tick (blocked := false) ⟨armed, base.trans paid.1, una.trans paid.2.1,
      by simp, fun _ => opened⟩ ?_
    change Alarm _ _ s.rtoDeadlineNs y.timer 1 0 (tickCost c s out.emission)
    change y.timer = mid.rtoDeadlineNs at timer
    change out.emission = e at emitted
    rw [timer, emitted]
    exact paid.2.2
  · change booked stop y = y.tick.isSome.toNat
    unfold booked
    cases eq : y.tick
    · rfl
    · obtain ⟨within, rfl⟩ := limit _ eq
      simp [of_decide_eq_true within]


theorem blocked_pulse (c : SenderConfig) (s : SenderState) (rate n stop phase : Nat)
    (armed : pendingTick s = some n) (block : windowBound c rate s = true) :
    let y := tickClocks c n true (onWindowBlockedTick c rate s)
    Pulse c stop (clocksOf s none) y n phase (n + 1) ⟨0, 0, 0, 0⟩ := by
  intro y
  have off : y.tick = none := by
    simp [y, tickClocks, clocksOf, onWindowBlockedTick, settle_pending]
    rfl
  have idle : booked stop y = 0 := by simp [booked, off]
  have closed := window_ne_head block
  have run : Firing c (clocksOf s none) y n true :=
    ⟨armed, rfl, rfl, fun _ => ⟨closed.1, closed.2, off, rfl⟩, by simp⟩
  have out := Pulse.tick (stop := stop) (phase := phase) run (cost := 0) .idle
  rw [idle] at out
  exact out

theorem pause_pulse (c : SenderConfig) (s : SenderState) (rate n stop phase : Nat)
    (armed : pendingTick s = some n) :
    let y := clocksOf (onPausedTick c rate s).state none
    Pulse c stop (clocksOf s none) y n phase (n + 1) ⟨1, 0, 0, 0⟩ := by
  intro y
  have off : y.tick = none := by
    simp [y, clocksOf, onPausedTick, settle_pending]
    rfl
  have idle : booked stop y = 0 := by simp [booked, off]
  have run : Firing c (clocksOf s none) y n false :=
    ⟨armed, rfl, rfl, by simp, fun _ => .inl ⟨off, .inl rfl⟩⟩
  have out := Pulse.tick (stop := stop) (phase := phase) run (cost := 0) .idle
  rw [idle] at out
  exact out

end RoceProof
