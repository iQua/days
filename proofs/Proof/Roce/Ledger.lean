import Proof.Roce.Allowance

/-! Logical event accounting from any cut through any prefix. Delivery
and ordering come from the event discipline. Counts of eligible ticks,
restart opportunities and newly installed timers do not. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

structure Usage where
  ordinary : Nat
  pacing : Nat
  replies : Nat
  timers : Nat
  deriving Repr, DecidableEq

def addUsage (a b : Usage) : Usage :=
  ⟨a.ordinary + b.ordinary, a.pacing + b.pacing, a.replies + b.replies, a.timers + b.timers⟩

inductive Pulse (c : SenderConfig) (stop : Nat) (x y : ClockState)
    (n phase : Nat) : Nat → Usage → Prop where
  | tick {blocked cost} (schedule : Firing c x y n blocked)
      (timer : Alarm c.rtoNs n x.timer y.timer (charge blocked) 0 cost) :
      Pulse c stop x y n phase (n + 1) ⟨charge blocked, booked stop y, 0, cost⟩
  | other {replies cost} (schedule : Drift c x y n phase) (move : Progress c x y)
      (timer : Alarm c.rtoNs n x.timer y.timer 0 replies cost) :
      Pulse c stop x y n phase phase
        ⟨0, booked stop y - booked stop x, replies, cost⟩

/-- A projection of a chronological prefix for one pair. Pause-parked
ticks, timeouts, replies, and resumes may be arbitrarily interleaved.
No unrelated event needs to be retained. -/
inductive History (c : SenderConfig) (stop : Nat) : ClockState → Nat → Nat → Usage → Prop where
  | nil {x cut phase} : History c stop x cut phase ⟨0, 0, 0, 0⟩
  | cons {x y n cut phase post bill tail} (time : cut ≤ n) (live : n ≤ stop)
      (step : Pulse c stop x y n phase post bill) (rest : History c stop y n post tail) :
      History c stop x cut phase (addUsage bill tail)

def capacity (c : SenderConfig) (x : ClockState) (stop lo hi : Nat) :=
  slots lo stop c.pacingIntervalNs + spare c x stop lo hi

variable {c : SenderConfig} {x y : ClockState} {cut phase n lo hi stop post : Nat} {bill : Usage}

theorem pulse_band (hp : 0 < c.pacingIntervalNs) (mtu : 0 < c.mtuBytes)
    (h : Band c x cut phase lo hi) (time : cut ≤ n) (live : n ≤ stop)
    (step : Pulse c stop x y n phase post bill) :
    ∃ l u, Band c y n post l u ∧
      bill.ordinary + slots l stop c.pacingIntervalNs ≤ slots lo stop c.pacingIntervalNs ∧
      bill.pacing + booked stop x + capacity c y stop l u ≤
        capacity c x stop lo hi + booked stop y ∧
      Alarm c.rtoNs n x.timer y.timer bill.ordinary bill.replies bill.timers := by
  cases step with
  | tick act timer =>
    obtain ⟨left, both⟩ := firing_spends h hp act live
    have paid : booked stop x = 1 := by simp [booked, act.armed, live]
    refine ⟨_, _, h.firing hp act, left, ?_, timer⟩
    simp only [capacity, paid]
    omega
  | other act advance timer =>
    have cost := spare_progress (stop := stop) h hp mtu advance
    have kept := act.carries (stop := stop) h
    refine ⟨_, _, h.drift hp time act advance.order advance.head, by simp, ?_, timer⟩
    simp only [capacity]
    omega

theorem history_bound (hp : 0 < c.pacingIntervalNs) (mtu : 0 < c.mtuBytes)
    (hist : History c stop x cut phase bill) (h : Band c x cut phase lo hi) :
    let k := slots lo stop c.pacingIntervalNs
    bill.ordinary ≤ k ∧ bill.pacing + booked stop x ≤ capacity c x stop lo hi ∧
      bill.timers ≤ bill.replies + reserve stop c.rtoNs cut k x.timer ∧
      (idleChain c.rtoNs k x.timer → bill.timers = 0) := by
  induction hist generalizing lo hi with
  | nil =>
    have bound := h.booked_slots (stop := stop) hp
    exact ⟨Nat.zero_le _, by rw [Nat.zero_add, capacity]; exact bound.trans (Nat.le_add_right _ _),
      Nat.zero_le _, fun _ => rfl⟩
  | cons time live step _ ih =>
    obtain ⟨l, u, next, data, pacing, timer⟩ := pulse_band hp mtu h time live step
    obtain ⟨ordinary, used, timers, idle⟩ := ih next
    rw [Nat.add_comm] at data
    have charge := timer.spent time live data
    simp only [addUsage]
    refine ⟨by omega, by omega, by omega, fun off => ?_⟩
    obtain ⟨later, quiet⟩ := timer.silent data off
    rw [quiet, idle later]

end RoceProof
