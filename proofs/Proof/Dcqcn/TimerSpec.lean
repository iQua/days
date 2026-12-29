import LeanGuard.Days.Dcqcn.Semantics

/-!
# The DCQCN reaction point with three timers that fire one by one

The reaction point in `LeanGuard.Days.Dcqcn` follows the Mellanox model (`CC_MODE 1`).
Its three timers fire as separate events in HPCC's ns-3 at `9f4be2a9`, `rdma-hw.cc` lines 618–697.
The corresponding functions in SimAI's `ns-3-alibabacloud` at `7e3cb5b8` are
`UpdateAlphaMlx` (811–824), `cnp_received_mlx` (830–845), `CheckRateDecreaseMlx`
(847–869) and `RateIncEventTimerMlx` (875–889) in its `rdma-hw.cc`.
`materialize`, `onFeedback` and `settle` instead apply the timers late, at the next transition of
the flow. This file is the machine of the source; `Timers.lean` proves that the two agree.

* `fire` is one firing. The alpha timer updates alpha and clears its flag. The increase timer
  raises the rate. The decrease timer fires at every interval: with a report pending it cuts the
  rate and restarts the increase timer, and without one it changes only its own next time.
* `feedback` is one report. The first one starts the alpha and the decrease timer, later ones only
  set the two flags. It never moves a timer that runs.
* `run` fires every timer before a bound, in the order of time.

The formulas of one firing (`alphaStep`, `increaseFire`, `decreaseCheck`) and the fields of a
flow are those of the specification, which are the source's (`State.nextAlphaNs`,
`nextDecreaseNs` and `nextIncreaseNs` are the times of the three scheduled events). The order at
one time is the specification's: feedback, alpha, increase, decrease. The source orders events at
one time by when they were scheduled. An instant at `maxU64` never fires.

## Differences from the DCQCN paper

The comparison uses equations 1–4 and Figure 7. Times and rates in the last column
are the defaults for a Days queue pair. A feedback report here is a congestion
notification, carried by the CE echo in the pair's ACK or NACK.

| Rule | Paper | Mellanox model in Days |
|---|---|---|
| Rate cut | Each notification cuts the rate immediately. | The first check comes 4 μs plus 1 ns after the first report. Checks repeat every 4 μs. Reports up to the same check give one cut. |
| Target rate | Each cut sets the target to the current rate before the cut. | A cut resets the target only after a rate increase or when `clamp_target_rate` is set. |
| Alpha | Each notification raises alpha and restarts its timer. | The first report starts the clock at alpha one and leaves the flag clear. Later reports set one flag per period. |
| Rate increase | A timer and a 10 MB byte counter drive increases. | Only the timer runs. |
| Hyper increase | Both the timer and byte stages must exceed F. | After fast recovery one additive step precedes hyper increase. Only timer firings count. |
| Increase period T and recovery steps F | T is 55 μs and F is 5. | T is 900 μs and F is 1. |
| Alpha period and additive rate | 55 μs and 40 Mb/s. | 1 μs and 50 Mb/s. |
| Minimum rate | The paper gives no minimum. | The cut has a floor of 100 Mb/s. |
-/

namespace DcqcnTimers

open LeanGuard.Days.Dcqcn

inductive Timer where
  | alpha
  | increase
  | decrease
  deriving DecidableEq, Repr

/-- The time at which a timer fires next. The alpha and the decrease timer run from the first
feedback on, the increase timer from the first cut on. -/
def dueAt (s : State) : Timer → Nat
  | .alpha => if s.armed then s.nextAlphaNs else maxU64
  | .increase => if s.increaseArmed then s.nextIncreaseNs else maxU64
  | .decrease => if s.armed then s.nextDecreaseNs else maxU64

/-- The timer that fires first; at one time alpha, then increase, then decrease. -/
def first (s : State) : Timer :=
  if dueAt s .alpha ≤ min (dueAt s .increase) (dueAt s .decrease) then .alpha
  else if dueAt s .increase ≤ dueAt s .decrease then .increase
  else .decrease

/-- One firing of one timer, at its own time. -/
def fire (c : Config) (s : State) : Timer → State
  | .alpha =>
    { s with
      alphaQ63 := alphaStep c s.alphaQ63 s.alphaPending
      alphaPending := false
      nextAlphaNs := later s.nextAlphaNs c.alphaIntervalNs }
  | .increase => increaseFire c s s.nextIncreaseNs
  | .decrease =>
    if s.decreasePending then decreaseCheck c s s.nextDecreaseNs
    else { s with nextDecreaseNs := later s.nextDecreaseNs c.decreaseIntervalNs }

/-- Fire every timer before `bound`, one by one. A zero interval, which `validConfig` rejects,
fires nothing. It terminates: a cut clears the pending flag, which no timer sets again, and every
other firing moves one timer later. -/
def run (c : Config) (s : State) (bound : Nat) : State :=
  if _go : dueAt s (first s) < min bound maxU64 ∧
      0 < c.alphaIntervalNs ∧ 0 < c.decreaseIntervalNs ∧ 0 < c.increaseIntervalNs then
    run c (fire c s (first s)) bound
  else s
termination_by (if s.decreasePending then bound + 1 else 0) +
  ((bound - dueAt s .alpha) + (bound - dueAt s .increase) + (bound - dueAt s .decrease))
decreasing_by
  obtain ⟨hb, ha, hd, hi⟩ := _go
  revert hb
  unfold first
  split
  · cases h : s.armed <;> simp [dueAt, fire, h, later] <;> omega
  split
  · cases h : s.increaseArmed <;> simp [dueAt, fire, increaseFire, h, later] <;> omega
  · cases h : s.armed <;> cases hp : s.decreasePending <;>
      simp [dueAt, fire, decreaseCheck, h, hp, later] at * <;> omega

/-- One feedback at `time`. The first one does not count for the first alpha update. -/
def feedback (c : Config) (s : State) (time : Nat) : State :=
  if s.armed then { s with alphaPending := true, decreasePending := true }
  else
    { s with
      armed := true
      alphaQ63 := alphaOne
      alphaPending := false
      decreasePending := true
      nextAlphaNs := later time c.alphaIntervalNs
      nextDecreaseNs := later (later time c.decreaseIntervalNs) 1 }

/-- A queue pair gives feedback at a time or advances the controller to a bound. -/
inductive Call (α : Type) where
  | feedback (time : α)
  | advance (bound : α)
  deriving DecidableEq, Repr

def Call.time {α : Type} : Call α → α
  | .feedback t | .advance t => t

def Call.map {α β : Type} (f : α → β) : Call α → Call β
  | .feedback t => .feedback (f t)
  | .advance t => .advance (f t)

/-- The machine: the timers before a feedback fire first, those at its time after it. -/
def step (c : Config) (s : State) : Call Nat → State
  | .feedback t => feedback c (run c s t) t
  | .advance b => run c s b

/-- The specification that applies the timers late. -/
def lateStep (c : Config) (s : State) : Call Nat → State
  | .feedback t => (onFeedback c s t).1
  | .advance b => (materialize c s b).1

def rates (s : State) : Nat × Nat := (s.currentRateBps, s.targetRateBps)

/-- The late state `l` and the machine's state `e` after the same calls, seen at `bound`. -/
structure Agree (c : Config) (l e : State) (bound : Nat) : Prop where
  /-- Both rates agree after the last call, -/
  now : rates l = rates e
  /-- at the bound, once each side has applied what is due before it, -/
  advanced : rates (materialize c l bound).1 = rates (run c e bound)
  /-- and after `settle` every field agrees, alpha and the time of each timer included. -/
  settled : (settle c l bound).1 = run c e bound
  /-- Directly after the next cut every field agrees, so the cut read the machine's alpha. -/
  cut : l.decreasePending = true → l.nextDecreaseNs < maxU64 →
    (materialize c l (l.nextDecreaseNs + 1)).1 = run c e (l.nextDecreaseNs + 1) ∧
      (materialize c l (l.nextDecreaseNs + 1)).1.decreasePending = false

end DcqcnTimers
