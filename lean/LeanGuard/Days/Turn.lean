import Std

/-!
# When a RoCE sender sends its next frame

All RoCE senders of Days share one pacer: Go-back-N and selective recovery, with DCQCN or at a fixed rate,
HPCC, and Swift. A sender builds a frame only when the network card of its host is free and chooses it
(`CardSpec` in `proofs/Proof/Card/Spec.lean`). This file says when a sender waits at the card.

A sender acts only at its own steps: a tick, a frame that leaves, a reply, a timeout. After each of them it
does one of four things (`Pacer.next`):

* It **waits** at the card, if it could send and its turn has come.
* It sets a **tick** for its next turn, if it could send and its turn is still to come.
* It **rests**, if it has nothing to send or its window is closed. Then only its own reply or timeout can
  change that.
* It is **stopped**, if its next turn comes after the end of the run.

The **turn** of a sender is the time of its last frame plus the time of a full frame at its present rate.
Swift has a gap between two packets instead. The first turn is the start of the flow.

**Source.** The simulator of the HPCC authors (`alibaba-edu/High-Precision-Congestion-Control` at `9f4be2a9`,
`simulation/src/point-to-point/model/`). When a frame leaves, `RdmaHw::UpdateNextAvail` sets `m_nextAvail` to the end of
that frame at the present rate of the queue pair. `RdmaEgressQueue::GetNextQindex` (`qbb-net-device.cc`) takes a queue
pair if this time has come, it has bytes left, and `IsWinBound` is false.

## Differences from the source

* **When the rate changes.** The simulator has two rules. With HPCC, `ChangeRate` moves `m_nextAvail` at once, also
  while the queue pair waits for the card. With DCQCN, the rate changes and `m_nextAvail` stays, so a new rate counts
  from the next frame on. Days has one rule for all: a sender computes its turn with its present rate when it looks at
  it. It looks after each of its frames, at its tick, and at a reply or timeout that finds it resting. It does not look
  while it waits at the card, and a tick that is set does not move. Compared with the rule of HPCC, a frame leaves
  early if the rate falls while the sender waits, and late if the rate rises while it has a tick (an HPCC sender sets
  its tick at most one base RTT ahead). Compared with the rule of DCQCN, a frame leaves later if the rate falls while
  the sender has a tick.
* **A closed window on another pair.** When no pair can send, the simulator's
  `DequeueAndTransmit` takes the earliest turn even of a pair whose window is
  closed. If that turn has passed it can leave the port without a timer. A paced
  pair then waits for another event at the port. Days follows the HPCC paper.
  Each pair has its own tick and can ask the card at its turn.
* **The window.** A reply that closes the window of a waiting sender takes it out at once, as in the simulator. If the
  window follows the rate (`m_var_win` with DCQCN), it can also open because the timer of the controller raises the
  rate. The simulator sees that at the next event of the port. Days sees it at the next reply or timeout of the sender.
  A closed window means that data is on its way, so there is one, unless all of that data is lost and the timeout is off.
* **A paced sender beside a closed window.** When no sender is ready, the simulator takes the earliest
  turn among all pairs with bytes left, even a pair whose window is closed. If that turn has passed,
  it sets no port timer. A second pair can then wait past its turn until another event wakes the port.
  In Days each paced sender has its own tick, so the closed window cannot delay that tick.
* **A full frame.** The turn counts the time of a full frame, also after a short last one. The simulator counts the
  frame that it sent.
* **Rounding.** The time of a frame is rounded up to a full ns. The simulator rounds it down.
* **The end of the run.** A sender whose next turn comes after the end stops for good, also if its rate rises later.
-/

namespace LeanGuard.Days.Turn

/-- What a sender could do if it were its turn. -/
inductive Need where
  /-- Every byte is acknowledged. -/
  | finished
  /-- The retries are used up. -/
  | exhausted
  /-- There is nothing left to send, or the window is closed. -/
  | rest
  /-- There is a frame, and the window is open. -/
  | send
  deriving DecidableEq, Repr

/-- What a sender does between two of its steps. -/
inductive Pacer where
  /-- It has a tick at this time. -/
  | armed (tick : Nat)
  /-- It waits at the card. -/
  | waiting
  /-- It has no tick and does not wait. -/
  | resting
  /-- Its next turn is after the end of the run, at this time. -/
  | stopped (tick : Nat)
  deriving DecidableEq, Repr

/-- A sender that could send and has no tick: its next turn is at `turn`. If that is at `by_` or before, it waits at the
card. Otherwise it gets a tick at `tick`, if the run has not stopped by then. -/
def schedule (turn tick by_ stop : Nat) : Pacer :=
  if turn ≤ by_ then .waiting else if tick ≤ stop then .armed tick else .stopped tick

/-- **What comes next, after a step of the sender.** `by_` is the present, or the end of its frame if one has just
left: a sender whose turn comes before the card is free again stays at the card. -/
def Pacer.next (need : Need) (turn tick by_ stop : Nat) : Pacer → Pacer
  | .armed t => .armed t
  | .waiting => if need = .send then .waiting else .resting
  | .resting => if need = .send then schedule turn tick by_ stop else .resting
  | .stopped t => if need = .send ∨ need = .rest then .stopped t else .resting

/-- The tick that is set. -/
def Pacer.due : Pacer → Option Nat
  | .armed t => some t
  | _ => none

/-- The tick that a step sets, if there was none before it. -/
def Pacer.scheduled (before after : Pacer) : Option Nat := if before.due.isSome then none else after.due

/-- The status that Days shows for a sender. -/
inductive Status where
  | scheduled
  | blocked
  | finished
  | stopped
  deriving DecidableEq, Repr

def Pacer.status (need : Need) (p : Pacer) : Status :=
  match need, p with
  | .finished, _ => .finished
  | .exhausted, _ => .stopped
  | _, .armed _ | _, .waiting => .scheduled
  | _, .resting => .blocked
  | _, .stopped _ => .stopped

/-- The time of a frame with `bytes` at `rateBps`, rounded up to a full ns. -/
def frameNs (bytes rateBps : Nat) : Nat := (bytes * (8 * 1_000_000_000) + rateBps - 1) / rateBps

/-- The next turn: the start of the flow, or the time of the last frame plus the time of a full frame. -/
def turnNs (hasSent : Bool) (last frame : Nat) : Nat := if hasSent then last + frame else last

end LeanGuard.Days.Turn
