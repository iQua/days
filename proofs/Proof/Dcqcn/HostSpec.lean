import LeanGuard.Days.Dcqcn.Semantics
import Proof.Source.Spec

/-!
# DCQCN at the two hosts of an unreliable flow

This file specifies, independently of the Rust code, what the hosts of an
unreliable DCQCN flow do: the notification point at the target, and at the
source the reaction point's feedback and the pacing tick that sends at the
controller's current rate. The controller itself is the reaction point of
`LeanGuard.Days.Dcqcn` (`onFeedback`, `materialize`, `settle`), and the pacer
is the rate source of `SourceSpec.Rate`; this file composes them.

## Sources

* **DCQCN.** Zhu et al., “Congestion Control for Large-Scale RDMA
  Deployments”, SIGCOMM 2015, §3.1 (“DCQCN algorithm”). *NP algorithm*: when
  a marked packet arrives for a flow and no CNP has been sent for the flow in
  the last `N` µs, the NP sends a CNP immediately. *RP algorithm*: a CNP
  cuts `R_C` and raises `α`, `α` decays without CNPs, and the increase timer
  raises the rate in fast recovery, additive and hyper increase stages.
* **The Mellanox form** that Days runs: HPCC's ns-3
  (`High-Precision-Congestion-Control` at `9f4be2a`, `CC_MODE 1`), identical
  in SimAI's `ns-3-alibabacloud` (`simulation/src/point-to-point/model/
  rdma-hw.cc`: `cnp_received_mlx` :830–845, `UpdateAlphaMlx` :811–824,
  `CheckRateDecreaseMlx` :847–869, `RateIncEventTimerMlx` and
  `RateIncEventMlx` :875–889, as read in days-gpu
  `evidence/P16/simai-dcqcn-spec.md` §7). `LeanGuard.Days.Dcqcn` is the
  exact-arithmetic model of that block; the RP below only says when the
  hosts call it and with which bound.
* **Days semantics.** `docs/content/docs/configuration/flows.mdx`, “DCQCN”
  and “What the controller does”: the controller schedules no events; at the
  flow's next transition it applies its timers in firing order, feedback
  before the timers at a shared time, the timers before a pacing tick; it
  freezes at the last pacing tick of an unreliable flow (the tick that sends
  the last byte, or whose successor would lie after the stop time), and
  later feedback changes nothing. The receiver is the notification point and
  sends at most one CNP per `cnp_interval_ns`; the pacer draws credit from
  `R_C` on every tick.

## Differences from the standard

* Time is integer nanoseconds. A CE-marked arrival sends a CNP when no CNP
  was sent yet or the last one was at least `interval` earlier
  (`last + interval ≤ now`): the boundary instant sends. An interval of 0
  sends one CNP per CE-marked arrival. The paper's `N` is 50 µs; Days'
  default is 0.
* HPCC's and SimAI's ns-3 send no CNP packet: their receiver echoes CE on
  ACKs and NACKs. An unreliable Days flow has no ACKs, so its receiver sends
  a CNP as in the paper. The CNP joins the target host's queue as a control
  frame (rank 0 of `SourceSpec.Key`) and takes one payload identity from the
  host's sequence.
* The pacer is the token bucket of `SourceSpec.Rate` at the controller's
  current rate in integral bits per second (denominator 1): one tick every
  `pacing_interval_ns`, at most one packet per tick. ns-3 instead spaces
  packets by `8 · size / R_C` after each send.
* A tick at `now` is a phase-1 transition: the controller instants before
  `now + 1` apply first (saturating at the largest time). A CNP at `now` is
  phase 0: `onFeedback` applies the instants before `now`.
* The rate a pending tick is predicted with (`Scheduled` or `Blocked`) is
  recomputed when feedback changes the rate; the tick itself always reads the
  rate it materializes.
* A flow that is finished or stopped ignores CNPs, except to count them.
-/

namespace DcqcnHostSpec

open LeanGuard.Days.Dcqcn SourceSpec

/-! ## Notification point (the target host) -/

/-- A flow's notification point: its CNP interval and the time of its last CNP. -/
structure Np where
  interval : ℕ
  last : Option ℕ
  deriving DecidableEq, Repr

/-- A data arrival at `now` sends a CNP when it is CE-marked and either no
CNP was sent yet or the last one was at least `interval` before. -/
def Np.sends (np : Np) (now : ℕ) (ce : Bool) : Bool :=
  ce && np.last.all (fun last => decide (last + np.interval ≤ now))

/-- The notification point after a data arrival: a sent CNP becomes the last one. -/
def Np.after (np : Np) (now : ℕ) (ce : Bool) : Np :=
  if np.sends now ce then { np with last := some now } else np

/-- The target host's counters around one data arrival of the flow: it
receives the packet, and a CNP takes the next payload identity and counts as
a sourced packet. At most one payload is allocated per arrival. -/
structure Counters where
  received : ℕ
  sourced : ℕ
  sequence : ℕ
  deriving DecidableEq, Repr

def Counters.arrive (c : Counters) (sends : Bool) : Counters :=
  { received := c.received + 1
    sourced := c.sourced + (if sends then 1 else 0)
    sequence := c.sequence + (if sends then 1 else 0) }

/-! ## Reaction point and pacer (the source host) -/

/-- The fixed part of the pacer: `SourceSpec.Rate` without its rate. -/
structure Pacing where
  first : ℕ
  interval : ℕ
  size : ℕ
  total : ℕ
  deriving DecidableEq, Repr

/-- The pacer at the controller's current rate, in bits per second. -/
def Pacing.at (p : Pacing) (rate : ℕ) : SourceSpec.Rate :=
  ⟨p.first, p.interval, p.size, p.total, (rate : ℚ)⟩

/-- A pending emission: the flow is active and its controller runs. -/
def pending (n : Next) : Bool := n.status = .scheduled || n.status = .blocked

/-- The prediction of a pending tick from the pacer at `rate`. -/
def predict (p : Pacing) (rate : ℕ) (s : Rate.Sender) : Status :=
  if (p.at rate).ready s then .scheduled else .blocked

/-- What a controller record says: which transition, its exclusive bound,
the counts it applied, whether the controller froze, and the controller
before and after. -/
inductive Kind
  | feedback
  | tick
  deriving DecidableEq, Repr

structure Record where
  kind : Kind
  bound : ℕ
  counts : Counts
  frozen : Bool
  before : State
  after : State
  deriving DecidableEq, Repr

/-- The source's DCQCN flow between transitions: the controller, the pacer's
sender (bytes, packets and bucket), the next emission and the CNPs received. -/
structure Source where
  controller : State
  pacer : Rate.Sender
  next : Next
  arrivals : ℕ

/-- A CNP at the source at `now`, a phase-0 transition. It always counts. An
active flow's controller takes the feedback and the pending tick is predicted
at the new current rate; a finished or stopped flow is frozen and ignores it. -/
def feedback (cfg : Config) (p : Pacing) (s : Source) (now : ℕ) : Source × Option Record :=
  let counted := { s with arrivals := s.arrivals + 1 }
  if pending s.next then
    let (c, k) := onFeedback cfg s.controller now
    ({ counted with controller := c
                    next := { s.next with status := predict p c.currentRateBps s.pacer } },
      some ⟨.feedback, now, k, false, s.controller, c⟩)
  else (counted, none)

/-- The exclusive bound of a tick at `now`: `now + 1`, saturating. -/
def tickBound (now : ℕ) : ℕ := later now 1

/-- What a pacing tick did. -/
structure Tick where
  source : Source
  emitted : Bool
  record : Record

/-- A pacing tick at `now` with the scenario stop `stop`, a phase-1
transition. The controller instants before `now + 1` apply; the pacer ticks
at the resulting current rate and its next emission is `Rate.after`. When no
tick follows (finished or stopped) the controller freezes: `settle` at the
same bound, which applies those instants and the alpha ticks before the bound.
The record holds the transition's controller before and after. -/
def tick (cfg : Config) (p : Pacing) (s : Source) (now stop : ℕ) : Tick :=
  let b := tickBound now
  let (c, k) := materialize cfg s.controller b
  let r := p.at c.currentRateBps
  let (pacer, emitted) := r.tick s.pacer
  let next := r.after stop now pacer
  let frozen := !pending next
  let (c', k') := if frozen then settle cfg s.controller b else (c, k)
  ⟨{ s with controller := c', pacer, next }, emitted,
    ⟨.tick, b, k', frozen, s.controller, c'⟩⟩

end DcqcnHostSpec
