# DCQCN on RoCE queue pairs

The [threat model](../../THREAT_MODEL.md) applies. The controller uses
the Mellanox reaction point in [LeanGuard.Days.Dcqcn](../../../lean/LeanGuard/Days/Dcqcn/Semantics.lean).
There are zero known counterexamples in the domains below.

## Controller steps

- [Cut](Cut.lean) proves the integer formula for the rate cut.
  [Rates](Rates.lean) covers the increase and decrease checks.
  [Materialize](Materialize.lean) relates the shipped controller's
  advance up to an exclusive bound to `materialize`.
- [Transitions](Transitions.lean) proves the entries for the first
  decrease, feedback and settlement. [Validity](Validity.lean) proves
  that the pristine state is valid under a valid configuration and
  that the three transitions preserve state validity.
- The [RoCE ledger](../Roce/ASSUMPTIONS.md) lists the obligations at
  the queue pair. The controller receives an echo at the time of the
  ACK or NACK and uses the configuration of that pair.

## Three timers that fire one by one

- [TimerSpec](TimerSpec.lean) is the machine of the source: each firing
  of the alpha, the increase and the decrease timer is a step, in the
  order of time, and a feedback is a step of its own. The decrease timer
  fires at every interval, also without a report. `late_timers` proves
  that `onFeedback` and `materialize`, which apply the timers late, give
  its two rates after every sequence of calls with times that do not
  decrease, and at every later bound. After `settle` and directly after
  each cut every field is equal, alpha included. `materialize_twice`: an
  advance may stop at any earlier bound.
- `shipped_timers` states the same for the shipped `on_feedback`,
  `materialize` and `settle`. The start is any state that passes
  `controller_state_ok`.
- The order at one time is the specification's: feedback, alpha, increase,
  decrease. HPCC's and SimAI's ns-3 run events of one time in the order in
  which they were scheduled (read in the source, not run). With their
  intervals in whole microseconds
  the alpha timer never shares a time with the other two (the decrease
  grid is 1 ns later). An increase and a decrease check at one time have
  the same order as here if `rp_timer_ns > rate_decrease_interval_ns`, as
  in the defaults (900,000 and 4000) and in HPCC's and SimAI's shipped
  files. With a shorter or equal increase interval ns-3 checks the
  decrease first. A feedback at the time of a timer is first here; in ns-3
  the order depends on when the arrival was scheduled.

## Replay

[Replay](Replay.lean) characterizes the checks on typed
[controller rows](../../../lean/LeanGuard/Days/DcqcnEventLog.lean).
A feedback row must be an arrival and leave the controller open.
An advance must freeze the controller or apply at least one rate
instant. Each row checks the event phase, exclusive bound, controller
states and transition counts. In canonical order the first state of a
flow is pristine. Later rows keep the same node and configuration,
start from the previous result and cannot follow a freeze.

This statement starts with parsed rows. CSV parsing, capture and
association with a particular dispatch are outside the replay theorem.
[TimersWitness](TimersWitness.lean) checks concrete calls against the
individual timers and extracted operations. The Rust controller oracle
tests exercise echoed congestion on queue pairs.

## Packet inventory at a cut

[ImageScan](ImageScan.lean) proves that the validator visits eligible
packets in descriptor order, preserving duplicates. The proof takes the
scheduled and live payload sets as inputs. It also identifies the next
payload of a scheduled generator and shows that a data packet from a
constant source is resident exactly when it is present and unscheduled.
[Dense](Dense.lean) counts packets at the flow index. With an addressable
index and successful checked additions, [HostBudget](HostBudget.lean)
bounds future replies by charging one per data packet and including
feedback already in flight.
