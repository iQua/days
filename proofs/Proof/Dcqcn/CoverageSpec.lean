import Proof.Dcqcn.HostSpec
import LeanGuard.Days.DcqcnEventLog

/-!
# Unreliable DCQCN across a cut

Zhu et al., "Congestion Control for Large-Scale RDMA Deployments",
SIGCOMM 2015 §3.1 specifies notification per marked data arrival and
reaction per notification. For the Mellanox timer variant see HPCC
9f4be2a, rdma-hw.cc, UpdateAlphaMlx, CheckRateDecreaseMlx and
RateIncEventTimerMlx (the sources in HostSpec). The bucket uses the
conformance rule of RFC 2697 §3. Days' configuration/flows.mdx, "What
the controller does", fixes event phases and the last pacing tick.
The trace contract is the DCQCN section of verification/leanguard.mdx.

## Differences from the standard

* A grid instant at the scenario stop is executable. Credit is in billionths
  of a bit at denominator one. A capacity certificate allows every remaining
  deposit at the maximum rate, even if some bytes would already have left.
  A frozen sender has no deposits left.
* The unbounded bucket serves at most one packet per tick. A successor
  token is new only on emission and only if a later tick will run.
* An unreliable data packet can cause at most one explicit reverse CNP.
  Arrivals at the freeze instant precede the tick. Later CNPs are counted
  at the host but are absent from the controller history. At equal times
  the join preserves multiplicity, without assuming an order of payloads
  within the controller log.
-/

namespace DcqcnHostSpec

open SourceSpec LeanGuard.Days LeanGuard.Days.Dcqcn

/-- Count the grid points from the pending deadline through the inclusive stop. -/
def future (next : Next) (interval stop : ℕ) : ℕ :=
  if pending next ∧ next.time ≤ stop then (stop - next.time) / interval + 1 else 0

/-- The step domain excludes a pending timer outside the executable horizon. -/
def InWindow (next : Next) (stop : ℕ) : Prop :=
  pending next → next.time ≤ stop

/-- Credit that would accrue in the absence of any intervening spends. -/
def Room (next : Next) (interval stop credit maximum : ℕ) : Prop :=
  credit + future next interval stop * (maximum * interval) ≤ 2 ^ 128 - 1

/-- The packet count up to an arbitrary prefix, truncated at the first
finishing tick. No zero-byte ticks after completion are counted. -/
def Packets (r : Rate) (s : Rate.Sender) (ticks count : ℕ) : Prop :=
  ∃ finish, r.RemainingTicks s finish ∧
    (r.run (min ticks finish) s).packets = s.packets + count

/-- Fresh successor descriptors are needed for all sends before the final
executable tick. The initial descriptor already exists. -/
def Allocations (r : Rate) (s : Rate.Sender) (next : Next) (stop count : ℕ) : Prop :=
  ∃ finish, r.RemainingTicks s finish ∧
    (r.run (min (future next r.interval stop) finish - 1) s).packets = s.packets + count

/-- Distinct data occurrences outstanding at a cut or emitted afterwards.
An arrival list can be shorter because of drops and the horizon. -/
structure DataBudget where
  resident : ℕ
  generated : ℕ

def DataBudget.capacity (b : DataBudget) : ℕ := b.resident + b.generated

/-- The controller part of an unreliable row. Whether a tick is the
last one also depends on the pacer, which lives in the transport witness. -/
def ControllerStep (w : DcqcnEventLog.Row) : Prop :=
  validConfig w.config ∧ validState w.config w.before ∧ validState w.config w.after ∧
    match w.kind with
    | .feedback => w.key.phase = 0 ∧ w.boundNs = w.key.timeNs ∧ w.frozen = false ∧
        (w.after, w.counts) = onFeedback w.config w.before w.key.timeNs
    | .tick => w.key.phase = 1 ∧ w.boundNs = w.key.timeNs + 1 ∧
        (w.after, w.counts) = (if w.frozen then settle else materialize)
          w.config w.before (w.key.timeNs + 1)
    | .advance => False

/-- A per-flow history starts pristine, keeps its sender and configuration,
and never steps a frozen controller. -/
def Continuous (previous : Option DcqcnEventLog.SourceState) (w : DcqcnEventLog.Row) : Prop :=
  match previous with
  | none => w.before = pristine w.config
  | some s =>
    s.node = w.nodeId ∧ s.frozen = false ∧ s.config = w.config ∧ s.after = w.before

/-- Each successive tick is a positive fixed interval after the preceding tick. -/
def Grid (previous : Option DcqcnEventLog.SourceState) (w : DcqcnEventLog.Row) : Prop :=
  match previous.bind (·.lastTick) with
  | none => True
  | some t => w.kind = .tick → t < w.key.timeNs ∧
      (previous.bind (·.interval)).all (· == w.key.timeNs - t)

/-- Each live CNP consumes exactly one feedback row at its own time and flow. -/
def Joined (unreliable : ℕ → Bool) (freeze : ℕ → Option ℕ)
    (rows : List DcqcnEventLog.Row) (cnps : List DcqcnEventLog.CnpArrival) : Prop :=
  (cnps.map (·.payload)).Nodup ∧ (∀ x ∈ cnps, unreliable x.flowId) ∧
    ∀ k : ℕ × ℕ,
      rows.countP (fun w => w.kind = .feedback && unreliable w.flowId &&
        (w.key.timeNs, w.flowId) == k) =
      cnps.countP (fun x => (freeze x.flowId).all (x.timeNs ≤ ·) && (x.timeNs, x.flowId) == k)

end DcqcnHostSpec
