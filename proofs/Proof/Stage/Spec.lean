import LeanGuard.Days.Collective.Semantics

/-!
# Release at one host and the lifetime of a timer stage

* MLCommons Chakra, `1ade0e1f0ad0295a3173d671c3b06ada28a431c1`,
  `schema/protobuf/et_def.proto` lines 143–165, gives a node data and control parents.
  ASTRA-sim's Chakra feeder, `0e3cd40c569f0a4cacb6d961bb56be53407abd2f`,
  `src/feeder_v3/dependancy_solver.cpp` lines 56–80, 95–110 and 141–161, frees a node
  when its last parent finishes. ASTRA-sim, `4ce9ecfe746a3ee5fe47559a11d91644d641fa7f`,
  `astra-sim/workload/Workload.cc` lines 136–150, 496–498 and 544–546, issues freed nodes.
* MPI 4.1 §6.1, Introduction and Overview, allows local completion of a collective
  without a barrier. The compiler's `DependencySpec.EntryWaits` supplies the parents
  at this host. Intra-collective edges come from the collective expansion.
* Days, `docs/content/docs/workloads/order.mdx`, “What waits for what”,
  `workloads/collectives.mdx`, “Stages”, `reference/transitions.mdx`,
  “collective.csv”, and `network/rail-fabrics.mdx`, “Within a server”.
  The time and token conventions are those of `DaysExecutor.Event` and the
  compute and notification contract in `LeanGuard.Days.CollectiveWitness`.

## Differences from the standard

* Each host observes local completions and in-order byte frontiers. A join counts
  each distinct parent once. A retransmission may add zero bytes. A checkpoint
  supplies the already completed work. Neither MPI nor Chakra specifies this encoding.
* A compute stage consumes only time. A same-server transfer completes locally
  after its lead and delivers the whole chunk after one further lane delay.
  There is no shared state between the two hosts.
* Time is in integer nanoseconds. The stop is inclusive. A later deadline is
  retained with no timer or token. A scheduled timer owns one payload in the
  source's strided ID space. Notification delivery reuses that same payload.
* One event releases ready stages in host table order. Their progress records
  precede the remaining causes in original order. Actual delivery belongs to
  the executor. This contract makes no global progress assumption.
-/

namespace StageSpec

open LeanGuard.Days.Collective

/-- Work remaining at the host is empty exactly when both totals are met. -/
structure Counts where
  finished : Nat
  received : Nat
  deriving DecidableEq, Repr

def ready (required current : Counts) : Bool :=
  decide (current = required)

/-- A local final acknowledgement or timer, or one in-order frontier increase.
The latter can cover several previously buffered segments. -/
inductive Progress
  | completed
  | delivered (advance : Nat)
  deriving DecidableEq, Repr

def advance (before : Counts) : Progress → Counts
  | .completed => { before with finished := before.finished + 1 }
  | .delivered n => { before with received := before.received + n }

/-- Whether a particular update of a waiting stage produces a progress row. -/
def waiting (required before : Counts) : Progress → Bool
  | .completed => decide (before.finished < required.finished)
  | .delivered _ => decide (before.received < required.received)

inductive Timer
  | compute (duration : Nat)
  | notify (lead lane chunk : Nat)
  deriving DecidableEq, Repr

def Timer.waitNs : Timer → Nat
  | .compute d | .notify d _ _ => d

def Timer.duration : Timer → Nat
  | .compute d => d
  | .notify lead lane _ => lead + lane

def Timer.bytes : Timer → Nat
  | .compute _ => 0
  | .notify _ _ n => n

def Timer.isNotify : Timer → Bool
  | .compute _ => false
  | .notify .. => true

/-- The source's timer and the single possible remote message are distinct events. -/
inductive Request
  | timer (host payload deadline : Nat)
  | delivery (target payload arrival : Nat)
  deriving DecidableEq, Repr

structure Start where
  status : Status
  deadline : Nat
  cursor : Nat
  payload : Nat
  requests : List Request
  deriving DecidableEq, Repr

/-- The allocation rule is independent of time and of all other hosts. -/
def token (host width cursor : Nat) : Nat := host + width * cursor

/-- A successful release in unbounded arithmetic. A stopped timer consumes no ID. -/
def release (t : Timer) (now stop host width cursor : Nat) : Start :=
  let deadline := now + t.waitNs
  let id := token host width cursor
  if deadline ≤ stop then
    ⟨.scheduled, deadline, cursor + 1, id, [.timer host id deadline]⟩
  else ⟨.stopped, deadline, cursor, 0, []⟩

/-- Checked failures are ordered. An unneeded token can never cause a failure. -/
inductive Refusal
  | time
  | payload
  deriving DecidableEq, Repr

def start (t : Timer) (now stop host width cursor : Nat) : Except Refusal Start :=
  let r := release t now stop host width cursor
  if r.deadline > maxU64 then .error .time
  else if r.cursor > maxU64 ∨ r.payload > maxU64 then .error .payload
  else .ok r

structure Finish where
  origin : Nat
  delay : Nat
  packets : Nat
  bytes : Nat
  terminal : Bool
  requests : List Request
  deriving DecidableEq, Repr

/-- Output of the timer itself, before any children from local successors. The
source of a notification retains the token for delivery to the target. -/
def expire (t : Timer) (origin target payload : Nat) : Finish :=
  let messages : List Request := if t.isNotify then [.delivery target payload (origin + t.duration)] else []
  ⟨origin, t.waitNs, if t.isNotify then 1 else 0, t.bytes, !t.isNotify, messages⟩

/-- Notification delivery adds exactly one complete chunk to each waiting successor. -/
def arrival (chunk : Nat) : Progress := .delivered chunk

end StageSpec
