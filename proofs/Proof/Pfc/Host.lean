import Proof.Pfc.Control
import LeanGuard.Days.Dcqcn.Semantics
import LeanGuard.Days.Roce.Semantics

/-!
# The sender effects of a host PFC step

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§8.6.8, 36.1.3.2 and Figure 36-2, gates transmission selection at
each priority. [InfiniBand Architecture, vol. 1](https://www.infinibandta.org/ibta-specifications-download/),
§9.2.12 and Annex A17 (RoCEv2), defines transport sequence numbers and
the Ethernet mapping. Neither specifies a host's pacing grid.

The controller follows Zhu et al.,
[Congestion Control for Large-Scale RDMA Deployments](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/08/dcqcn-sigcomm15.pdf),
SIGCOMM 2015, §3.1, and the Mellanox reaction point in
[HPCC ns-3, rdma-hw.cc](https://github.com/alibaba-edu/High-Precision-Congestion-Control/blob/master/simulation/src/point-to-point/model/rdma-hw.cc#L590-L700)
(`UpdateAlphaMlx`, `CheckRateDecreaseMlx`, `RateIncEventTimerMlx`).

## Differences from the standard

* The edge-triggered controller sets, dedicated 64-byte reverse lanes
  and absence of pause quanta, expiry or refresh are as in
  `Proof.Pfc.Control`. A pause does not interrupt service. A host holds
  a stopped priority's queue pairs without accruing pacing credit.
* Days numbers data by byte offset, with Go-back-N and ECN echo on
  replies. A RESUME produces no data, ACK or congestion indication.
  Restart uses the current pacing grid and the inclusive simulation stop.
* Days uses integer rates, Q63 alpha and timer-driven recovery without a
  byte counter. Controller instants strictly before the phase-zero frame
  apply first. A fixed-rate pair has an inert controller.

## Days sources

* days-gpu `evidence/P15/hostpfc-design.md` §§3.2–3.4, 6 and
  `plans/briefs/p15/qp-schema.md` Amendments 1–3 specify the data-class
  gate, restartable inventory and one sender row per released pair in
  ascending flow order. The anchor and window rules are in
  `evidence/P18/{ackfix/qp-schema-amendment-8,f2park-impl/qp-schema-amendment-9}.md`.
* `docs/content/docs/verification/leanguard.mdx`, “Days DCQCN rows”, and
  days-gpu `plans/briefs/p16/dcqcn-schema.md`, `advance` and `materialize`,
  specify the exclusive bound and record policy. The executable arithmetic
  below is the existing LeanGuard reference for both protocols.

The control assignment, wakeup, word errors and child stream are
`PfcControl.step` and `Step.failure`. This projection gives the sender
state and trace attached to each restart in a successful step. It
preserves the position so that untouched queue pairs can be identified.
-/

namespace PfcControl.Host

open LeanGuard.Days
open LeanGuard.Days.Semantics

structure Pair where
  position : Nat
  parked : Parked
  config : Roce.SenderConfig
  before : Roce.SenderState
  control : Dcqcn.Config
  rate : Dcqcn.State

/-- All data for one sender row and, if needed, a controller advance
at the same frame key. The queue pair has no pending pacing tick at entry. -/
structure Effect where
  pair : Pair
  restart : Restart
  controller : Dcqcn.State
  counts : Dcqcn.Counts
  sender : Roce.SenderState

def Effect.advance (row : Effect) : Bool :=
  decide (0 < row.counts.increaseFires + row.counts.decreaseCuts)

def Pair.resume (q : Pair) (now stop : Nat) : Effect :=
  let r := q.parked.restart now stop
  let (controller, counts) := Dcqcn.materialize q.control q.rate now
  let sender := Roce.onResume q.config controller.currentRateBps now r.armed q.before
  ⟨q, r, controller, counts, sender.state⟩

/-- The input inventory is ordered by flow and can span all priorities. -/
def affected (p : Port) (f : Frame) (pairs : List Pair) : List Pair :=
  pairs.filter fun q => released p f && q.parked.priority == f.header.priority

def effects (p : Port) (f : Frame) (stop : Nat) (pairs : List Pair) : List Effect :=
  (affected p f pairs).map fun q => q.resume f.now stop

/-- A host serves the first eligible waiter in physical queue order.
It keeps the blocked prefix in its original order. -/
def eligible (mask : Pfc.PauseMask) (waiting : List Waiting) : Option Waiting :=
  waiting.find? fun w => Pfc.eligible mask w.priority

/-- The inventory for a paused data class consists of active pairs
that can still send and have neither a tick nor a window park. -/
def member (active windowPark : Bool) (mask : Pfc.PauseMask) (priority : Nat)
    (config : Roce.SenderConfig) (s : Roce.SenderState) : Bool :=
  active && !windowPark && !Pfc.eligible mask priority && s.pacer == .parked &&
    decide (s.nextPsn < config.totalBytes ∧ s.sndUna < config.totalBytes)

end PfcControl.Host
