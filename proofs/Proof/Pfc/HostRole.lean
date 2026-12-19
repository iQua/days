import Proof.Pfc.Host

/-!
# Host transmission selection and RoCE backpressure

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§36.1.3 and 36.2.1, specifies inhibition by priority.
[InfiniBand Architecture, vol. 1](https://www.infinibandta.org/ibta-specifications-download/),
§9.2.12 and Annex A17, defines the sequence numbers and RoCEv2
encapsulation used as the transport reference. In the HPCC ns-3
model, [RdmaEgressQueue::GetNextQindex](https://github.com/alibaba-edu/High-Precision-Congestion-Control/blob/master/simulation/src/point-to-point/model/qbb-net-device.cc#L88-L120)
tests the ACK queue and each queue pair against their respective classes.
[RdmaHw::ReceiveAck](https://github.com/alibaba-edu/High-Precision-Congestion-Control/blob/master/simulation/src/point-to-point/model/rdma-hw.cc#L373-L419)
processes acknowledgment, NACK recovery and congestion feedback. See
also the [Mellanox reaction point](https://github.com/alibaba-edu/High-Precision-Congestion-Control/blob/master/simulation/src/point-to-point/model/rdma-hw.cc#L589-L700)
and Zhu et al., [DCQCN](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/08/dcqcn-sigcomm15.pdf),
§3.1.

## Differences from the standard

* Days uses edge-triggered PAUSE and RESUME with one bit per controller.
  There are no pause quanta, refresh or expiry timers. A host serves the
  first eligible packet in physical order. An active transmission runs
  to completion. A ready event reserves a selection opportunity only.
* Queue pairs use byte offsets, Go-back-N and a pacing grid. Only a
  queue pair's data class inhibits its tick. A blocked tick adds no
  credit. Other generators can continue to enqueue. Window parking is
  independent of PFC. ACK, NACK and timeout may restart a paused sender.
* Days uses integer rate updates and Q63 alpha. Transport and controller
  decisions enter at the sender boundary. A full trace records controller
  changes before the corresponding sender row.

## Days sources

* `docs/content/docs/configuration/l2.mdx`, “Host links”, and days-gpu
  `evidence/P15/hostpfc-design.md` §§3.1–3.4 and 6 specify service,
  priorities and same-instant ordering. See also `components/packet.mdx`,
  “Time and order”, and DaysExecutor's `AllocatesChildrenInOrder`.
* days-gpu `plans/briefs/p15/qp-schema.md`, amendments 1–3, and
  `evidence/P18/{ackfix/qp-schema-amendment-8,f2park-impl/qp-schema-amendment-9}.md`
  specify paused ticks, feedback and the separate window floor. The
  restart inventory is `Host.member` on the resulting sender state.
  The ordinary transport decisions below use the LeanGuard reference.
-/

namespace PfcControl.HostRole

open DaysExecutor LeanGuard.Days LeanGuard.Days.Semantics

structure Start where
  port : Port
  selected : Option PayloadId
  alreadyBusy : Bool

/-- Spend the reservation, even if a new PAUSE has blocked the whole
queue. Remove exactly one occurrence. No other waiter changes position
relative to its peers. -/
def ready (p : Port) : Start :=
  let free := fun w : Waiting => Pfc.eligible p.mask w.priority
  let selected := if p.busy.isSome then none else (Host.eligible p.mask p.waiting).map Waiting.payload
  let waiting := if p.busy.isSome then p.waiting else p.waiting.eraseP free
  ⟨{ p with waiting, busy := p.busy <|> selected, ready := false }, selected, p.busy.isSome⟩

inductive Fault where
  | wrongCompletion
  | counter
  | departure
  | origin
  deriving DecidableEq, Repr

structure Completion where
  port : Port
  departed : Nat
  children : List Event
  fault : Option Fault

/-- The token carries the completed payload. Selection at phase two
consults the queue and mask again, so the actual winner can differ. -/
def continuation (parent : Event) (cursor : Nat) : Event :=
  ⟨⟨parent.key.timeNs, eventPhase .txReady, parent.target, cursor⟩,
    parent.target, .txReady, parent.payload, false⟩

/-- The port becomes idle at completion. Counting precedes the ready
reservation. Departure bookkeeping can fail after reservation and before
child allocation. An exhausted origin leaves the reservation in place. -/
def complete (p : Port) (departed : Nat) (parent : Event) (departureOk : Bool) : Completion :=
  let idle := { p with busy := none }
  let request := !p.ready && (Host.eligible p.mask p.waiting).isSome
  let next := { idle with ready := p.ready || request }
  if p.busy != some parent.payload then ⟨p, departed, [], some .wrongCompletion⟩
  else if departed = maxWord then ⟨idle, departed, [], some .counter⟩
  else if !departureOk then ⟨next, departed + 1, [], some .departure⟩
  else if !request then ⟨next, departed + 1, [], none⟩
  else if p.cursor = maxWord then ⟨next, departed + 1, [], some .origin⟩
  else ⟨{ next with cursor := p.cursor + 1 }, departed + 1, [continuation parent p.cursor], none⟩

/-- An open tick passes to the transport window and pacing rules. -/
def gate (mask : Pfc.PauseMask) (priority : Nat) (config : Roce.SenderConfig)
    (rate : Nat) (s : Roce.SenderState) : Option Roce.SenderResult :=
  if Pfc.eligible mask priority then none else some (Roce.onPausedTick config rate s)

inductive Response where
  | feedback (nack : Bool) (ack : Nat) (echo : Bool)
  | timeout

/-- The transport's answer is independent of the controller sets.
An existing window floor survives feedback only while still parked
with work remaining. A timeout ends a window park. -/
def Response.outcome (action : Response) (cfg : Roce.SenderConfig) (state : Roce.SenderState)
    (rate now due : Nat) (withinStop : Bool) (floor : Option Nat) : Roce.SenderState × Bool :=
  match action with
  | .feedback nack ack echo =>
    let next := (Roce.onFeedback cfg rate now ack due nack (some echo) withinStop floor state).state
    (next, floor.isSome && next.pacer == .parked && decide (next.sndUna < cfg.totalBytes))
  | .timeout => ((Roce.onTimeout cfg rate now withinStop state).state, false)

end PfcControl.HostRole
