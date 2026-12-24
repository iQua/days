import Proof.Hpcc.Spec

/-!
# The steps of an HPCC sender

`Proof.Hpcc.Spec` defines the HPCC controller: what one ACK does to the window and the rate. This
file defines the sender around it: which packet it sends and when, what an ACK, a NACK and a
retransmission timeout do to its sequence numbers, and when it waits and starts again.

Sources:

* **Window and rate.** Li et al., *"HPCC: High Precision Congestion Control"*, ACM SIGCOMM 2019,
  §3.2 and Algorithm 1. The sender limits its inflight bytes to the window `W` and paces at
  `R = W / T`. It adjusts both for every ACK (`onAck`).
* **Sequence numbers.** The transport is Go-Back-N, as in the authors' simulator
  (`alibaba-edu/High-Precision-Congestion-Control` at `9f4be2a9`,
  `simulation/src/point-to-point/model/rdma-hw.cc`): `ReceiveAck` moves `snd_una` forward,
  `RecoverQueue` sets `snd_nxt = snd_una`, and `IsWinBound` stops the sender while
  `snd_nxt - snd_una >= W`. `QpComplete` removes a completed queue pair from the map of the host,
  so later replies find no queue pair and have no effect.
* **Pacing.** The same simulator. After a packet, `UpdateNextAvail` delays the next one by the
  transmission time of the last packet at rate `R` (`m_nextAvail`). `ChangeRate` computes this time
  again when an ACK changes `R`.
* **Waiting and timeouts.** Days' queue pair: `docs/content/docs/configuration/flows.mdx`, "RoCE queue
  pairs".

## Differences from the sources

These are the differences that we know of. "ns-3" is the authors' simulator.

* **Pacing tick.** In both, the next packet leaves when the time of the last packet at the present rate
  `R` has passed (`Sender.turn`), and at once if the sender had to wait longer than that for its
  window, for a pause or for link credit. In ns-3 an ACK that changes `R` moves the event of a waiting
  packet. In Days a scheduled tick never moves. The sender sets it at most one base RTT `T` ahead. When
  the tick comes, the sender looks at the present `R`: it sends, or it sets the next tick. So a packet
  never leaves too early, and it is late only if `R` rose while its tick was scheduled, by at most `T`.
  Days rounds the time of a packet up to a full ns, and ns-3 rounds it down.
* **A short last packet.** Days waits the time of a full packet after every packet, so a sender that goes
  back after a short last packet waits longer than in ns-3, where the wait is the time of that packet.
* **Packet size.** Days paces on the payload and the telemetry bytes. ns-3 paces on the whole
  packet, with all its headers.
* **Busy port.** A tick puts its packet into the queue of the host even if the port is busy. The
  packet counts as in flight, and the timeout runs, while it waits there. ns-3 takes a packet from a
  queue pair only when the port is idle, in round-robin order. Only then does it move `snd_nxt` and
  start the pacing delay.
* **Waiting for the window.** The ns-3 model asks every queue pair of the port again after each
  event. In Days a sender has no tick while its window is closed, and the ACK that opens the window
  sets one. The time of the wait counts as pacing time, as in both sources: the NIC of the paper gives
  credit to every flow in proportion to its rate, and sends a packet when the credit suffices and the
  window permits (§4.2), and in ns-3 the pacing delay runs from the last packet. A long wait does not
  lead to a burst, because only the time of the last packet counts.
* **ACKs that release a waiting sender.** Every ACK can raise `W`, also one that acknowledges no new
  bytes. So a waiting sender starts again at any reply after which the window is open, and it
  waits while the window is closed. (In the DCQCN queue pair a late reply starts a waiting sender
  again even if the window is still closed.)
* **NACKs.** The ns-3 model rewinds for every NACK. Days does not rewind for a NACK below `snd_una`,
  because the bytes that it asks for have been acknowledged. The telemetry of such a NACK still
  changes the window and the rate, and it can release a sender that waits for the window.
* **The ACK that completes a flow.** ns-3 updates the controller with its telemetry:
  `ReceiveAck` still calls `HandleAckHp` after `QpComplete`. Days does not. No packet changes,
  because the flow has nothing left to send.
* **An ACK beyond `next`.** After a rewind, an ACK can cover bytes beyond `next`. Days moves `next`
  up to it, as `LeanGuard.Days.Roce.onFeedback` does. ns-3 moves only `snd_una`. Its unsigned count
  `snd_nxt - snd_una` then wraps, and the window stays closed until a NACK rewinds the sender.
* **Timeout.** A fixed optional timeout rewinds to `snd_una`. It does not change the window or the
  rate, because the controller of the paper reacts only to telemetry. The ns-3 model has no timeout.
* **Duplicates.** The receiver of Days answers a duplicate packet with an ACK, unless
  `duplicate_ack` is false. The receiver of ns-3 sends nothing.
* **Stop.** A tick after the end of the simulation is not scheduled, and the sender stops for good. If a
  later ACK raises `R`, ns-3 can still send in the last base RTT before the end.
-/

namespace HpccSpec

/-- The parameters of one flow. -/
structure Flow where
  control : Config
  /-- Payload bytes of a full packet. -/
  mtu : Nat
  /-- Payload bytes of the flow. -/
  total : Nat
  /-- The pacing interval: the time of a full packet at the maximum rate. -/
  interval : Nat
  /-- Telemetry bytes that every packet of the flow carries. -/
  overhead : Nat
  /-- Retransmission timeout, zero if there is none. -/
  rto : Nat
  deriving Repr, DecidableEq

/-- What the pacer does next. -/
inductive Pacer where
  /-- A tick is scheduled. -/
  | armed (tick : Nat)
  /-- The window is closed. The ACK that opens it sets the next tick. -/
  | held
  /-- Nothing is scheduled: no data left, a paused link, no link credit, or not started. -/
  | idle
  /-- The next tick is after the end of the simulation. -/
  | stopped (tick : Nat)
  deriving Repr, DecidableEq

structure Sender where
  /-- Window, rate and telemetry history. -/
  control : State
  /-- First byte that is not acknowledged. -/
  una : Nat
  /-- First byte of the next packet. -/
  next : Nat
  /-- End of the bytes that were sent at least once. -/
  sent : Nat
  /-- Packets sent, without retransmissions. -/
  packets : Nat
  /-- When the retransmission timeout is due. -/
  deadline : Option Nat
  /-- When the last packet left, or when the flow starts if it has sent nothing. -/
  last : Nat
  pacer : Pacer
  deriving Repr, DecidableEq

/-- What a user sees of the sender. -/
inductive Status where
  | scheduled | blocked | finished | stopped
  deriving Repr, DecidableEq

/-- A data packet that leaves the sender. -/
structure Data where
  psn : Nat
  bytes : Nat
  wire : Nat
  retransmission : Bool
  deriving Repr, DecidableEq

/-! ## The pacer -/

/-- Whether the window is closed. -/
def Sender.closed (s : Sender) : Bool := windowBound s.next s.una s.control.windowBytes

/-- Bytes of the packet at `psn` on the wire. -/
def Flow.wire (f : Flow) (psn : Nat) : Nat := packetPayloadBytes f.mtu f.total psn + f.overhead

/-- What a full packet of the flow costs. -/
def Flow.full (f : Flow) : Nat := packetCreditCost (f.mtu + f.overhead)

/-- The time of a full packet at the present rate, rounded up. -/
def Sender.gap (f : Flow) (s : Sender) : Nat :=
  (f.full + s.control.currentRateBps - 1) / s.control.currentRateBps

/-- When the pacing permits the next packet. -/
def Sender.turn (f : Flow) (s : Sender) : Nat := if s.sent = 0 then s.last else s.last + s.gap f

/-- How far ahead a tick can lie: one base RTT. The proofs use only that it is positive (`look_pos`). -/
@[irreducible] def Flow.look (f : Flow) : Nat := f.control.baseRttNs

/-- Whether a tick at `t` will send a packet if nothing changes before it. -/
def Sender.ready (f : Flow) (t : Nat) (s : Sender) : Bool :=
  s.next < f.total && !s.closed && s.turn f ≤ t

def Sender.status (f : Flow) (s : Sender) : Status :=
  if f.total ≤ s.una then .finished
  else match s.pacer with
    | .armed t => if s.ready f t then .scheduled else .blocked
    | .held | .idle => .blocked
    | .stopped _ => .stopped

/-- Schedule a tick at `t` unless the simulation ends before. -/
def schedule (stop t : Nat) : Pacer := if t ≤ stop then .armed t else .stopped t

/-- The tick that is scheduled. -/
def Pacer.due : Pacer → Option Nat
  | .armed t => some t
  | _ => none

/-- When a sender that may send looks again: when its turn comes, but at most `look` ahead. -/
def Sender.aim (f : Flow) (now : Nat) (s : Sender) : Nat := max now (min (s.turn f) (now + f.look))

/-- Set the next tick. A scheduled tick stays, and a stopped sender stays stopped. A sender with nothing
to send or with a closed window has no tick. Ticks, replies, timeouts and the link all use this step. -/
def Sender.restart (f : Flow) (now stop : Nat) (s : Sender) : Sender :=
  match s.pacer with
  | .armed _ => s
  | .stopped _ => if f.total ≤ s.next then { s with pacer := .idle } else s
  | .held | .idle =>
    if f.total ≤ s.next then { s with pacer := .idle }
    else if s.closed then { s with pacer := .held }
    else { s with pacer := schedule stop (s.aim f now) }

/-- The tick that a step scheduled. -/
def scheduled (before after : Sender) : Option Nat :=
  match before.pacer with
  | .armed _ => none
  | _ => after.pacer.due

/-! ## A pacing tick -/

/-- Send the next packet if there is one, the window is open and its turn has come. The result has the
packet and the time of a new retransmission timeout. -/
def Sender.send (f : Flow) (now : Nat) (s : Sender) : Sender × Option Data × Option Nat :=
  if s.ready f now then
    let after := s.next + packetPayloadBytes f.mtu f.total s.next
    let again := decide (s.next < s.sent)
    let timer := if f.rto ≠ 0 ∧ s.sent ≤ s.una then some (now + f.rto) else none
    ({ s with
        last := now
        next := after
        sent := if again then s.sent else after
        packets := if again then s.packets else s.packets + 1
        deadline := timer.or s.deadline },
      some ⟨s.next, packetPayloadBytes f.mtu f.total s.next, f.wire s.next, again⟩, timer)
  else (s, none, none)

structure Tick where
  sender : Sender
  data : Option Data
  /-- A new retransmission timeout. -/
  timer : Option Nat
  /-- The next tick. -/
  tick : Option Nat
  deriving Repr, DecidableEq

/-- A tick at `now` on an open link: send if the turn has come, and set the next tick. -/
def Sender.tick (f : Flow) (now stop : Nat) (s : Sender) : Tick :=
  let (sent, data, timer) := ({ s with pacer := .idle } : Sender).send f now
  let after := sent.restart f now stop
  ⟨after, data, timer, after.pacer.due⟩

/-- A tick on a link that is paused or has no credit. The sender does nothing until the link
restarts it. The wait counts as pacing time. -/
def Sender.pause (s : Sender) : Sender := { s with pacer := .idle }

/-- Whether a flow on a paused link has to be restarted. The host lists such a sender for its link. It does
not list a sender that waits for its window (`.held`): the ACK that opens the window restarts that one,
and its tick then finds the link closed. -/
def Sender.waits (f : Flow) (s : Sender) : Bool := s.next < f.total && s.una < f.total

/-! ## An ACK or a NACK -/

/-- Whether a reply acknowledges new bytes or asks for the first missing byte. -/
def Sender.fresh (s : Sender) (ack : Nat) (nack : Bool) : Bool :=
  s.una < ack || (nack && ack == s.una)

/-- The sequence numbers and the timeout after a fresh reply. -/
def Sender.advance (f : Flow) (now ack : Nat) (nack : Bool) (s : Sender) : Sender :=
  let una := max s.una ack
  { s with
    una := una
    next := if nack then una else max s.next una
    deadline := if f.rto ≠ 0 ∧ una < s.sent then some (now + f.rto) else none }

/-- The controller after a reply with telemetry `samples`. A finished flow has none. -/
def Sender.learn (f : Flow) (ack : Nat) (samples : List LinkSample) (s : Sender) : Option Sender :=
  if f.total ≤ s.una then some s
  else (onAck f.control s.control ack s.next samples).map fun c => { s with control := c }

/-- The pacer after a reply. A sender that waits for the window looks at it again after every reply. Any
other sender without a tick gets one if the reply was fresh. A scheduled tick stays. -/
def Sender.release (f : Flow) (now stop : Nat) (fresh : Bool) (s : Sender) : Sender :=
  if fresh ∨ s.pacer = .held then s.restart f now stop else s

structure Reply where
  sender : Sender
  /-- The retransmission timeout that the reply cancels. -/
  cancelled : Option Nat
  /-- The new retransmission timeout. -/
  timer : Option Nat
  /-- The tick that the reply schedules. -/
  tick : Option Nat
  deriving Repr, DecidableEq

/-- An ACK or a NACK at `now`. There is no result if the telemetry is refused. -/
def Sender.reply (f : Flow) (now stop ack : Nat) (nack : Bool) (samples : List LinkSample)
    (s : Sender) : Option Reply :=
  let fresh := s.fresh ack nack
  let moved := if fresh then s.advance f now ack nack else s
  (moved.learn f ack samples).map fun learned =>
    let last := learned.release f now stop fresh
    ⟨last, if fresh then s.deadline else none, if fresh then moved.deadline else none,
      scheduled s last⟩

/-! ## The retransmission timeout, a restart and the start -/

/-- The timeout at `now`: go back to the first byte that is not acknowledged and set the next
timeout. -/
def Sender.timeout (f : Flow) (now stop : Nat) (s : Sender) : Sender :=
  { s with next := s.una, deadline := some (now + f.rto) }.restart f now stop

/-- A stage of a collective starts its flow at `now`. -/
def Sender.start (now : Nat) (s : Sender) : Sender := { s with last := now, pacer := .armed now }

/-! ## Valid senders -/

structure Flow.Valid (f : Flow) : Prop where
  control : validConfig f.control = true
  mtu : 0 < f.mtu
  total : 0 < f.total
  interval : 0 < f.interval
  wire : f.mtu + f.overhead ≤ maxU64

/-- A sender whose flow crosses `hops` switches. -/
structure Sender.Valid (f : Flow) (hops : Nat) (s : Sender) : Prop where
  control : validState f.control hops s.control = true
  una_sent : s.una ≤ s.sent
  sent_total : s.sent ≤ f.total
  una_next : s.una ≤ s.next
  next_total : s.next ≤ f.total
  held : s.pacer = .held → s.next < f.total
  stopped : ∀ t, s.pacer = .stopped t → s.una < f.total
  deadline : s.deadline.isSome = true ↔ f.rto ≠ 0 ∧ s.una < s.sent

/-- A byte where a packet starts, or the end of the flow. -/
def Flow.edge (f : Flow) (x : Nat) : Prop := x < f.total → x % f.mtu = 0

/-- The sequence numbers are packet boundaries, and the sender counts each packet once. -/
structure Sender.Whole (f : Flow) (s : Sender) : Prop where
  una : f.edge s.una
  next : f.edge s.next
  sent : f.edge s.sent
  behind : s.next ≤ s.sent
  packets : s.packets = (s.sent + f.mtu - 1) / f.mtu

end HpccSpec
