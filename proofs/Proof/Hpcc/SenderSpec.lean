import LeanGuard.Days.Turn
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
* **Pacing.** The same simulator. A packet leaves when the port is free and the queue pair is chosen (`CardSpec`). Then
  `UpdateNextAvail` delays the next one by the transmission time of the last packet at rate `R` (`m_nextAvail`).
  `LeanGuard.Days.Turn` has the pacer that all RoCE senders of Days share.
* **Waiting and timeouts.** Days' queue pair: `docs/content/docs/configuration/flows.mdx`, "RoCE queue
  pairs".

## Differences from the sources

These are the differences that we know of. "ns-3" is the authors' simulator.

* **When the rate changes.** In ns-3 an ACK that changes `R` also changes the time of the next packet (`ChangeRate`). In
  Days a sender computes its turn when it looks at it. It does not look while it waits for the port, and a tick that is
  set does not move. So a packet leaves early if `R` falls while the sender waits for the port. It leaves late if `R`
  rises while the sender has a tick, by at most one base RTT `T`, because the tick is set at most `T` ahead
  (`Flow.look`). When such a tick comes too early for the turn, the sender sets the next one.
* **A full packet.** Days waits the time of a full packet after every packet, rounded up to a full ns. ns-3 waits the
  time of the packet that it sent, rounded down.
* **Packet size.** Days paces on the payload and the telemetry bytes. ns-3 paces on the whole
  packet, with all its headers.
* **Waiting for the window.** The ns-3 model asks every queue pair of the port again after each event. In Days a sender
  looks at its window after each of its own steps. Nothing else can open it. Every ACK can raise `W`, also one that
  acknowledges no new bytes, so every reply counts. The time of the wait counts as pacing time, as in both sources: the
  NIC of the paper gives credit to every flow in proportion to its rate, and sends a packet when the credit suffices and
  the window permits (§4.2), and in ns-3 the pacing delay runs from the last packet. A long wait does not lead to a
  burst, because only the time of the last packet counts.
* **NACKs.** The ns-3 model rewinds for every NACK. Days does not rewind for a NACK below `snd_una`,
  because the bytes that it asks for have been acknowledged. The telemetry of such a NACK still
  changes the window and the rate.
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
* **Stop.** A sender whose next tick comes after the end of the simulation stops for good. If a later ACK raises `R`,
  ns-3 can still send in the last base RTT before the end.
-/

namespace HpccSpec

open LeanGuard.Days

/-- The parameters of one flow. -/
structure Flow where
  control : Config
  /-- Payload bytes of a full packet. -/
  mtu : Nat
  /-- Payload bytes of the flow. -/
  total : Nat
  /-- Telemetry bytes that every packet of the flow carries. -/
  overhead : Nat
  /-- Retransmission timeout, zero if there is none. -/
  rto : Nat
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
  /-- Its tick, its place at the card of the host, or neither. -/
  pacer : Turn.Pacer
  deriving Repr, DecidableEq

/-- A data packet that leaves the sender. -/
structure Data where
  psn : Nat
  bytes : Nat
  wire : Nat
  retransmission : Bool
  deriving Repr, DecidableEq

/-! ## When it sends -/

/-- Whether the window is closed. -/
def Sender.closed (s : Sender) : Bool := windowBound s.next s.una s.control.windowBytes

/-- What the sender could do if it were its turn. -/
def Sender.need (f : Flow) (s : Sender) : Turn.Need :=
  if f.total ≤ s.una then .finished
  else if f.total ≤ s.next || s.closed then .rest
  else .send

/-- Bytes of the packet at `psn` on the wire. -/
def Flow.wire (f : Flow) (psn : Nat) : Nat := packetPayloadBytes f.mtu f.total psn + f.overhead

/-- The time of a full packet at the present rate, rounded up. -/
def Sender.gap (f : Flow) (s : Sender) : Nat := Turn.frameNs (f.mtu + f.overhead) s.control.currentRateBps

/-- When the pacing permits the next packet. -/
def Sender.turn (f : Flow) (s : Sender) : Nat := Turn.turnNs (s.sent != 0) s.last (s.gap f)

/-- How far ahead a tick can lie: one base RTT. The proofs use only that it is positive (`look_pos`). -/
@[irreducible] def Flow.look (f : Flow) : Nat := f.control.baseRttNs

/-- **What comes next**, after each step: a tick, a place at the card, or neither. `by_` is the present, or the end of
the packet that has just left. -/
def Sender.settle (f : Flow) (now by_ stop : Nat) (s : Sender) : Sender :=
  { s with pacer := s.pacer.next (s.need f) (s.turn f) (min (s.turn f) (now + f.look)) by_ stop }

/-- The status that Days shows (`GeneratorStatus`). -/
def Sender.status (f : Flow) (s : Sender) : Turn.Status := s.pacer.status (s.need f)

/-! ## A tick and a packet -/

/-- A tick at `now`: the sender waits at the card if its turn has come. Otherwise it sets the next tick, or it rests if its
window has closed. -/
def Sender.tick (f : Flow) (now stop : Nat) (s : Sender) : Sender :=
  { s with pacer := .resting }.settle f now now stop

/-- The next packet leaves at `now`. The timeout starts if nothing else is on its way. -/
def Sender.send (f : Flow) (now : Nat) (s : Sender) : Sender × Data :=
  let after := s.next + packetPayloadBytes f.mtu f.total s.next
  let again := decide (s.next < s.sent)
  ({ s with
      last := now
      next := after
      sent := if again then s.sent else after
      packets := if again then s.packets else s.packets + 1
      deadline := if f.rto ≠ 0 ∧ s.sent ≤ s.una then some (now + f.rto) else s.deadline
      pacer := .resting },
    ⟨s.next, packetPayloadBytes f.mtu f.total s.next, f.wire s.next, again⟩)

/-- **The card has chosen the sender** at `now`. It sends its next packet, and `end_` is when that has left the card. If its
next turn comes before then, it stays at the card. -/
def Sender.frame (f : Flow) (now end_ stop : Nat) (s : Sender) : Sender × Data :=
  ((s.send f now).1.settle f now end_ stop, (s.send f now).2)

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

/-- An ACK or a NACK at `now`. There is no result if the telemetry is refused. -/
def Sender.reply (f : Flow) (now stop ack : Nat) (nack : Bool) (samples : List LinkSample)
    (s : Sender) : Option Sender :=
  ((if s.fresh ack nack then s.advance f now ack nack else s).learn f ack samples).map (·.settle f now now stop)

/-! ## The retransmission timeout and the start -/

/-- The timeout at `now`: go back to the first byte that is not acknowledged and set the next
timeout. -/
def Sender.timeout (f : Flow) (now stop : Nat) (s : Sender) : Sender :=
  { s with next := s.una, deadline := some (now + f.rto) }.settle f now now stop

/-- A stage of a collective starts its flow at `now`. -/
def Sender.start (now : Nat) (s : Sender) : Sender := { s with last := now, pacer := .armed now }

/-! ## Valid senders -/

structure Flow.Valid (f : Flow) : Prop where
  control : validConfig f.control = true
  mtu : 0 < f.mtu
  total : 0 < f.total
  wire : f.mtu + f.overhead ≤ maxU64

/-- A sender whose flow crosses `hops` switches. -/
structure Sender.Valid (f : Flow) (hops : Nat) (s : Sender) : Prop where
  control : validState f.control hops s.control = true
  una_sent : s.una ≤ s.sent
  sent_total : s.sent ≤ f.total
  una_next : s.una ≤ s.next
  next_total : s.next ≤ f.total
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
