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
* **Pacing and restarts.** Days' queue pair: `docs/content/docs/configuration/flows.mdx`, "RoCE
  queue pairs", and `LeanGuard.Days.Roce` (`onTick`, `onFeedback`, `onTimeout`, `restart`), with the
  floor rule of days-gpu `evidence/P18/f2park-impl/qp-schema-amendment-9.md`.

## Differences from the sources

These are the differences that we know of. "ns-3" is the authors' simulator.

* **Pacing grid.** The ns-3 model delays the next packet by the transmission time of the last
  packet at rate `R`. Days gives the sender a tick every `interval` ns, where `interval` is the time
  of a full packet at the maximum rate. Each tick adds `R * interval` of credit. A packet leaves
  when the credit covers it. A tick sends at most one packet.
* **No credit while the link is closed.** While the link is paused or has no credit, the sender adds
  no pacing credit, and it starts again on its grid. So the wait for the link and the wait for the
  pacing credit add up. In ns-3 the pacing delay runs from the last packet (`m_nextAvail`), also
  while the class is paused, so a packet can leave when the pause ends.
* **Packet size.** Days paces on the payload and the telemetry bytes. ns-3 paces on the whole
  packet, with all its headers.
* **Busy port.** A tick puts its packet into the queue of the host even if the port is busy. The
  packet counts as in flight, and the timeout runs, while it waits there. ns-3 takes a packet from a
  queue pair only when the port is idle, in round-robin order. Only then does it move `snd_nxt` and
  start the pacing delay.
* **Waiting for the window.** The ns-3 model asks every queue pair of the port again after each
  event. In Days the sender cancels its tick when the window closes and an ACK starts it again. It
  remembers the time of the cancelled tick, the *floor*. A sender that an ACK releases by the floor
  ticks at the floor. A sender released later ticks at once, and its grid starts again there. The
  tick is not cancelled if the retransmission timeout is due at the same instant.
* **Credit of the wait for the window.** Pacing runs on while the window is closed, as in both
  sources: the NIC of the paper gives credit to every flow in proportion to its rate, and sends a
  packet when the credit suffices and the window permits (§4.2), and in ns-3 the pacing delay runs
  from the last packet. Days adds this credit when an ACK releases the sender after its floor
  (`Sender.waited`): the time since the floor at the rate after this ACK. `ChangeRate` of ns-3 also
  counts the whole delay at the new rate. The wait never raises the credit of the tick at the
  release above the cost of the next packet, so a long wait does not lead to a burst. A timeout
  adds no credit for the wait. The ns-3 model has no timeout.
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
* **Stop.** A tick after the end of the simulation is not scheduled.
-/

namespace HpccSpec

/-- The parameters of one flow. -/
structure Flow where
  control : Config
  /-- Payload bytes of a full packet. -/
  mtu : Nat
  /-- Payload bytes of the flow. -/
  total : Nat
  /-- Time between two ticks of the pacer. -/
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
  /-- The window is closed. The cancelled tick was due at `floor`. -/
  | held (floor : Nat)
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
  /-- Pacing credit. -/
  credit : Nat
  /-- When the retransmission timeout is due. -/
  deadline : Option Nat
  /-- One time on the pacing grid. -/
  anchor : Nat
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

/-- The credit that one tick adds. -/
def Sender.earned (f : Flow) (s : Sender) : Nat := s.control.currentRateBps * f.interval

/-- Bytes of the packet at `psn` on the wire. -/
def Flow.wire (f : Flow) (psn : Nat) : Nat := packetPayloadBytes f.mtu f.total psn + f.overhead

/-- Whether the next tick will send a packet if nothing changes before it. -/
def Sender.ready (f : Flow) (s : Sender) : Bool :=
  s.next < f.total && !s.closed && s.credit + s.earned f ≤ maxU128 &&
    packetCreditCost (f.wire s.next) ≤ s.credit + s.earned f

def Sender.status (f : Flow) (s : Sender) : Status :=
  if f.total ≤ s.una then .finished
  else match s.pacer with
    | .armed _ => if s.ready f then .scheduled else .blocked
    | .held _ | .idle => .blocked
    | .stopped _ => .stopped

/-- Schedule a tick at `t` unless the simulation ends before. -/
def schedule (stop t : Nat) : Pacer := if t ≤ stop then .armed t else .stopped t

/-- The tick that is scheduled. -/
def Pacer.due : Pacer → Option Nat
  | .armed t => some t
  | _ => none

/-- The first point of the grid after `now`. -/
def grid (f : Flow) (anchor now : Nat) : Nat :=
  if now < anchor then anchor else anchor + ((now - anchor) / f.interval + 1) * f.interval

/-- The pacer of a flow with nothing to send. Only a flow that is not finished stays stopped. -/
def Sender.rest (f : Flow) (s : Sender) : Pacer :=
  match s.pacer with
  | .armed t => .armed t
  | .stopped t => if f.total ≤ s.una then .idle else .stopped t
  | _ => .idle

/-- Start the pacer on its grid. A scheduled tick stays. -/
def Sender.restart (f : Flow) (now stop : Nat) (s : Sender) : Sender :=
  match s.pacer with
  | .armed _ => s
  | _ =>
    if f.total ≤ s.next ∨ f.total ≤ s.una then { s with pacer := s.rest f }
    else { s with pacer := schedule stop (grid f s.anchor now) }

/-- The tick that a step scheduled. -/
def scheduled (before after : Sender) : Option Nat :=
  match before.pacer with
  | .armed _ => none
  | _ => after.pacer.due

/-! ## A pacing tick -/

/-- Add the credit of one tick and send the next packet if the credit covers it. The result has the
packet and the time of a new retransmission timeout. -/
def Sender.send (f : Flow) (now : Nat) (s : Sender) : Sender × Option Data × Option Nat :=
  if f.total ≤ s.next then (s, none, none)
  else
    let credit := s.credit + s.earned f
    let cost := packetCreditCost (f.wire s.next)
    if credit < cost then ({ s with credit := credit }, none, none)
    else
      let after := s.next + packetPayloadBytes f.mtu f.total s.next
      let again := decide (s.next < s.sent)
      let timer := if f.rto ≠ 0 ∧ s.sent ≤ s.una then some (now + f.rto) else none
      ({ s with
          credit := credit - cost
          next := after
          sent := if again then s.sent else after
          packets := if again then s.packets else s.packets + 1
          deadline := timer.or s.deadline },
        some ⟨s.next, packetPayloadBytes f.mtu f.total s.next, f.wire s.next, again⟩, timer)

/-- The pacer after a tick at `now`. -/
def Sender.after (f : Flow) (now stop : Nat) (sent : Bool) (s : Sender) : Pacer :=
  if f.total ≤ s.next then .idle
  else if stop < now + f.interval then .stopped (now + f.interval)
  else if sent ∧ s.closed ∧ s.deadline ≠ some (now + f.interval) then .held (now + f.interval)
  else .armed (now + f.interval)

structure Tick where
  sender : Sender
  data : Option Data
  /-- A new retransmission timeout. -/
  timer : Option Nat
  /-- The next tick. -/
  tick : Option Nat
  deriving Repr, DecidableEq

/-- A tick at `now` on an open link. While the window is closed the sender does not send. The reply
that opens the window adds the credit of the wait (`Sender.waited`). -/
def Sender.tick (f : Flow) (now stop : Nat) (s : Sender) : Tick :=
  if s.next < f.total ∧ s.closed then ⟨{ s with pacer := .held now }, none, none, none⟩
  else
    let (sent, data, timer) := s.send f now
    let pacer := sent.after f now stop data.isSome
    ⟨{ sent with pacer := pacer }, data, timer, pacer.due⟩

/-- A tick on a link that is paused or has no credit. The sender does nothing until the link
restarts it. -/
def Sender.pause (s : Sender) : Sender := { s with pacer := .idle }

/-- Whether a flow on a paused link has to be restarted. -/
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

/-- The credit of a sender whose window opens at `now`, after its floor. Pacing runs on while the
window is closed, so the sender adds the credit of the time since the floor at its current rate.
The wait never raises the credit of the tick that follows at once above the cost of the next
packet. -/
def Sender.waited (f : Flow) (floor now : Nat) (s : Sender) : Nat :=
  s.credit + min (s.control.currentRateBps * (now - floor))
    (packetCreditCost (f.wire s.next) - s.earned f - s.credit)

/-- The pacer after a reply. A sender that waits for the window starts again when the window is
open: at its floor, or at once with the credit of its wait if the floor has passed. Any other
sender starts again on its grid if the reply was fresh. -/
def Sender.release (f : Flow) (now stop : Nat) (fresh : Bool) (s : Sender) : Sender :=
  if f.total ≤ s.next ∨ f.total ≤ s.una then { s with pacer := s.rest f }
  else match s.pacer with
    | .armed _ => s
    | .held floor =>
      if s.closed then s
      else if now ≤ floor then { s with pacer := schedule stop floor }
      else { s with credit := s.waited f floor now, anchor := now, pacer := schedule stop now }
    | .idle | .stopped _ => if fresh then s.restart f now stop else s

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
def Sender.start (now : Nat) (s : Sender) : Sender := { s with anchor := now, pacer := .armed now }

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
  held : ∀ t, s.pacer = .held t → s.next < f.total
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
