import Proof.Queue.Spec

/-!
# The ECN mark at departure

An option of a switch. Without it, the ramp of marks decides when a packet joins an egress queue (`QueueSpec.arrival`). With it, the
ramp decides when the packet leaves the queue, from the bytes that it leaves behind.

## Normative source

Ultra Ethernet Consortium, *Ultra Ethernet Specification*, version 1.1 (October 12, 2026). Page numbers are the printed ones.

* **When.** §3.6.4.1, p. 441: "Switches SHOULD perform ECN marking when the packet is dequeued." The reason stands there too: the
  sender of NSCC "will not perform as desired if ECN-CE is set on enqueue". §1.5.3.5, p. 68, and §1.6.3, p. 73: "marking congested packets when dequeuing
  for transmission".
* **From which bytes.** §3.6.13, p. 477: "modern Ethernet switches set ECN on a packet when it is dequeued, based on the queue size at the
  time of dequeue." §3.6.4.1, p. 441: "UET switches MUST support using instantaneous queue depth". §4.2.9.4, p. 626, calls the depth
  "at the point when a CSIG-tagged packet is dequeued for onward forwarding" analogous to ECN marks.
* **Which packets are meant.** The mark speaks about the packets behind the one that carries it. P. 477, with a mark and a short delay:
  "Network is becoming congested for packets after this one". P. 478, without a mark and with a long delay: "the queue behind it has
  drained below the ECN setting threshold".
* **The probability.** §3.6.4.1, p. 441: a threshold, or a probability that varies with the depth. §3.6.17, p. 514: the two thresholds.
  This is `QueueSpec.Ramp`.
* **Trimmed packets.** §4.1.1, p. 594: "A switch SHOULD NOT perform ECN marking on trimmed packets", and they "carry the ECN bits of the
  original data packet". §3.6.17, p. 515: "ECN SHOULD be disabled for queue_med and queue_high." §3.6.4.7, p. 445: each class has
  its own buffer and its own marks.

*Multipath Reliable Connection* 1.0 calls the mark "a leading indicator" and takes the thresholds from Ultra Ethernet. It does not say
when a switch marks.

The ramp, its probability, the draw, the capacity, the queue and its service are `QueueSpec`. This file uses them unchanged.

## The rule

1. **Arrival.** The capacity is tested as before, with the arriving packet. A kept packet joins the queue as it came. Nothing is
   marked and nothing is drawn.
2. **Departure.** A packet leaves its queue when its transmission starts. The packet that the discipline has chosen is taken out. Then the
   same ramp with the same draw decides from the bytes that still wait.
3. **The mark goes with the packet.** It is on the packet when it arrives at the next node. A mark from an earlier switch stays.

## Differences from the source

1. **It is an option, and the default is the mark at arrival.** The source says SHOULD. The rule at arrival is the one of the DCQCN paper,
   and runs without the option keep their results.
2. **The start of the transmission** is the departure. The source does not say whether a packet is dequeued at the start or at the end of
   its transmission. Here it leaves the queue at the start (`Port.serve`), and the bytes in service count nowhere. The simulator of the
   consortium (htsim, `CompositeQueue::completeService`) marks at the end: so packets that arrive during this one transmission count
   there and not here. The simulator of the HPCC authors (`SwitchNode::SwitchNotifyDequeue`) marks at the start, as here.
3. **The leaving packet does not count.** The source does not say it in one sentence. But a mark is about the packets "after this one" and
   the queue "behind it". Both simulators subtract the packet before they decide. So a packet that leaves nothing behind is never
   marked, however large it is.
4. **One depth for each queue.** The bytes of all packets in it count, also of other service classes, of packets without data, and of
   a class that PFC has paused, as at arrival. The source looks at "the traffic class used by the protocol" (p. 441).
5. **At exactly `kmax`** the mark is certain, as in `QueueSpec`. Both simulators mark for certain only above it, and so does the text of
   MRC 1.0 (p. 61, "exceeds max_thresh").
6. **Not with link credits**: networks for which the source writes this do not have them (§3.6.4.6, p. 445). They stay with the mark at
   arrival. PFC is allowed.

## Together with the rest

* **Same instant.** Within one nanosecond, Days takes arrivals first, then ends of transmissions, then starts
  (`docs/content/docs/design/events.mdx`, "The key of an event"). So a packet that arrives in the nanosecond in which another one leaves
  counts as waiting behind it.
* **One draw.** A packet draws at most once in each queue, at arrival or at departure. So the option uses the same `variate`.
* **Disciplines.** All of them choose as before, and a mark changes no choice. `leave` takes the chosen packet and the bytes behind it.
* **Trimming** (`Proof/Trim/Spec.lean`). The capacity is tested at arrival, so trims are the same with and without the option for the
  same queue. A packet that is trimmed keeps the marks of earlier switches and gets none here. The depth is the one of the class
  `data` alone, since the class `high` has a buffer of its own. A packet that leaves `high`, trimmed or control, is not decided:
  `leave` is not called for it, also if much data waits. `TrimSpec.arrive` takes the `MarkPoint`: with `departure`, a kept data packet
  stays as it came. After `TrimSpec.serve` has chosen a data packet, `leave` gets `bytesOf` of the class `data` that remains.
* **Records.** Each packet has one row of the ramp in each queue: at arrival if it is dropped, otherwise at its departure, with the
  bytes behind it as the depth.

## Units and ranges

Bytes, natural numbers, in the ranges of `QueueSpec`.
-/

namespace QueueSpec

/-- The key `ecn_mark` of a switch. The default is `arrival`. -/
inductive MarkPoint
  | arrival
  | departure
  deriving DecidableEq, Repr

inductive MarkRefusal
  /-- Without a ramp there are no marks. -/
  | noRamp
  /-- Difference 6. -/
  | linkCredits
  deriving DecidableEq, Repr

/-- The checks of a scenario. -/
def MarkPoint.refusal (m : MarkPoint) (pol : Policy) (credits : Bool) : Option MarkRefusal :=
  match m, pol with
  | .arrival, _ => none
  | .departure, .tailDrop _ => some .noRamp
  | .departure, .ramp _ => if credits then some .linkCredits else none

/-- **Arrival**, after the PFC gate. With `departure`, the policy decides as for a packet that cannot be marked: only the capacity counts.
Only a drop writes its row now. -/
def MarkPoint.onArrival (m : MarkPoint) (pol : Policy) (p : Port) (x : Packet) (u : Nat) (veto : Bool) :
    Option (Port × Action × Option AqmRow) :=
  match m with
  | .arrival => QueueSpec.arrival pol p x u veto
  | .departure =>
    if veto then some (p.accept x .drop, .drop, none)
    else (pol.decide p.waiting.length p.depth { x with capable := false } u).map fun a =>
      (p.accept x a, a, if a = .drop then aqmRow pol p.depth x a else none)

/-- The ramp at a departure: the usual decision with `behind` waiting bytes and no new bytes. It never drops (`leaving_eq`). -/
def Ramp.leaving (r : Ramp) (capable : Bool) (behind u : Nat) : Action := r.decide capable behind 0 u

/-- **Departure** of the packet `x` that a discipline has chosen and taken out. `behind`: the bytes that still wait in its queue. `u`: its
variate. The result is the packet as it goes on the wire. -/
def MarkPoint.leave (m : MarkPoint) (pol : Policy) (behind : Nat) (x : Packet) (u : Nat) : Packet × Option AqmRow :=
  match m, pol with
  | .departure, .ramp r =>
    let a := r.leaving x.capable behind u
    (x.after a, aqmRow pol behind x a)
  | _, _ => (x, none)

/-- `Port.serve` with the departure. `u` gives the variate of each payload: `variate seed node queue`. -/
def MarkPoint.serve (m : MarkPoint) (pol : Policy) (p : Port) (open_ : Packet → Bool) (u : Nat → Nat) :
    Option (Port × Option Packet × Option AqmRow) :=
  (p.serve open_).map fun
    | (p', none) => (p', none, none)
    | (p', some x) =>
      let (y, row) := m.leave pol p'.depth x (u x.payload)
      ({ p' with busy := some y }, some y, row)

/-! ## Facts -/

/-- Without the option, an arrival is the one of `QueueSpec`, and a leaving packet does not change. -/
theorem arrival_default (pol : Policy) (p : Port) (x : Packet) (u : Nat) (veto : Bool) :
    MarkPoint.arrival.onArrival pol p x u veto = QueueSpec.arrival pol p x u veto := rfl

theorem leave_default (pol : Policy) (behind : Nat) (x : Packet) (u : Nat) :
    MarkPoint.arrival.leave pol behind x u = (x, none) := rfl

/-- A queue within its capacity: a leaving packet is marked if it can be and its draw lies below the probability at the bytes behind it. -/
theorem leaving_eq (r : Ramp) (capable : Bool) (behind u : Nat) (h : behind ≤ r.capacity) (w : r.capacity ≤ maxWord) :
    r.leaving capable behind u =
      if capable ∧ (u : ℚ) / (word : ℚ) < r.probability behind then .mark else .enqueue := by
  have : ¬(maxWord < behind ∨ r.capacity < behind) := by omega
  simp [Ramp.leaving, Ramp.decide, this]

/-- An arrival never marks with the option, whatever the queue holds. -/
theorem arrival_unmarked (r : Ramp) (waitingBytes bytes u : Nat) : r.decide false waitingBytes bytes u ≠ .mark := by
  unfold Ramp.decide
  simp only [Bool.false_eq_true, false_and, ite_false]
  split <;> simp

/-- The option changes no drop: for the same queue, the same packets are kept, and with trimming the same ones are trimmed. -/
theorem same_drops (r : Ramp) (capable : Bool) (waitingBytes bytes u u' : Nat) :
    r.decide false waitingBytes bytes u = .drop ↔ r.decide capable waitingBytes bytes u' = .drop := by
  simp only [Ramp.decide]
  split
  · simp
  · simp only [Bool.false_eq_true, false_and, ite_false]
    split <;> simp

/-- A kept packet leaves the queue within its capacity, as `leaving_eq` needs it. A departure only takes bytes away. -/
theorem kept_fits (r : Ramp) (capable : Bool) (waitingBytes bytes u : Nat)
    (h : r.decide capable waitingBytes bytes u ≠ .drop) : waitingBytes + bytes ≤ r.capacity := by
  simp only [Ramp.decide] at h
  split at h
  · simp at h
  · omega

/-! ## Worked cases

By hand from the source. The ramp has room for 10,000 bytes, starts at 2,000 and is certain from 6,000 on, with `Pmax = 1/2`. So with
`d` bytes behind, the probability is `(d - 2,000) / 8,000`. `top` is the largest variate: it marks only where the mark is certain. -/

namespace MarkAtDepartureExamples

def ramp : Policy := .ramp { capacity := 10000, kmin := 2000, kmax := 6000, num := 1, den := 2 }

def top : Nat := 2 ^ 64 - 1

def data (payload bytes : Nat) (ce : Bool := false) : Packet := ⟨payload, bytes, true, ce⟩
/-- An ACK in the same queue. -/
def ack (payload bytes : Nat) : Packet := ⟨payload, bytes, false, false⟩

def idle (waiting : List Packet) : Port := ⟨waiting, none, true, 0, 0⟩

def all : Packet → Bool := fun _ => true

/-- The mark of the packet that leaves, if there is one. -/
def mark (waiting : List Packet) (u : Nat) (open_ : Packet → Bool := all) : Option (Nat × Bool) :=
  (MarkPoint.departure.serve ramp (idle waiting) open_ fun _ => u).bind fun (_, x, _) => x.map fun x => (x.payload, x.ce)

/-- 1. Arrival far above `kmax`: 6,000 wait and 1,000 come. The rule at arrival marks. With the option the packet joins unmarked, without
a row. -/
example :
    QueueSpec.arrival ramp (idle [data 1 6000]) (data 2 1000) top false =
      some (idle [data 1 6000, data 2 1000 true], .mark, some ⟨6000, 1000, false, true, .mark⟩) ∧
    MarkPoint.departure.onArrival ramp (idle [data 1 6000]) (data 2 1000) top false =
      some (idle [data 1 6000, data 2 1000], .enqueue, none) := by
  constructor <;> decide +kernel

/-- 2. The capacity holds at arrival, with the arriving packet: 9,000 + 1,000 fits, 9,000 + 1,001 does not, and the drop writes its row. A
veto of PFC writes none. -/
example :
    (MarkPoint.departure.onArrival ramp (idle [data 1 9000]) (data 2 1000) 0 false).map (·.2) = some (.enqueue, none) ∧
    MarkPoint.departure.onArrival ramp (idle [data 1 9000]) (data 2 1001) 0 false =
      some ({ idle [data 1 9000] with dropped := 1 }, .drop, some ⟨9000, 1001, false, false, .drop⟩) ∧
    (MarkPoint.departure.onArrival ramp (idle []) (data 2 1000) 0 true).map (·.2) = some (.drop, none) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- 3. A packet of 6,000 bytes at an empty queue. The rule at arrival marks it for certain. With the option it leaves nothing behind and is
not marked, even with the smallest variate. -/
example :
    (QueueSpec.arrival ramp (idle []) (data 1 6000) top false).map (·.2.1) = some .mark ∧
    mark [data 1 6000] 0 = some (1, false) := by
  constructor <;> decide +kernel

/-- 4. On the ramp: 4,000 bytes behind, probability 2,000 / 8,000 = 1/4. The variate `2^62` is exactly 1/4 of `2^64`: no mark. One less:
mark. The packet itself has 1,000 bytes. If they counted, the probability would be 3/8 and both would be marked. The row has the bytes
behind. -/
example :
    mark [data 1 1000, data 2 4000] (2 ^ 62) = some (1, false) ∧
    mark [data 1 1000, data 2 4000] (2 ^ 62 - 1) = some (1, true) ∧
    MarkPoint.departure.serve ramp (idle [data 1 1000, data 2 4000]) all (fun _ => 2 ^ 62 - 1) =
      some (⟨[data 2 4000], some (data 1 1000 true), false, 0, 0⟩, some (data 1 1000 true),
        some ⟨4000, 1000, false, true, .mark⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- 5. The two ends: with 2,000 bytes behind never, with 6,000 always, with 5,999 not always. -/
example :
    mark [data 1 1000, data 2 2000] 0 = some (1, false) ∧
    mark [data 1 1000, data 2 6000] top = some (1, true) ∧
    mark [data 1 1000, data 2 5999] top = some (1, false) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- 6. The same nanosecond: 5,000 bytes wait behind packet 1, and packet 3 of 1,000 bytes arrives when packet 1 leaves. The arrival
comes first, so 6,000 bytes are behind packet 1 and its mark is certain. Without packet 3 it would not be. -/
example :
    ((MarkPoint.departure.onArrival ramp (idle [data 1 1000, data 2 5000]) (data 3 1000) top false).bind fun (p, _) =>
      MarkPoint.departure.serve ramp p all fun _ => top).map (·.2.1) = some (some (data 1 1000 true)) ∧
    mark [data 1 1000, data 2 5000] top = some (1, false) := by
  constructor <;> decide +kernel

/-- 7. Three packets of 3,000 bytes arrive together at a free port. At arrival they see 3,000, 6,000 and 9,000 bytes, so the second and
the third are marked for certain. With the option they leave 6,000, 3,000 and 0 bytes behind, so only the first is: the sender hears
of the queue earlier. -/
example :
    ((QueueSpec.arrival ramp (idle []) (data 1 3000) top false).map (·.2.1),
      (QueueSpec.arrival ramp (idle [data 1 3000]) (data 2 3000) top false).map (·.2.1),
      (QueueSpec.arrival ramp (idle [data 1 3000, data 2 3000]) (data 3 3000) top false).map (·.2.1)) =
      (some .enqueue, some .mark, some .mark) ∧
    mark [data 1 3000, data 2 3000, data 3 3000] top = some (1, true) ∧
    mark [data 2 3000, data 3 3000] top = some (2, false) ∧
    mark [data 3 3000] top = some (3, false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 8. An ACK in the queue is never marked, but its bytes count for the data before it: 5,936 + 64 = 6,000. -/
example :
    mark [ack 1 64, data 2 6000] 0 = some (1, false) ∧
    mark [data 1 1000, data 2 5936, ack 3 64] top = some (1, true) := by
  constructor <;> decide +kernel

/-- 9. PFC has paused the class of packet 1. Packet 2 leaves, and the 6,000 bytes of packet 1 count. -/
example : mark [data 1 6000, data 2 1000] top (fun x => x.payload != 1) = some (2, true) := by decide +kernel

/-- 10. A mark of an earlier switch stays, also if nothing is behind. -/
example : mark [data 1 1000 true] top = some (1, true) := by decide +kernel

/-- 11. Without the option the packet leaves as it came, though 6,000 bytes are behind it. -/
example : MarkPoint.arrival.serve ramp (idle [data 1 1000, data 2 6000]) all (fun _ => 0) =
    some (⟨[data 2 6000], some (data 1 1000), false, 0, 0⟩, some (data 1 1000), none) := by decide +kernel

/-- 12. The checks: no ramp, link credits, accepted, and no option. -/
example :
    MarkPoint.departure.refusal (.tailDrop 10) false = some .noRamp ∧
    MarkPoint.departure.refusal ramp true = some .linkCredits ∧
    MarkPoint.departure.refusal ramp false = none ∧
    MarkPoint.arrival.refusal (.tailDrop 10) true = none := by
  decide

end MarkAtDepartureExamples

end QueueSpec
