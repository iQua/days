import Proof.RoundRobin.Spec

/-!
# DRR orders of service, checked against Figure 4

One port at 8 Gb/s, so one byte takes one nanosecond. At one instant the
arrivals come first, then the end of a transmission, then the choice.
Each expected order was written by hand from the source's Figure 4. In every
scenario the classes become active in the order in which the pointer meets
them, so the source's active list gives the same order as the fixed indices.
-/

namespace RoundSpec.Examples

open LeanGuard.Days.Semantics

/-- `count` packets of one class that arrive together. -/
def burst (time cls count size : Nat) : List (Nat × Nat × Nat) :=
  List.replicate count (time, cls, size)

/-- A source with a window of one packet: after each packet of class `cls` has
left, the next one arrives `delay` later. -/
structure Window where
  cls : Nat
  delay : Nat

structure Sent where
  start : Nat
  cls : Nat
  /-- The pointer moved before this packet, so a new visit begins with it. -/
  opens : Bool

/-- The first `limit` packets that the port sends. -/
def run (limit : Nat) (weights : List Nat) (arrivals : List (Nat × Nat × Nat))
    (window : Option Window := none) : Except String (List Sent) := do
  let some shares := quanta weights | throw "weights too large"
  let mut state := fresh .drr shares
  let mut future := arrivals.zipIdx.map fun ((time, cls, size), id) => (time, Packet.mk id cls size)
  let mut waiting : List Packet := []
  let mut time := 0
  let mut sent := []
  for step in [:limit] do
    if waiting.isEmpty then
      let some next := (future.map (·.1)).min? | break
      time := max time next
    let (now, later) := future.partition (·.1 ≤ time)
    waiting := waiting ++ now.map (·.2)
    future := later
    let some served ← choose state waiting waiting | throw "no choice"
    let p := served.selected
    sent := sent ++ [⟨time, p.flow, served.skipped ≠ 0⟩]
    state := served.after
    waiting := waiting.filter (·.id ≠ p.id)
    time := time + p.sizeBytes
    if let some w := window then
      if w.cls = p.flow then
        future := future ++ [(time + w.delay, { p with id := arrivals.length + step })]
  return sent

def order (r : Except String (List Sent)) : List Nat := (r.toOption.getD []).map (·.cls)

/-- The class of each visit in which a packet was sent. -/
def visits (r : Except String (List Sent)) : List Nat :=
  ((r.toOption.getD []).filter (·.opens)).map (·.cls)

def starts (r : Except String (List Sent)) (cls : Nat) : List Nat :=
  ((r.toOption.getD []).filter (·.cls = cls)).map (·.start)

/-- Class 1 becomes active during the first visit of class 0, whose quantum of
12,000 bytes pays for 8 packets. Class 1 is next, at 12,000 ns. -/
def eightToOne := run 30 [8, 1] (burst 0 0 20 1500 ++ burst 100 1 1 1500)

#guard order eightToOne =
  [0,0,0,0,0,0,0,0, 1, 0,0,0,0,0,0,0,0, 0,0,0,0]
#guard starts eightToOne 1 = [12000]

/-- Quanta of two packets and one. -/
def twoToOne := run 30 [2, 1] (burst 0 0 8 1500 ++ burst 100 1 3 1500)

#guard order twoToOne = [0,0, 1, 0,0, 1, 0,0, 1, 0,0]

/-- Equal quanta of three packets. -/
def threeEach := run 30 [1, 1] (burst 0 0 12 500 ++ burst 100 1 6 500)

#guard order threeEach = [0,0,0, 1,1,1, 0,0,0, 1,1,1, 0,0,0, 0,0,0]

/-- Three classes with quanta of two packets. Classes 0 and 1 are active from
the start, so the active list begins with class 0. Class 2 joins behind 1. -/
def thirdJoins := run 30 [1, 1, 1] (burst 0 0 4 750 ++ burst 0 1 4 750 ++ burst 100 2 4 750)

#guard order thirdJoins = [0,0, 1,1, 2,2, 0,0, 1,1, 2,2]

/-- Proof of Theorem 3: if flows i and j are backlogged, then "flow j will be
served before flow i is served again". Between two visits of i there is one of j. -/
def between (i j : Nat) (visits : List Nat) : Bool :=
  let both := visits.filter fun c => c = i || c = j
  (both.zip both.tail).all fun (a, b) => a ≠ i || b ≠ i

/-- Three classes, all backlogged from 200 ns until their last visit. -/
def backlogged := run 30 [1, 1, 1] (burst 0 0 9 500 ++ burst 100 1 9 500 ++ burst 200 2 9 500)

#guard visits backlogged = [0, 1, 2, 0, 1, 2, 0, 1, 2]
#guard [0, 1, 2].all fun i => [0, 1, 2].all fun j => i = j || between i j (visits backlogged)

/-- A packet of 9,000 bytes gets 1,500 at each visit and leaves at the sixth,
after class 0 has sent once before each of the six visits. -/
def jumbo := run 30 [1, 1] (burst 0 0 10 1500 ++ burst 100 1 1 9000)

#guard order jumbo = [0,0,0,0,0,0, 1, 0,0,0,0]
#guard starts jumbo 1 = [6 * 1500]

/-- One flow is always backlogged, the other has a window of one packet. The
small flow sends one packet in each visit, the other three, whichever class
number each of them has. -/
def small (cls : Nat) := run 40 [1, 1]
  (burst 0 (1 - cls) 40 500 ++ burst 100 cls 1 500) (some ⟨cls, 200⟩)

#guard (starts (small 1) 1).length = 10 && (starts (small 1) 0).length = 30
#guard (starts (small 0) 0).length = 10 && (starts (small 0) 1).length = 30

/-- The first 500-byte packet drains class 0. Its next visit starts without
the unused 1,000 bytes, so it cannot send both new packets in that visit. -/
def drained := run 30 [1, 1]
  (burst 0 0 1 500 ++ burst 0 1 3 1500 ++ burst 600 0 1 1500 ++ burst 600 0 1 1000)

#guard order drained = [0, 1, 0, 1, 0, 1]

/-- Passing class 1 while it is empty earns no credit for its later packets. -/
def empty := run 30 [1, 1] (burst 0 0 6 1500 ++ burst 4600 1 2 1000)

#guard order empty = [0, 0, 0, 0, 1, 0, 1, 0]

/-! A PAUSE is a Days rule, not one of the source. -/

/-- Class 1 is paused when the pointer passes. Its credit stays as it is. -/
example : (choose ⟨.drr, [1500, 1500], 0, [0, 200]⟩
    [⟨0, 0, 1500⟩, ⟨1, 0, 1500⟩, ⟨2, 1, 1500⟩] [⟨0, 0, 1500⟩, ⟨1, 0, 1500⟩]).toOption =
    some (some ⟨⟨0, 0, 1500⟩, ⟨.drr, [1500, 1500], 0, [0, 200]⟩, 2⟩) := by
  decide +kernel

/-- A pause cut off the visit of class 1 with 1,000 bytes left. After the resume
it sends 500 bytes from that credit, without a new quantum. -/
example : (choose ⟨.drr, [1500, 1500], 0, [0, 1000]⟩
    [⟨0, 0, 1500⟩, ⟨1, 1, 500⟩, ⟨2, 1, 1500⟩] [⟨0, 0, 1500⟩, ⟨1, 1, 500⟩, ⟨2, 1, 1500⟩]).toOption =
    some (some ⟨⟨1, 1, 500⟩, ⟨.drr, [1500, 1500], 1, [0, 500]⟩, 1⟩) := by
  decide +kernel

/-- WRR starts where it always did. -/
example (weights : List Nat) :
    fresh .wrr weights = ⟨.wrr, weights, 0, List.replicate weights.length 0⟩ := rfl

end RoundSpec.Examples
