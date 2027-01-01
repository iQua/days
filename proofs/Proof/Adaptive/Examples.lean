import Proof.Adaptive.Spec

/-!
# Worked cases of DRILL(2, 1)

Each case follows from the sentences quoted in `Spec.lean` and is computed by
hand. The hashes of case 6 come from a separate SplitMix64 program. The
numbers serve as test vectors.

Two fabrics:

* `rail`: a rail fabric with 2 leaves (switches 0 and 1) and 4 spines
  (switches 2, 3, 4, 5).
* `tree`: a fat tree with k = 4. Leaves are 0–7 (two per pod), aggregation
  switches 8–15 (two per pod), cores 16–19.
-/

namespace AdaptiveSpec.Examples

open AdaptiveSpec
open RailSpec (Node)
open SpraySpec (Fabric)

def rail : Fabric := .rail 2 4
def tree : Fabric := .fatTree ⟨4⟩

/-- Bytes at the ports to switches 2, 3, 4 and 5. -/
def bytes (a b c d : Nat) : Nat → Nat
  | 2 => a | 3 => b | 4 => c | 5 => d | _ => 0

/-! ## 1–5. The choice

`choose load first second memory`. -/

/-- 1. The first sample has the fewest bytes. -/
example : choose (bytes 100 200 300 400) 2 3 (some 4) = 2 := by decide

/-- 2. The second sample has the fewest bytes. -/
example : choose (bytes 200 100 300 400) 2 3 (some 4) = 3 := by decide

/-- 3. The remembered port has the fewest bytes. Port 5 has fewer still, but it
is neither sampled nor remembered. -/
example : choose (bytes 300 200 100 0) 2 3 (some 4) = 4 := by decide

/-- 3b. The length of the remembered port is the current one: port 4 was the
least loaded before, and now has the most bytes. -/
example : choose (bytes 300 200 900 0) 2 3 (some 4) = 3 := by decide

/-- 4. Ties. All equal: the first sample. The second sample equals the memory:
the second sample. The first sample equals the memory: the first sample. -/
example : choose (bytes 0 0 0 0) 2 3 (some 4) = 2 := by decide
example : choose (bytes 200 100 100 0) 2 3 (some 4) = 3 := by decide
example : choose (bytes 100 200 100 0) 2 3 (some 4) = 2 := by decide

/-- 4b. One byte decides. -/
example : choose (bytes 100 99 98 0) 2 3 (some 4) = 4 := by decide

/-- 5. The first decision of a switch has no memory. -/
example : choose (bytes 200 100 0 0) 2 3 none = 3 := by decide

/-! ## 6. The samples

Seed 7. The switches make decisions 0, 1, 2, …; a pair holds two positions in
the list of candidates. -/

example : SpraySpec.hashWords 7 tagFirst [0, 0] = 0x9a745e6f60165e86 := by decide
example : SpraySpec.hashWords 7 tagSecond [0, 0] = 0x25de77326ad8fc80 := by decide

/-- Switch 0, four candidates. In decision 0 the second draw is 2 of the
three remaining positions 0, 1, 3, so it is position 3. -/
example : (List.range 10).map (samples 7 0 · 4) =
    [(2, 3), (0, 1), (0, 3), (3, 2), (3, 1), (0, 1), (0, 2), (1, 3), (3, 0), (0, 2)] := by decide

/-- Switch 8, the same seed: other samples. -/
example : (List.range 6).map (samples 7 8 · 4) =
    [(1, 0), (2, 3), (0, 3), (3, 0), (3, 0), (0, 3)] := by decide

/-- Two candidates: both are always samples, in either order. -/
example : (List.range 6).map (samples 7 0 · 2) =
    [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1)] := by decide

/-- Three candidates. -/
example : (List.range 6).map (samples 7 0 · 3) =
    [(2, 0), (0, 2), (2, 0), (2, 0), (1, 0), (0, 2)] := by decide

/-! ## 7. The candidates -/

/-- Leaf 0 to leaf 1 across the spines; a spine has one way down; at the
destination leaf there is no next switch. -/
example : nextHops rail 0 1 = [2, 3, 4, 5] := by decide
example : nextHops rail 3 1 = [1] := by decide
example : nextHops rail 1 1 = [] := by decide

/-- From leaf 0 to leaf 6 (pod 3): up to 8 or 9, then from 8 to core 16 or 17,
then one way down through 14. To leaf 1 of the same pod: one way down from 8. -/
example : nextHops tree 0 6 = [8, 9] := by decide
example : nextHops tree 8 6 = [16, 17] := by decide
example : nextHops tree 9 6 = [18, 19] := by decide
example : nextHops tree 17 6 = [14] := by decide
example : nextHops tree 14 6 = [6] := by decide
example : nextHops tree 8 1 = [1] := by decide

/-- Every path that the switches can choose. -/
def walks (f : Fabric) : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, s, dst =>
    if s = dst then [[s]]
    else (nextHops f s dst).flatMap fun n => (walks f fuel n dst).map (s :: ·)

/-- They are the equal-cost shortest paths over which spraying spreads its
packets, for all pairs of leaves. Five switches are the longest path. -/
example : (List.range 8).all (fun s => (List.range 8).all fun d =>
    walks tree 5 s d == tree.allSwitchPaths s d) = true := by decide
example : (List.range 2).all (fun s => (List.range 2).all fun d =>
    walks rail 3 s d == rail.allSwitchPaths s d) = true := by decide

/-! ## Runs of one switch

Seed 7, the leaf switch 0 of `rail`, FIFO ports that hold at most `cap` waiting
packets. Data goes to host 9 at leaf 1. The samples are those of case 6:
decision 0 takes ports 4 and 5, decision 1 takes 2 and 3, then 2 and 5, 5 and 4,
5 and 3, 2 and 3, 2 and 4, 3 and 5. -/

def policy (cap : Nat) (_ : Node) : QueueSpec.Policy := .tailDrop cap

def opened (_ : Node) (_ : QueueSpec.Packet) : Bool := true

/-- A packet `id` of `size` bytes arrives. -/
def arrive (target : Target) (id size : Nat) : Input :=
  .arrival target ⟨id, size, true, false⟩ (fun _ => 0) (fun _ => false)

def data (id size : Nat) : Input := arrive ⟨9, 1⟩ id size

/-- Bytes at ports 2, 3, 4 and 5 (waiting and in service), the memory, the
decisions and the outputs. -/
def view (r : Option (Switch × List Output)) :
    Option (List Nat × Option Nat × Nat × List Output) :=
  r.map fun (sw, out) => ([2, 3, 4, 5].map sw.load, sw.memory, sw.decisions, out)

def runLeaf (cap : Nat) (events : List Input) :=
  view ((Switch.init 0).run rail 7 (policy cap) opened events)

/-- 8. Six arrivals at one nanosecond, in the order of the event key. Each sees
the packets before it.

* Packet 1 samples 4 and 5, both empty: port 4.
* Packet 2 samples 2 and 3, both empty, and remembers 4 with 1000: port 2.
* Packet 3 samples 2 with 1000 and 5 with 0, and remembers 2: port 5.
* Packet 4 samples 5 and 4 with 1000 each, and remembers 5: port 5.
* Packet 5 samples 5 with 1500 and 3 with 0, and remembers 5: port 3.
* Packet 6 samples 2 and 3 with 1000 each, and remembers 3: port 2. -/
def six : List Input :=
  [data 1 1000, data 2 1000, data 3 1000, data 4 500, data 5 1000, data 6 1000]

example : runLeaf 0 six = some ([2000, 1000, 1000, 1500], some 2, 6,
    [.arrived (.switch 4) .enqueue true, .arrived (.switch 2) .enqueue true,
     .arrived (.switch 5) .enqueue true, .arrived (.switch 5) .enqueue false,
     .arrived (.switch 3) .enqueue true, .arrived (.switch 2) .enqueue false]) := by decide +kernel

/-- 9. The four ports then start to transmit. The packet in service still
counts, so no length changes. Packet 7 samples 2 with 2000 and 4 with 1000, and
remembers 2: port 4. Packet 8 samples 3 with 1000 and 5 with 1500, and remembers
4, which has 2000 now: port 3. -/
def served : List Input := [.ready (.switch 4), .ready (.switch 2), .ready (.switch 5),
  .ready (.switch 3)]

example : (runLeaf 0 (six ++ served)).map (·.1) =
    some [2000, 1000, 1000, 1500] := by decide +kernel

example : (runLeaf 0 (six ++ served ++ [data 7 1000, data 8 200])).map
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.drop 10)) =
  some ([2000, 1200, 2000, 1500], some 3, 8,
    [.arrived (.switch 4) .enqueue false, .arrived (.switch 3) .enqueue false]) := by decide +kernel

/-- 9b. The end of a transmission takes the 1000 bytes of packet 2 from port 2
and asks for the next selection. A queued packet keeps its port: port 2 sends
packet 6, whose 1000 bytes stay. -/
example : (runLeaf 0 (six ++ served ++ [.complete (.switch 2) 2, .ready (.switch 2)])).map
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.drop 10)) =
  some ([1000, 1000, 1000, 1500], some 2, 6,
    [.completed (.switch 2) true,
     .started (.switch 2) (some ⟨6, 1000, true, false⟩)]) := by decide +kernel

/-- 9c. A busy port with an empty queue against an idle port. At 100 Gb/s a
packet of 1000 bytes takes 80 ns. Packets 1, 2 and 3 arrive at 0, 10 and 20 ns.
Packets 1 and 2 take ports 4 and 2 and start at once. Packet 3 samples 2, busy
until 90 ns, and 5, which is idle, and remembers 2: 1000 bytes against 0, so
port 5. -/
example : runLeaf 0 [data 1 1000, .ready (.switch 4), data 2 1000, .ready (.switch 2),
      data 3 1000] =
    some ([1000, 0, 1000, 1000], some 5, 3,
    [.arrived (.switch 4) .enqueue true, .started (.switch 4) (some ⟨1, 1000, true, false⟩),
     .arrived (.switch 2) .enqueue true, .started (.switch 2) (some ⟨2, 1000, true, false⟩),
     .arrived (.switch 5) .enqueue true]) := by decide +kernel

/-- 10. Two arrivals at one nanosecond in the other order exchange their ports:
the order of the event key decides. -/
example : (runLeaf 0 [data 1 1000, data 2 500]).map (·.1) =
    some [500, 0, 1000, 0] := by decide +kernel
example : (runLeaf 0 [data 2 500, data 1 1000]).map (·.1) =
    some [1000, 0, 500, 0] := by decide +kernel

/-- 11. A loss. Each port holds one packet. Packets 1, 2 and 3 fill ports 4, 2
and 5. Packet 4 samples 5 and 4 and remembers 5, all with 1000 bytes: port 5,
which is full. The packet is dropped, although port 3 is empty. The decision
counts, and port 5 stays the memory. -/
example : runLeaf 1 [data 1 1000, data 2 1000, data 3 1000, data 4 500] =
    some ([1000, 0, 1000, 1000], some 5, 4,
    [.arrived (.switch 4) .enqueue true, .arrived (.switch 2) .enqueue true,
     .arrived (.switch 5) .enqueue true, .arrived (.switch 5) .drop false]) := by decide +kernel

/-- 12. The memory wins in a run. Ports 2 and 3 have 300 bytes each, port 4 has
100 and is remembered, port 5 is empty. Decision 5 samples 2 and 3: port 4. -/
def loaded : Switch :=
  { (Switch.init 0) with
    memory := some 4, decisions := 5
    port := fun
      | .switch 2 => { emptyPort with waiting := [⟨1, 300, true, false⟩] }
      | .switch 3 => { emptyPort with waiting := [⟨2, 300, true, false⟩] }
      | .switch 4 => { emptyPort with waiting := [⟨3, 100, true, false⟩] }
      | _ => emptyPort }

example : (view (loaded.run rail 7 (policy 0) opened [data 4 1000])).map
    (fun r => (r.1, r.2.1, r.2.2.1)) = some ([300, 300, 1100, 0], some 4, 6) := by decide +kernel

/-! ## 13. Packets that do not choose -/

/-- 13. One candidate, or the host itself: no sample is drawn, and the memory and
the count of decisions stay. Spine 3 to leaf 1, and leaf 1 to host 9. -/
example : view ((Switch.init 3).run rail 7 (policy 0) opened [data 1 1000]) =
    some ([0, 0, 0, 0], none, 0, [.arrived (.switch 1) .enqueue true]) := by decide
example : view ((Switch.init 1).run rail 7 (policy 0) opened [data 1 1000]) =
    some ([0, 0, 0, 0], none, 0, [.arrived (.host 9) .enqueue true]) := by decide

/-! ## 14. Acknowledgements choose as data does -/

/-- 14. The switch of case 12, and an ACK of 64 bytes to host 9. Decision 5
samples 2 and 3 with 300 bytes each and remembers 4 with 100: port 4. The
decision counts. -/
example : view (loaded.run rail 7 (policy 0) opened [arrive ⟨9, 1⟩ 9 64]) =
    some ([300, 300, 164, 0], some 4, 6, [.arrived (.switch 4) .enqueue true]) := by decide +kernel

/-- 14b. Data and ACKs share the draws, the queues and the memory. Packets 1, 3
and 5 are data of 1000 bytes, 2 and 4 are ACKs of 64 bytes.

* Packet 1 samples 4 and 5, both empty: port 4.
* ACK 2 samples 2 and 3, both empty, and remembers 4 with 1000: port 2.
* Packet 3 samples 2 with 64 and 5 with 0, and remembers 2: port 5.
* ACK 4 samples 5 and 4 with 1000 each, and remembers 5: port 5.
* Packet 5 samples 5 with 1064 and 3 with 0, and remembers 5: port 3. -/
example : runLeaf 0 [data 1 1000, data 2 64, data 3 1000, data 4 64, data 5 1000] =
    some ([64, 1000, 1000, 1064], some 3, 5,
    [.arrived (.switch 4) .enqueue true, .arrived (.switch 2) .enqueue true,
     .arrived (.switch 5) .enqueue true, .arrived (.switch 5) .enqueue false,
     .arrived (.switch 3) .enqueue true]) := by decide +kernel

/-- 14c. Two ACKs in the fat tree, from leaf 6 to host 0 at leaf 0. Leaf 6 can
use 14 and 15. The first ACK samples 15 and 14, both empty: port 15. The second
samples 14 with 0 bytes and 15 with 64: port 14. -/
example : ((Switch.init 6).run tree 7 (policy 0) opened [arrive ⟨0, 0⟩ 1 64, arrive ⟨0, 0⟩ 2 64]).map (·.2) =
    some [.arrived (.switch 15) .enqueue true, .arrived (.switch 14) .enqueue true] := by decide +kernel

/-- In idle switches the first ACK goes on over 18 (samples 18 and 19) and 9, the
second over 17 (samples 17 and 16) and 8. -/
example : ([15, 18, 9, 0].map fun s => ((Switch.init s).route tree 7 ⟨0, 0⟩).map (·.1)) =
    [some (.switch 18), some (.switch 9), some (.switch 0), some (.host 0)] := by decide +kernel
example : ([14, 17, 8, 0].map fun s => ((Switch.init s).route tree 7 ⟨0, 0⟩).map (·.1)) =
    [some (.switch 17), some (.switch 8), some (.switch 0), some (.host 0)] := by decide +kernel

/-! ## 15. Admission -/

def equal (_ : Nat × Nat) : Nat := 100

/-- The cables between leaves and aggregation switches have rate 100, those
between aggregation switches and cores 400: the rates of a stage are equal. -/
def tiers (c : Nat × Nat) : Nat := if c.1 < 8 then 100 else 400

/-- One slow cable from aggregation switch 8 to core 17. -/
def slow (c : Nat × Nat) : Nat := if c = (8, 17) then 40 else tiers c

example : accept tree equal [.roceSelective, .tcp, .constant] = .ok () := by decide
example : accept tree tiers [.roceSelective] = .ok () := by decide
example : accept tree slow [.roceSelective] = .error .unequalRates := by decide
example : accept rail equal [.roceSelective, .roceGoBackN] = .error (.goBackN 1) := by decide

end AdaptiveSpec.Examples
