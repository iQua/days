import Proof.Adaptive.PfcSpec
import Proof.Sp.Spec
import Proof.RoundRobin.Spec

/-!
# Worked cases of PFC beside adaptive routing

Each case follows from `PfcSpec.lean` and is computed by hand. The numbers serve as test
vectors. The fabric, the seed and the samples are those of `Examples.lean`: leaf switch 0 of
a rail fabric with 2 leaves (switches 0 and 1) and 4 spines (switches 2 to 5), seed 7. Its
decisions 0, 1, 2, … sample the ports (4, 5), (2, 3), (2, 5), (5, 4), (5, 3), (2, 3), (2, 4), (3, 5).

| Number | Process | | Number | Link |
|---|---|---|---|---|
| 0–19 | host | | `h` | host `h` to leaf 0 |
| 20 + `s` | switch `s` | | 100 + `s` | leaf 0 to spine `s` |
| | | | 200 + `h` | leaf 0 to host `h` |

All links have 100 Gb/s and 500 ns. A packet of 1000 bytes takes 80 ns, and a frame of PFC
arrives 6 + 500 = 506 ns after the event that sends it. All data goes to host 9 at leaf 1.
-/

namespace AdaptivePfcSpec.Examples

open AdaptivePfcSpec
open AdaptiveSpec (Switch Target)
open RailSpec (Node)
open DaysExecutor (LinkDescriptor Event)
open LeanGuard.Days.LinkReplay (Monitor)
open PfcControl.SwitchRole (Traffic)
open PfcControl (Frame)

def rail : SpraySpec.Fabric := .rail 2 4

def link (id source target : Nat) : LinkDescriptor := ⟨id, source, target, 100000000000, 500⟩

/-- The ports to the hosts take no part in these cases. -/
def spines : List Node := [.switch 2, .switch 3, .switch 4, .switch 5]

def site : Site where
  node := 20
  count := 26
  ports := spines
  out
    | .switch s => link (100 + s) 20 (20 + s)
    | .host h => link (200 + h) 20 h
  peer
    | .switch s => 20 + s
    | .host h => h
  into
    | .switch s => 300 + s
    | .host h => h
  port l := if 100 ≤ l ∧ l < 200 then some (.switch (l - 100)) else none
  lane l := ⟨link (200 + l) 20 l, l⟩

/-- One monitor for host 0's link at each port, in classes 0 and 1: XOFF 1500, XON 1000. -/
def monitors (capacity : Nat) (n : Node) (l p : Nat) : Option Monitor :=
  if n ∈ spines ∧ l = 0 ∧ p < 2 then some ⟨p, capacity, 1000, 1500, 1000, 0, false⟩ else none

def init (capacity : Nat) : State where
  base := Switch.init 0
  waiting _ := []
  held _ _ := []
  monitor := monitors capacity
  cursor := 0

/-- An event at `t`. The discipline of a start sees the state. -/
abbrev Step := State → Input

def event (t payload : Nat) : Event := ⟨⟨t, 0, 0, 0⟩, 20, .packetArrival, payload, false⟩

/-- Host 0's packet `id` arrives in class `p`. The flow has the number of the packet. The
discipline of the chosen port sees its queue and names a place, here the tail. -/
def data (t id bytes p : Nat) (place : List Traffic → Nat := List.length) : Step := fun st =>
  .arrival (event t id) (.host 0) ⟨9, 1⟩ ⟨id, bytes, false, false⟩ id p (fun _ => 0)
    (((st.base.route rail 7 ⟨9, 1⟩).map fun c => place (st.waiting c.1)).getD 0)

/-- Spine `s` pauses or resumes class `p` of the port to it. -/
def frame (t s p : Nat) (pause : Bool) : Step := fun _ =>
  .control ⟨20, t, 20 + s, 0, 0, 100 + s, p, pause⟩

def ready (t s : Nat) (pick : List Traffic → Option Traffic := List.head?) : Step := fun st =>
  .ready (event t 0) (.switch s) (pick (st.contenders (.switch s)))

def complete (t s id : Nat) : Step := fun _ => .complete (event t id) (.switch s)

def run (st : State) (steps : List Step) : Option (State × List Output) :=
  steps.foldlM (fun (st, os) e => do
    let (st, o) ← st.step rail 7 (fun _ => .tailDrop 0) site (e st)
    some (st, os ++ [o])) (st, [])

/-- The ports that the events touched. -/
def ports (r : Option (State × List Output)) : Option (List Node) := r.map fun r => r.2.map (·.out)

/-- The frames as the neighbours read them: controller, link, class, PAUSE, and time of arrival. -/
def frames (r : Option (State × List Output)) : Option (List (Nat × Nat × Nat × Bool × Nat)) :=
  r.map fun r => (r.2.filterMap (·.control)).map fun d =>
    let f := d.frame
    (f.controller, f.header.controlledLink, f.header.priority, f.header.pause, f.now)

/-- The packets that wait at the ports 2, 3, 4 and 5. -/
def queues (r : Option (State × List Output)) : Option (List (List Nat)) :=
  r.map fun r => [2, 3, 4, 5].map fun s => (r.1.waiting (.switch s)).map (·.payload)

/-! ## 1. Two ports pause one neighbour

All four spines have paused class 0. Host 0 sends six packets in class 0, one every 80 ns.

* Packets 1, 2 and 3 take the ports 4, 2 and 5, as in case 8 of `Examples.lean`.
* Packet 4 samples 5 and 4 with 1000 bytes each and remembers 5: port 5. It has 2000 bytes
  from this link now, and asks for silence. It is the first port: the switch sends a PAUSE.
* Packet 5 samples 5 with 2000 and 3 with 0: port 3.
* Packet 6 samples 2 and 3 with 1000 each and remembers 3: port 2, which asks too. The host is
  paused already, and no frame goes out. -/
def blocked : State := { init 16074 with held := fun
  | .switch s, 0 => [20 + s]
  | _, _ => [] }

def six : List Step := [data 580 1 1000 0, data 660 2 1000 0, data 740 3 1000 0,
  data 820 4 1000 0, data 900 5 1000 0, data 980 6 1000 0]

example : ports (run blocked six) =
    some [.switch 4, .switch 2, .switch 5, .switch 5, .switch 3, .switch 2] := by decide +kernel

/-- 1a. Every port is paused, and packets choose all of them. They wait, and no port
asks for a start. -/
example : queues (run blocked six) = some [[2, 6], [5], [1], [3, 4]] := by decide +kernel
example : (run blocked six).map (fun r => r.2.map fun o => o.children.map (·.kind)) =
    some [[], [], [], [.remoteArrival], [], []] := by decide +kernel

/-- Spine 5 resumes at 2000 and spine 2 at 3000. Each port starts its first packet, falls to
1000 bytes, and stops asking. Port 2 is the last one, and the switch sends the RESUME. -/
def freed : List Step := [frame 2000 5 0 false, ready 2000 5, frame 3000 2 0 false, ready 3000 2]

/-- 1b. Two frames for four crossings. The switch is their controller. -/
example : frames (run blocked (six ++ freed)) = some
    [(20, 0, 0, true, 1326), (20, 0, 0, false, 3506)] := by decide +kernel

/-- The switch is also the origin of all events: the PAUSE, then for port 5 the wake, the end of
the transmission and the arrival at the spine, and for port 2 the same with the RESUME before
the end of the transmission. -/
example : (run blocked (six ++ freed)).map (fun r =>
      r.2.flatMap fun o => o.children.map fun e => (e.key.originNode, e.key.originSeq, e.target, e.key.timeNs)) =
    some [(20, 0, 0, 1326), (20, 1, 20, 2000), (20, 2, 20, 2080), (20, 3, 25, 2580),
      (20, 4, 20, 3000), (20, 5, 0, 3506), (20, 6, 20, 3080), (20, 7, 22, 3580)] := by decide +kernel

/-- Whether port 5 asks, whether port 2 asks, and what host 0 holds against class 0 once it has
received the frames of the first `k` events. -/
def after (k : Nat) : Option (Bool × Bool × List Nat) :=
  (run blocked ((six ++ freed).take k)).map fun r =>
    (r.1.asserted (.switch 5) 0 0, r.1.asserted (.switch 2) 0 0, heard 0 (fun _ => []) r.2 0)

/-- 1c. **The first port that asks closes the host. The second one is silent.** -/
example : [after 3, after 4, after 6] =
    [some (false, false, []), some (true, false, [20]), some (true, true, [20])] := by decide +kernel

/-- 1d. **The first port that stops is silent**, since port 2 still asks. **The last one opens
the host.** -/
example : [after 8, after 10] = [some (false, true, [20]), some (false, false, [])] := by decide +kernel

/-- 1e. Class 1 of the same link is another matter: nobody asks for it, and it stays open. -/
example : (run blocked six).map (fun r => (r.1.asks site 0 1, heard 0 (fun _ => []) r.2 1)) =
    some (false, []) := by decide +kernel

/-! ## 2. A paused port is chosen until its queue is longer -/

/-- Port 2 is paused in class 0, empty and remembered. Ports 3, 4 and 5 have 300 bytes. Its
decision 5 samples 2 and 3, decision 6 samples 2 and 4. -/
def quiet : State :=
  let t (id : Nat) : Traffic := ⟨id, id, 300, 0, some 1⟩
  let full (id : Nat) : QueueSpec.Port :=
    { AdaptiveSpec.emptyPort with waiting := [⟨id, 300, false, false⟩] }
  { init 16074 with
    base := { Switch.init 0 with
      memory := some 2, decisions := 5
      port := fun
        | .switch 3 => full 91
        | .switch 4 => full 92
        | .switch 5 => full 93
        | _ => AdaptiveSpec.emptyPort }
    waiting := fun
      | .switch 3 => [t 91]
      | .switch 4 => [t 92]
      | .switch 5 => [t 93]
      | _ => []
    held := fun
      | .switch 2, 0 => [22]
      | _, _ => [] }

/-- 2a. Packet 1 takes port 2, which is paused and empty, and not port 3, which is open and
has 300 bytes. Packet 2 then finds 1000 bytes at port 2 and takes port 4. -/
example : ports (run quiet [data 0 1 1000 0, data 80 2 1000 0]) =
    some [.switch 2, .switch 4] := by decide +kernel

/-- 2b. PAUSE does not stop a packet in service. Port 4 sends packet 1 and holds packets 2 and 3
when spine 4 pauses it. The transmission ends at its time, and asks for no other start.
The RESUME does. -/
def serving : State := { init 16074 with
  base := (Switch.init 0).setPort (.switch 4) { AdaptiveSpec.emptyPort with
    busy := some ⟨1, 1000, false, false⟩
    waiting := [⟨2, 1000, false, false⟩, ⟨3, 200, false, false⟩] }
  waiting := fun n => if n = .switch 4 then [⟨2, 2, 1000, 0, some 1⟩, ⟨3, 3, 200, 0, some 1⟩] else [] }

example : (run serving [frame 40 4 0 true, complete 80 4 1, frame 900 4 0 false]).map (fun r =>
      (r.2.map fun o => (o.base, o.children.map fun e => (e.kind, e.payload, e.key.timeNs)))) =
    some [(none, []), (some (.completed (.switch 4) false), []), (none, [(.txReady, 2, 900)])] := by
  decide +kernel

/-- Without the PAUSE the end of packet 1 asks for the next start. -/
example : (run serving [complete 80 4 1]).map (fun r =>
      (r.2.map fun o => (o.base, o.children.map fun e => (e.kind, e.payload, e.key.timeNs)))) =
    some [(some (.completed (.switch 4) true), [(.txReady, 2, 80)])] := by decide +kernel

/-! ## 3. A pause of one class

Port 4 holds packet 10 (flow 0, class 1), packet 11 (flow 1, class 0) and packet 12 (flow 2,
class 1), of 1000 bytes each. The disciplines sort flow `n` into queue `n mod 2`. This is the
order of FIFO, DRR and WRR. SP would keep 10, 12, 11, and starts the same packets. -/

def mixed : State := { init 16074 with
  base := (Switch.init 0).setPort (.switch 4) { AdaptiveSpec.emptyPort with
    waiting := [⟨10, 1000, false, false⟩, ⟨11, 1000, false, false⟩, ⟨12, 1000, false, false⟩] }
  waiting := fun n => if n = .switch 4 then
    [⟨10, 0, 1000, 1, some 1⟩, ⟨11, 1, 1000, 0, some 1⟩, ⟨12, 2, 1000, 1, some 1⟩] else [] }

/-- Strict priority: queue 0 comes before queue 1. -/
def sp (q : List Traffic) : Option Traffic :=
  SpSpec.select (fun t => SpSpec.priority [7, 3] t.flow) (fun _ => true) q

/-- DRR or WRR with weights 1 and 1, before its first service. -/
def round (kind : RoundSpec.Kind) (waiting q : List Traffic) : Option Traffic :=
  match RoundSpec.choose (RoundSpec.fresh kind [1500, 1500]) (waiting.map RoundSpec.packet) (q.map RoundSpec.packet) with
  | .ok (some s) => q.find? (·.payload == s.selected.id)
  | _ => none

def started (r : Option (State × List Output)) : Option (List Nat) :=
  r.map fun r => r.2.filterMap fun o => match o.base with
    | some (.started _ x) => x.map (·.payload)
    | _ => none

def whole : List Traffic := mixed.waiting (.switch 4)

/-- 3a. Nothing is paused: each discipline starts packet 10. -/
example : [List.head?, sp, round .drr whole, round .wrr whole].map (fun pick =>
      started (run mixed [ready 0 4 pick])) =
    [some [10], some [10], some [10], some [10]] := by decide +kernel

/-- 3b. Class 1 is paused: each discipline starts packet 11, the only contender. The packets
10 and 12 stay in their places. -/
example : [List.head?, sp, round .drr whole, round .wrr whole].map (fun pick =>
      started (run mixed [frame 0 4 1 true, ready 0 4 pick])) =
    [some [11], some [11], some [11], some [11]] := by decide +kernel
example : (queues (run mixed [frame 0 4 1 true, ready 0 4])).map (·[2]!) = some [10, 12] := by
  decide +kernel

/-- 3c. Class 0 is paused: strict priority and FIFO start packet 10, and packet 12 after it. -/
example : started (run mixed [frame 0 4 0 true, ready 0 4 sp, complete 80 4 10, ready 80 4 sp]) =
    some [10, 12] := by decide +kernel

/-- 3d. A packet of the open class wakes an idle port, one of the paused class does not.
Port 4 is the first choice in both. -/
example : (run (init 16074) [frame 0 4 1 true, data 10 1 1000 0]).map (·.2.map (·.children.length)) =
    some [0, 1] := by decide +kernel
example : (run (init 16074) [frame 0 4 1 true, data 10 1 1000 1]).map (·.2.map (·.children.length)) =
    some [0, 0] := by decide +kernel

/-- 3e. A discipline may not name a paused packet, nor stay silent while there is a contender. -/
example : (run mixed [frame 0 4 1 true, ready 0 4 fun _ => some ⟨10, 0, 1000, 1, some 1⟩]).isNone := by
  decide +kernel
example : (run mixed [ready 0 4 fun _ => none]).isNone := by decide +kernel

/-- 3f. SP keeps its queue by rank. Port 4 is the memory, and the other ports are long, so every
packet takes port 4. Packet 11 has the low rank and comes first. Packets 12 and 14 have the high
rank: 12 joins before 11, and 14 behind 12. -/
def one (busy : Option QueueSpec.Packet) : State := { init 16074 with
  base := { Switch.init 0 with
    memory := some 4
    port := fun
      | .switch 4 => { AdaptiveSpec.emptyPort with busy }
      | _ => { AdaptiveSpec.emptyPort with waiting := [⟨90, 100000, false, false⟩] } }
  waiting := fun
    | .switch 4 => []
    | _ => [⟨90, 0, 100000, 0, some 1⟩] }

def ranked : List Step := [data 10 11 1000 0 fun _ => 0, data 20 12 1000 0 fun _ => 0,
  data 30 14 1000 0 fun _ => 1]

def arrived : List Step := [data 10 11 1000 0, data 20 12 1000 0, data 30 14 1000 0]

/-- The queue of port 4, and what the last event asks for. -/
def last (r : Option (State × List Output)) : Option (List Nat × List (Nat × Nat)) := r.map fun r =>
  ((r.1.waiting (.switch 4)).map (·.payload),
    (r.2.getLast?.map fun o => o.children.map fun e => (e.payload, e.key.timeNs)).getD [])

/-- The end of packet 1 asks for a start in the name of packet 12, which SP then starts. With the
tail, as FIFO, DRR and WRR name it, the request has the name of packet 11. -/
example : last (run (one (some ⟨1, 1000, false, false⟩)) (ranked ++ [complete 80 4 1])) =
    some ([12, 14, 11], [(12, 80)]) := by decide +kernel
example : started (run (one (some ⟨1, 1000, false, false⟩)) (ranked ++ [complete 80 4 1, ready 80 4 sp])) =
    some [12] := by decide +kernel
example : last (run (one (some ⟨1, 1000, false, false⟩)) (arrived ++ [complete 80 4 1])) =
    some ([11, 12, 14], [(11, 80)]) := by decide +kernel

/-- The same after a RESUME at an idle port. -/
example : last (run (one none) ([frame 0 4 0 true] ++ ranked ++ [frame 100 4 0 false])) =
    some ([12, 14, 11], [(12, 100)]) := by decide +kernel
example : last (run (one none) ([frame 0 4 0 true] ++ arrived ++ [frame 100 4 0 false])) =
    some ([11, 12, 14], [(11, 100)]) := by decide +kernel

/-- 3g. A place beyond the end is no answer. -/
example : (run (one none) [data 10 11 1000 0 fun _ => 1]).isNone := by decide +kernel

/-! ## 4. Every port needs the whole reserve of the link

Port 2 is paused by its spine and is the memory. The other ports hold 100,000 bytes each that
came over other links. So all packets of host 0 take port 2. The host sends one every 80 ns
from 0. Packet 2 takes the monitor past XOFF at 660, and the PAUSE reaches the host at 1166.
Until then it starts 15 packets (at 0, 80, …, 1120). All of them arrive, 15,000 bytes. -/
def skewed (capacity : Nat) : State :=
  let far (n : Nat) : QueueSpec.Port :=
    { AdaptiveSpec.emptyPort with waiting := [⟨90 + n, 100000, false, false⟩] }
  { init capacity with
    base := { Switch.init 0 with
      memory := some 2
      port := fun
        | .switch 3 => far 3
        | .switch 4 => far 4
        | .switch 5 => far 5
        | _ => AdaptiveSpec.emptyPort }
    waiting := fun
      | .switch 2 => []
      | .switch n => [⟨90 + n, 0, 100000, 0, some 1⟩]
      | _ => []
    held := fun
      | .switch 2, 0 => [22]
      | _, _ => [] }

def burst : List Step := (List.range 15).map fun k => data (580 + 80 * k) (k + 1) 1000 0

/-- Bytes at the monitor of port 2, and the number of packets that were refused. -/
def outcome (r : Option (State × List Output)) : Option (Nat × Nat) := r.bind fun r =>
  (r.1.monitor (.switch 2) 0 0).map fun m => (m.occupancy, r.2.countP fun o =>
    match o.base with
    | some (.arrived _ .drop _) => true
    | _ => false)

/-- The reserve is 999 + 12,575 + 1000 = 14,574 bytes, so the capacity is 16,074. -/
example : PfcControl.Admission.reserve 1000
    (PfcControl.Admission.Reaction.lineBytes ⟨100000000000, 500, 506⟩) = 14574 := by decide +kernel
example : outcome (run (skewed 16074) burst) = some (15000, 0) := by decide +kernel

/-- This switch meets the conditions of `lossless` at the start: its monitors belong to ports, are
empty and have the reserve, and its links are those of the reserve. -/
def r (_ : Nat) : PfcControl.Admission.Reaction := ⟨100000000000, 500, 506⟩
example : Built site r := ⟨fun _ => show 0 < 100000000000 by decide, fun _ now => by
  have six : DaysExecutor.serializationTimeNs 64 100000000000 = 6 := by decide +kernel
  show now + (DaysExecutor.serializationTimeNs 64 100000000000 + 500) = now + 506
  rw [six], fun _ => show 0 < 506 by decide⟩
example : Net.Initial site r (fun _ _ => 1000)
    ⟨init 16074, ⟨fun _ => 0, fun _ _ => 0⟩, fun _ => ⟨⟨fun _ => [], none⟩, 0, [], []⟩, 0⟩ where
  ported n l p m at' := by
    simp only [init, monitors] at at'
    split at at'
    · rename_i h; exact h.1
    · cases at'
  quiet l p := by
    simp only [State.asks, List.any_eq_false, State.asserted, init, monitors]
    intro n _; split <;> simp
  provisioned n l p m at' _ := by
    simp only [init, monitors] at at'
    split at at'
    · cases at'; refine ⟨rfl, show 1000 < 1500 by decide, ?_⟩
      show 1500 + PfcControl.Admission.reserve 1000
        (PfcControl.Admission.Reaction.lineBytes ⟨100000000000, 500, 506⟩) ≤ 16074
      decide +kernel
    · cases at'
  empty _ := ⟨rfl, rfl⟩
  clock _ := ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- With a quarter of the reserve at each of the four ports, ten packets are lost. -/
example : outcome (run (skewed (1500 + 14574 / 4)) burst) = some (5000, 10) := by decide +kernel

/-! ## 5. The order of the links

Host 0 to host 6 in the fat tree with k = 4: leaf 0, aggregation 8, core 16, aggregation 14,
leaf 6. And over a spine. -/
example : (RailSpec.links 0 6 [0, 8, 16, 14, 6]).map (rank (.fatTree ⟨4⟩)) = [0, 1, 2, 4, 5, 6] := by decide
example : (RailSpec.links 0 9 [0, 3, 1]).map (rank rail) = [0, 1, 5, 6] := by decide

end AdaptivePfcSpec.Examples
