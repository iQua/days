import Proof.Accept.Images.AdaptivePfc
import Proof.Adaptive.Publication

/-! # Two uplinks of one leaf hold host 0

The compiler supplies the six-node image from `tests/accept/AdaptivePfc.toml`.
The input list consists of the FIFO rows of node 2, in processing order.
The port in a row is checked against the decision. The only controls are
at the first XOFF and the last XON, although both ports cross twice. -/

namespace DispatchProof.Accept.AdaptivePfc

open DaysExecutor AdaptivePfcSpec
open RailSpec (Node)
open PfcControl (atLink)
open Aeneas.Std

private def site : Site where
  node := 2
  count := compiled.nodes.val.length
  ports := [.host 0, .switch 2, .switch 3]
  out
    | .host _ => TimeProof.link links[2]
    | .switch 2 => TimeProof.link links[3]
    | _ => TimeProof.link links[4]
  peer
    | .host h => h
    | .switch s => 2 + s
  into
    | .host h => h
    | .switch s => if s = 2 then 8 else 10
  port l := if l = 2 then some (.host 0) else if l = 3 ∨ l = 4 then some (.switch (l-1)) else none
  lane _ := ⟨TimeProof.link links[2], 0⟩

private def start : State where
  base := AdaptiveSpec.Switch.init 0
  waiting _ := []
  held _ _ := []
  monitor n l p := do
    let i ← site.ports.idxOf? n
    let q ← switches[0].queues.val[i]?
    let m ← atLink q 0#u64
    if m.controlled_link.val = l then some (PfcControl.Admission.monitors m p) else none
  cursor := switches[0].next_origin_seq.val

/-- Time, origin sequence, payload and next switch. -/
private inductive Visit where
  | arrive (t seq payload spine : Nat)
  | start (t seq payload spine : Nat)
  | finish (t seq payload spine : Nat)

private def visits : List Visit := [
  .arrive 580 4 0 2, .start 580 0 0 2,
  .arrive 660 8 6 3, .start 660 3 6 3,
  .arrive 740 12 12 2, .arrive 820 16 18 3,
  .arrive 900 20 24 3, .arrive 980 24 30 2,
  .arrive 1060 28 36 2, .arrive 1140 32 42 3,
  .arrive 1220 36 48 3, .arrive 1300 39 54 2,
  .finish 1580 1 0 2, .start 1580 7 12 2,
  .finish 1660 4 6 3, .start 1660 10 18 3,
  .finish 2580 8 12 2, .start 2580 13 30 2,
  .finish 2660 11 18 3, .start 2660 16 24 3,
  .finish 3580 14 30 2, .start 3580 19 36 2,
  .finish 3660 17 24 3, .start 3660 22 42 3,
  .finish 4580 20 36 2, .start 4580 26 54 2,
  .finish 4660 24 42 3, .start 4660 29 48 3,
  .finish 5580 27 54 2, .finish 5660 30 48 3]

private def Visit.input (s : State) : Visit → Node × Input
  | .arrive t seq id n =>
    let parent := (⟨⟨t, 0, 0, seq⟩, 2, .remoteArrival, id, false⟩ : Event)
    (.switch n, .arrival parent (.host 0) ⟨1, 1⟩ ⟨id, 1000, false, false⟩ 0 0
      (fun _ => 0) (s.waiting (.switch n)).length)
  | .start t seq id n =>
    (.switch n, .ready ⟨⟨t, 2, 2, seq⟩, 2, .txReady, id, false⟩ (.switch n)
      (s.contenders (.switch n)).head?)
  | .finish t seq id n =>
    (.switch n, .complete ⟨⟨t, 1, 2, seq⟩, 2, .txComplete, id, false⟩ (.switch n))

/-- Post-crossing state of the two uplinks and the optional control delivery
    (PAUSE bit, time of arrival, origin sequence and payload). -/
structure Crossing where
  time : Nat
  first : Bool
  second : Bool
  delivery : Option (Bool × Nat × Nat × Nat)
  deriving DecidableEq, Repr

def crossings : Option (List Crossing) := do
  let (_, rows) ← visits.foldlM (fun (s, rows) v => do
    let (port, input) := v.input s
    let (next, out) ← s.step (.rail 2 2) compiled.seed.val (fun _ => .tailDrop 0) site input
    guard (out.out == port)
    let bit := next.asserted port 0 0
    if s.asserted port 0 0 == bit then
      guard out.control.isNone
      some (next, rows)
    else
      let frame := out.control.map fun d =>
        (d.frame.header.pause, d.frame.now, d.frame.seq, d.packet.id)
      let now := match v with
        | .arrive t .. | .start t .. | .finish t .. => t
      some (next, rows ++ [⟨now, next.asserted (.switch 2) 0 0, next.asserted (.switch 3) 0 0, frame⟩]))
      (start, ([] : List Crossing))
  return rows

set_option maxHeartbeats 4000000 in
/-- Both inner crossings are silent. The packet numbers come from the
    cursor of node 2, shared by its ports and all their children. -/
theorem shared_crossings : crossings = some [
    ⟨900, false, true, some (true, 1406, 6, 38)⟩, ⟨980, true, true, none⟩,
    ⟨3580, false, true, none⟩, ⟨3660, false, false, some (false, 4166, 23, 140)⟩] := by
  decide +kernel

end DispatchProof.Accept.AdaptivePfc
