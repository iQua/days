import Lean
import Proof.Card.Spec
import Proof.Pfc.Control
import LeanGuard.Days.TailDropEventLog

/-! Test adapter for tests/pfc_control.rs. The packet kind and both class
numbers are inputs. No expected observation is used to construct a step.
A switch sends the ready event of `PfcControl.step`. A host asks its card
(`CardSpec.Card.choose`), which also knows the senders that wait for the
link. The capture has neither the round of the card nor the timers of the
senders. So the payload of a ready event is compared only if no sender
may go before the queue. -/

open Lean PfcControl
open LeanGuard.Days.Semantics (Pfc.eligible)
open LeanGuard.Days.MechanismEventLog.TailDropLog (derivePfcPriority)

structure Packet where
  payload : Nat
  kind : String
  data : Nat
  feedback : Nat
  deriving FromJson

structure Child where
  time : Nat
  phase : Nat
  origin : Nat
  seq : Nat
  kind : String
  target : Nat
  payload : Nat
  deriving FromJson, BEq, Repr

/-- A sender that waits for the card, in the class of its data. -/
structure Sender where
  flow : Nat
  «class» : Nat
  deriving FromJson

structure Capture where
  host : Bool
  node : Nat
  link : Nat
  now : Nat
  controller : Nat
  seq : Nat
  payload : Nat
  priority : Nat
  pause : Bool
  cursor : Nat
  busy : Option Nat
  ready : Bool
  holders : List (List Nat)
  waiting : List Packet
  senders : List Sender
  after : List Nat
  children : List Child
  deriving FromJson

def childRow (e : DaysExecutor.Event) : Child :=
  let kind := match e.kind with
    | .txReady => "tx_ready"
    | _ => "unexpected"
  ⟨e.key.timeNs, e.key.phase, e.key.originNode, e.key.originSeq, kind, e.target, e.payload⟩

/-- An ACK, a NACK or a CNP. The hosts of these runs have no HPCC and no Swift. -/
def acknowledges (kind : String) : Bool :=
  ["dcqcn_cnp", "roce_ack", "roce_nack", "roce_selective_ack", "roce_selective_nack"].contains kind

/-- The ready event of a host. The Boolean says that the capture determines its payload. -/
def asked (c : Capture) (port : Port) (frame : Frame) : Option (Nat × Bool) :=
  let mask := frame.maskAfter port.mask
  let paused (k : CardSpec.Class) := !Pfc.eligible mask k.val
  let front := eligible mask port.waiting
  let first := front.bind fun w => c.waiting.find? (·.payload == w.payload)
  let seats (k : CardSpec.Class) : Finset Nat :=
    ((c.senders.zipIdx.filter fun (s, _) => s.class == k.val).map Prod.snd).toFinset
  let card : CardSpec.Card := { waiting := seats }
  let kind := first.map fun p => if acknowledges p.kind then CardSpec.Packet.control else .plain
  if released port frame && port.busy.isNone && !port.ready then
    (card.choose c.senders.length paused kind).map fun _ =>
      ((front.map Waiting.payload).getD 0,
        kind == some .control || c.senders.all fun s => !Pfc.eligible mask s.class)
  else none

def check (c : Capture) : Except String Unit := do
  unless c.holders.length == 8 && c.priority < 8 && (c.host || c.senders.isEmpty) do
    throw "invalid PFC port"
  let waiting ← c.waiting.mapM fun p => do
    let priority ← derivePfcPriority true p.data p.feedback p.kind
    return Waiting.mk p.payload priority
  let mask := Std.HashMap.ofList (c.holders.zipIdx.map fun (s, i) => (i, s))
  let port : Port := ⟨mask, waiting, c.busy, c.ready, c.cursor⟩
  let frame : Frame := ⟨c.node, c.now, c.controller, c.seq, c.payload, ⟨c.link, c.priority, c.pause⟩⟩
  let out := step port frame
  unless out.record.after == c.after do
    throw s!"controller mismatch {out.record.after} vs {c.after}"
  if !c.host then
    unless out.fits do throw "exhausted origin"
    let children := out.children.map childRow
    unless children == c.children do
      throw s!"ordered child mismatch {repr children} vs {repr c.children}"
    return
  match asked c port frame, c.children with
  | none, [] => return
  | some (payload, known), [actual] =>
    let expected := childRow (child frame c.cursor (if known then payload else actual.payload))
    unless expected == actual do
      throw s!"ready event mismatch {repr expected} vs {repr actual}"
  | expected, actual => throw s!"ready event mismatch {repr expected} vs {repr actual}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a PFC trace")
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "no arrivals")
  for line in lines, i in [1:lines.size + 1] do
    let c ← IO.ofExcept (Json.parse line >>= fromJson? (α := Capture))
    if let .error msg := check c then
      throw (IO.userError s!"arrival {i}, node {c.node} at {c.now} ns, {msg}")
  IO.println s!"PASS {lines.size} PFC control arrivals"
