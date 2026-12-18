import Lean
import Proof.Pfc.Control
import LeanGuard.Days.TailDropEventLog

/-! Test adapter for tests/pfc_control.rs. The packet kind and both class
numbers are inputs. No expected observation is used to construct a step. -/

open Lean PfcControl
open LeanGuard.Days.MechanismEventLog.TailDropLog (derivePfcPriority)

deriving instance FromJson for Parked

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

structure Resume where
  flow : Nat
  tick : Nat
  armed : Bool
  anchor : Nat
  deriving FromJson, BEq, Repr

structure Capture where
  host : Bool
  node : Nat
  link : Nat
  stop : Nat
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
  parked : List Parked
  after : List Nat
  children : List Child
  resumes : List Resume
  deriving FromJson

def childRow (e : DaysExecutor.Event) : Child :=
  let kind := match e.kind with
    | .txReady => "tx_ready"
    | .pacingTimer => "pacing_timer"
    | _ => "unexpected"
  ⟨e.key.timeNs, e.key.phase, e.key.originNode, e.key.originSeq, kind, e.target, e.payload⟩

def check (c : Capture) : Except String Unit := do
  unless c.holders.length == 8 && c.priority < 8 && (c.host || c.parked.isEmpty) do
    throw "invalid PFC port"
  let waiting ← c.waiting.mapM fun p => do
    let priority ← derivePfcPriority true p.data p.feedback p.kind
    return Waiting.mk p.payload priority
  let mask := Std.HashMap.ofList (c.holders.zipIdx.map fun (s, i) => (i, s))
  let port : Port := ⟨mask, waiting, c.busy, c.ready, c.cursor⟩
  let frame : Frame := ⟨c.node, c.now, c.controller, c.seq, c.payload, ⟨c.link, c.priority, c.pause⟩⟩
  let owner := if c.host then Owner.host c.stop c.parked else Owner.switch
  let out := step owner port frame
  if let some failure := out.failure then throw s!"unexpected failure {repr failure}"
  unless out.record.after == c.after do
    throw s!"controller mismatch {out.record.after} vs {c.after}"
  let children := out.children.map childRow
  unless children == c.children do
    throw s!"ordered child mismatch {repr children} vs {repr c.children}"
  let rows := out.resumes.map fun r => Resume.mk r.pair.flow r.tick r.armed r.pair.anchor
  unless rows == c.resumes do
    throw s!"restart mismatch {repr rows} vs {repr c.resumes}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a PFC trace")
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "no arrivals")
  for line in lines, i in [1:lines.size + 1] do
    let c ← IO.ofExcept (Json.parse line >>= fromJson? (α := Capture))
    if let .error msg := check c then
      throw (IO.userError s!"arrival {i}, node {c.node} at {c.now} ns, {msg}")
  IO.println s!"PASS {lines.size} PFC control arrivals"
