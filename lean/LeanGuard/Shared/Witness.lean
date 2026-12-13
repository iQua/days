import LeanGuard.Shared.Csv
import LeanGuard.Shared.Check

/-! Shared producer sidecars. The ordinal follows actual dispatch order. The full key,
including the producer's origin sequence, joins existing protocol certificates. -/

namespace LeanGuard.Shared.Witness

inductive Stamp where
  | initial
  | step (id : Nat)
  | final
deriving BEq, Repr

structure Run where
  seed : Nat
  stop : Nat
  horizon : Option Nat
  dispatches : Nat

def Run.includes (run : Run) (time : Nat) : Bool :=
  time ≤ run.stop && run.horizon.all (time < ·)

structure Key where
  time : Nat
  phase : Nat
  origin : Nat
  seq : Nat
deriving BEq, Hashable, Repr

structure Event where
  key : Key
  kind : String
  target : Nat
  payload : Nat
  hop : Option Nat
deriving BEq, Repr

structure EventRow where
  line : Nat
  stamp : Stamp
  action : String
  event : Event
  disposition : String
  ce : Option Bool
  enqueued : List Nat

structure Packet where
  stamp : Stamp
  payload : Nat
  flow : Nat
  kind : String
  bytes : Nat
  ce : Bool
  sequence : Option Nat
  sentTime : Option Nat
  retransmission : Option Bool
  ack : Option Nat
  ackedBytes : Option Nat
  echoTime : Option Nat
  ceEcho : Option Bool
  trigger : Option Nat
  controlledLink : Option Nat
  priority : Option Nat
  pause : Option Bool

def u64 (s : String) : Except String Nat := do
  let n ← parseNat s
  if n < 2^64 then return n
  throw s!"out of range u64: {s}"

def bit : String → Except String Bool
  | "0" => pure false
  | "1" => pure true
  | s => throw s!"invalid bit: {s}"

def ids (s : String) : Except String (List Nat) :=
  if s.isEmpty then pure [] else (s.splitOn ";").mapM u64

def stamp : String → Except String Stamp
  | "initial" => pure .initial
  | "final" => pure .final
  | s => do
    let n ← u64 s
    if n == 0 then throw "dispatch ordinals start at one"
    return .step n

/-- Companion readers use the same header checks even on empty traces. -/
@[inline] def rows (csv header : String)
    (read : Nat → (String → Except String String) → Except String α) :
    Except String (List α) :=
  parseCsvRows csv (splitCsvLine header) (fun line idx fields => do
    require line (idx.size == fields.size) "unexpected field count"
    (read line (getField idx fields)).mapError (fun msg => s!"line {line}: {msg}"))
    (allowEmpty := true)

def parseRun (csv : String) : Except String Run := do
  let runs ← rows csv "seed,stop_time_ns,exclusive_horizon_ns,dispatches" fun _ get => do
    return Run.mk (← u64 (← get "seed")) (← u64 (← get "stop_time_ns"))
      (← parseOpt u64 (← get "exclusive_horizon_ns")) (← parseNat (← get "dispatches"))
  let [run] := runs | throw "expected one run declaration"
  return run

def parseEvents (csv : String) : Except String (List EventRow) :=
  rows csv "at,action,time_ns,event_phase,event_origin_node,event_origin_sequence,kind,target,payload,hop,disposition,ce,enqueued"
    fun line get => do
      let key := Key.mk (← u64 (← get "time_ns")) (← u64 (← get "event_phase"))
        (← u64 (← get "event_origin_node")) (← u64 (← get "event_origin_sequence"))
      let event := Event.mk key (← get "kind") (← u64 (← get "target"))
        (← u64 (← get "payload")) (← parseOpt u64 (← get "hop"))
      return ⟨line, ← stamp (← get "at"), ← get "action", event, ← get "disposition",
        ← parseOpt bit (← get "ce"), ← ids (← get "enqueued")⟩

def parsePackets (csv : String) : Except String (List Packet) :=
  rows csv "at,payload,flow_id,kind,size_bytes,ce,sequence,sent_time_ns,retransmission,ack,acked_bytes,echo_ns,ce_echo,trigger_payload,controlled_link,priority,pause"
    fun _ get => do
      let opt := fun name => do parseOpt u64 (← get name)
      return ⟨← stamp (← get "at"), ← u64 (← get "payload"), ← u64 (← get "flow_id"),
        ← get "kind", ← u64 (← get "size_bytes"), ← bit (← get "ce"),
        ← opt "sequence", ← opt "sent_time_ns", ← parseOpt bit (← get "retransmission"),
        ← opt "ack", ← opt "acked_bytes", ← opt "echo_ns", ← parseOpt bit (← get "ce_echo"),
        ← opt "trigger_payload", ← opt "controlled_link", ← opt "priority",
        ← parseOpt bit (← get "pause")⟩

/-- Structural conservation only. Protocol replay must derive which children are due. -/
def checkInventory (run : Run) (events : List EventRow) : Except String Unit := do
  let mut live : Std.HashMap Key Event := ∅
  let mut count := 0
  for row in events do
    let e := row.event
    let line := row.line
    match row.stamp, row.action with
    | .initial, "pending" => require line (count == 0) "initial event after dispatch"
    | .final, "pending" =>
      require line (count == run.dispatches && !run.includes e.key.time) "invalid final dispatch cut"
    | .step n, "dispatch" =>
      count := count + 1
      require line (n == count && run.includes e.key.time) "invalid dispatch ordinal or cut"
    | .step n, "child" | .step n, "cancel" =>
      require line (n == count) "missing parent dispatch"
    | _, _ => throw s!"line {line}: invalid event stamp or action"
    if row.stamp == .initial || row.action == "child" then
      require line (!live.contains e.key) "duplicate live event key"
      live := live.insert e.key e
    else
      require line (live.get? e.key == some e) "dispatch, cancellation or pending event mismatch"
      live := live.erase e.key
  unless count == run.dispatches && live.isEmpty do
    throw "incomplete dispatch or pending inventory"

end LeanGuard.Shared.Witness
