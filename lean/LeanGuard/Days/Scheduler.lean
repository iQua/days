import LeanGuard.Days.MechanismEventLog
import LeanGuard.Shared.Witness

/-! Scheduler projection of the producer's queue boundaries. Queue membership and
PFC eligibility are reconstructed by link replay, independently of service rows. -/

namespace LeanGuard.Days.Scheduler

open LeanGuard.Shared LeanGuard.Days.Semantics
open LeanGuard.Shared.Witness (ids u64)
open LeanGuard.Days.MechanismEventLog.WfqLog (parseRat parseRatList)

local instance : BEq (Std.HashMap Nat Rat) where
  beq a b := a.size == b.size && a.all (fun id tag => b.get? id == some tag)

inductive State where
  | hostFifo
  | fifo
  | sp (priorities : List Nat)
  | drr (quanta : List Nat) (cursor : Nat) (credit : List Nat)
  | wrr (weights : List Nat) (cursor : Nat) (sent : List Nat)
  | wfq (weights : List Nat) (clock : Wfq.State) (tags : Std.HashMap Nat Rat)
  deriving BEq, Repr, Inhabited

def parse (get : String → Except String String) : Except String State := do
  let weights ← ids (← get "weights")
  let cursor ← parseOpt u64 (← get "cursor")
  let counts ← ids (← get "counters")
  let time ← parseOpt parseRat (← get "virtual_time")
  let last ← parseOpt u64 (← get "last_updated_ns")
  let finishes ← parseRatList (← get "finish_times")
  let tags ← get "tags"
  let kind ← get "scheduler"
  let n := weights.length
  unless kind == "WFQ" || (time.isNone && last.isNone && finishes.isEmpty && tags.isEmpty) do
    throw "unexpected WFQ state"
  match kind, cursor with
  | "host_fifo", none | "FIFO", none =>
    unless weights.isEmpty && counts.isEmpty do throw "unexpected FIFO state"
    return if kind == "FIFO" then .fifo else .hostFifo
  | "SP", none =>
    unless n > 0 && counts.isEmpty do throw "invalid SP priorities"
    return .sp weights
  | "DRR", some i | "WRR", some i =>
    unless i < n && counts.length == n && weights.all (· > 0) do throw "invalid round state"
    return if kind == "DRR" then .drr weights i counts else .wrr weights i counts
  | "WFQ", none =>
    let some v := time | throw "missing WFQ virtual time"
    let some t := last | throw "missing WFQ timestamp"
    unless n > 0 && weights.all (· > 0) && finishes.length == n && counts.length == n do
      throw "invalid WFQ weights or state"
    let mut table := ∅
    unless tags.isEmpty do
      for entry in tags.splitOn ";" do
        let [id, finish] := entry.splitOn ":" | throw "invalid WFQ tag"
        let id ← u64 id
        if table.contains id then throw "duplicate WFQ tag"
        table := table.insert id (← parseRat finish)
    return .wfq weights ⟨v, t, finishes, counts⟩ table
  | _, _ => throw s!"unknown scheduler or invalid cursor: {kind}"

def State.fresh : State → Bool
  | .drr _ i counts => i + 1 == counts.length && counts.all (· == 0)
  | .wrr _ i counts => i == 0 && counts.all (· == 0)
  | .wfq w clock tags => clock == Wfq.initial w.length && tags.isEmpty
  | _ => true

/-- Return the insertion position using strict comparisons to keep FIFO ties. -/
def State.enqueue (s : State) (line rate time : Nat) (p : Packet) (waiting : List Packet) :
    Except String (State × Nat) := do
  match s with
  | .sp priorities =>
    let priority := fun q => priorities.getD (packetClass q priorities.length) 0
    return (s, waiting.findIdx (fun q => priority q < priority p))
  | .wfq weights clock tags =>
    let (clock, _, finish) ← Wfq.enqueue line rate weights clock (packetClass p weights.length)
      p.sizeBytes time
    let position := waiting.findIdx (fun q => finish < tags.getD q.id 0)
    return (.wfq weights clock (tags.insert p.id finish), position)
  | _ => return (s, waiting.length)

/-- Eligibility preserves physical queue order. SP and WFQ were sorted at admission. -/
def State.select (s : State) (line : Nat) (waiting eligible : List Packet) :
    Except String (State × Nat) := do
  match s with
  | .drr quanta i credit =>
    let (p, i, credit, _) ← Drr.schedule line quanta credit i waiting eligible
    return (.drr quanta i credit, p.id)
  | .wrr weights i sent =>
    let (p, i, sent) ← Wrr.schedule line weights sent i eligible
    return (.wrr weights i sent, p.id)
  | _ =>
    let some p := eligible.head? | throw s!"line {line}: no eligible packet"
    return (s, p.id)

def State.complete (s : State) (line rate time : Nat) (p : Packet) : Except String State := do
  let .wfq weights clock tags := s | return s
  let clock ← Wfq.complete line rate weights clock (packetClass p weights.length) time
  return .wfq weights clock (tags.erase p.id)

-- The last eligible packet of class 1 drains. The paused class keeps
-- its grant until its own queue empties, even across a wrap.
#guard match Drr.schedule 1 [1500, 1500] [1300, 0] 1
    [⟨0, 0, 500⟩, ⟨1, 1, 1000⟩] [⟨1, 1, 1000⟩] with
  | .ok (p, 1, [1300, 0], 2) => p.id == 1
  | _ => false

-- At 8 Gb/s, class 0 has physically departed at 100 ns but contributes
-- fluid weight until 300 ns. A 250-byte arrival at 250 ns beats tag 2800.
#guard match Wfq.enqueue 1 8000000000 [1, 1, 1, 1]
    ⟨800 / 3, 100, [800, 2400, 2800, 0], [0, 1, 1, 0]⟩ 3 250 250 with
  | .ok (_, start, finish) => start == 2000 / 3 && finish == 8000 / 3
  | _ => false

end LeanGuard.Days.Scheduler
