import Lean
import Proof.Stage.HostWitness

open Lean StageWitness StageProof LeanGuard.Days.CollectiveEventLog

/-- Evaluate the extracted Rust on each input as well as checking that its
universal refinement theorem applies to the matching capture. -/
def checkStart (s : Sample) : Except String Unit := do
  match (s.clock.start s.host s.flow s.now stop width s.cursor).match with
  | .ok (.Ok x, cursor) =>
    let r := s.expected
    unless cursor.val == r.cursor && x.next.departure_time_ns.val == r.deadline &&
        x.next.payload.val == r.payload && status x.next.status == r.status do
      throw s!"timer state mismatch on flow {s.flow.val}"
    match x.request, r.requests with
    | none, [] => pure ()
    | some (packet, child), [.timer host payload deadline] =>
      unless child.target.val == host && child.time_ns.val == deadline &&
          child.payload.val == payload && packet.id.val == payload &&
          packet.size_bytes.val == (timer s.clock).bytes && packet.flow.val == s.flow.val do
        throw s!"request mismatch on flow {s.flow.val}"
    | _, _ => throw "wrong number of requests"
  | _ => throw s!"extracted release refused flow {s.flow.val}"

def checkTrace (rows : List Row) : Except String Unit := do
  checkRows rows
  unless rows.length == 7 && (rows.filter (·.activated)).map (·.flowId) ==
      samples.map (·.flow.val) do
    throw "stage release order or number of progress records changed"
  for r in rows do
    match h : checkProgress r with
    | .error e => throw e
    | .ok () =>
      if empty : r.inboundPredecessors = [] →
          r.inboundPredecessorBytes = 0 ∧ r.afterInboundBytes = 0 then
        have _step := Replay.progress r empty h
        unless StageSpec.waiting (Replay.required r) (Replay.prior r) (Replay.step r) &&
            Replay.post r == StageSpec.advance (Replay.prior r) (Replay.step r) &&
            r.activated == StageSpec.ready (Replay.required r) (Replay.post r) do
          throw s!"progress mismatch at line {r.srcLine}"
      else throw "nonzero bytes without inbound predecessors"

/-- Check the half-complete join and its release against the same
ordered rows used for validation, trigger selection and publication. -/
def checkJoin (rows : List Row) : Except String Unit := do
  let joins := rows.filter (·.flowId == 2)
  let cuts := joins.map fun r => [r.key.timeNs, r.flowId] ++ r.localPredecessors ++
    [r.afterLocalCompleted, r.activated.toNat]
  unless cuts == StageWitness.Join.cuts do throw "join checkpoints changed"
  let [first, last] := joins | throw "expected both join rows"
  unless first.causeFlowId == 3 && last.causeFlowId == 5 &&
      first.beforeLocalCompleted == 0 && last.beforeLocalCompleted == 1 &&
      first.ordinal == 0 && last.ordinal == 0 && last.nodeId == 0 &&
      last.key.phase == 1 && last.key.originNode == 0 && last.key.originSeq == 4 &&
      last.causeOriginNs == 11 && last.causeDelayNs == 81 && last.afterNextTimeNs == 112 do
    throw "join cause, event key or deadline changed"
  have _admission := StageWitness.Join.half_join
  have _plan := StageWitness.Join.actual_plan
  have _batch := StageWitness.Join.live_batch
  pure ()

def main (args : List String) : IO Unit := do
  let [input, trace] := args | throw (IO.userError "expected stage capture and progress CSV")
  let json ← IO.FS.readFile input
  let actual ← IO.ofExcept (Json.parse json >>= fromJson? (α := List (List Nat)))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    for s in samples do IO.ofExcept (checkStart s)
    let rows ← IO.ofExcept (parseCsv (← IO.FS.readFile trace))
    IO.ofExcept (checkTrace rows)
    IO.ofExcept (checkJoin rows)
    IO.println "PASS 2 join cuts and 1 activation batch"
    IO.println s!"PASS {actual.length} stage releases and {rows.length} progress rows"
  else
    throw (IO.userError s!"stage capture mismatch {repr actual}")
