import LeanGuard.Days.AqmEventLog

/-! Independent checks for `days_aqm_diff`. Only the differential harness imports this module.

- Scan previous rows for the latest entry on each queue. The production checker uses a hash map.
- Use a separate table of markable data kinds and sort by payload to check that a packet keeps
  the same kind throughout its trace.
- Compute the ECN ramp draw with a local SplitMix64 implementation. Compare the exact products
  `u · den · (kmax − kmin) < num · (d − kmin) · 2^64` so the reference does not share the
  production high-multiply calculation. -/

namespace LeanGuard.Days.AqmEventLog

open LeanGuard.Shared
open LeanGuard.Days.Semantics

def sameQueue (first second : Row) : Bool :=
  first.nodeId = second.nodeId && first.queueId = second.queueId

def firstContinuityViolationReference (rows : List Row) : Option (Nat × String) :=
  let rec go (index : Nat) (seed : Option Nat) (previous : List Row) :
      List Row → Option (Nat × String)
    | [] => none
    | row :: rest =>
        let check : Except String Unit := do
          if let some first := seed then
            require row.srcLine (row.seed = first) "the seed differs from the run's first row"
          match previous.find? (sameQueue · row) with
          | none => pure ()
          | some prior =>
              require row.srcLine (sameConfig prior row)
                s!"AQM config does not continue the prior config for queue (node_id={row.nodeId}, queue_id={row.queueId})"
          if row.action.ramp != .drop then
            if let some prior := previous.find? (fun p => sameQueue p row && p.action.ramp != .drop) then
              require row.srcLine (row.eventPhase == prior.eventPhase) "mark point changed on a queue"
        match check with
        | .error msg => some (index, msg)
        | .ok _ =>
            go (index + 1) (some (seed.getD row.seed))
              (row :: previous.filter (fun p => !sameQueue p row ||
                (row.action.ramp == .drop && p.action.ramp != .drop))) rest
  go 0 none [] rows

/-- The executor's data kinds (`PacketKind::is_data`), written out independently of `dataKind`. -/
def dataKindsReference : List String := ["data", "tcp_data", "roce_data", "swift_data", "hpcc_data"]

/-- SplitMix64's output function, written out with an explicit `2^64` modulus. -/
def splitMixReference (value : Nat) : Nat :=
  let m := 18446744073709551616
  let z := (value + 11400714819323198485) % m
  let z := ((z ^^^ (z / 1073741824)) * 13787848793156543929) % m
  let z := ((z ^^^ (z / 134217728)) * 10723151780598845931) % m
  z ^^^ (z / 2147483648)

/-- The ECN ramp decision, stated independently: the draw as the executor derives it, and the ramp
interval in its rational form. -/
def decisionReference : Decision := fun row =>
  let key := splitMixReference (splitMixReference (splitMixReference
    (row.seed ^^^ 0x45434e5f52414d50) ^^^ row.nodeId) ^^^ row.queueId)
  let u := splitMixReference (key ^^^ row.payloadId)
  let depth := if row.eventPhase == 0 then row.queuedBytesBefore + row.packetSizeBytes
    else row.queuedBytesBefore
  if depth > 18446744073709551615 || depth > row.capacityBytes then
    .drop
  else if !dataKindsReference.contains row.packetKind || depth < row.kminBytes then
    .enqueue
  else if depth ≥ row.kmaxBytes then
    .mark
  else if u * row.pmaxDenominator * (row.kmaxBytes - row.kminBytes) <
      row.pmaxNumerator * (depth - row.kminBytes) * 18446744073709551616 then
    .mark
  else
    .enqueue

def firstRowViolationReference (rows : List Row) : Option (Nat × String) :=
  let rec go (index : Nat) : List Row → Option (Nat × String)
    | [] => none
    | row :: rest =>
        match checkRow decisionReference row with
        | .error msg => some (index, msg)
        | .ok _ => go (index + 1) rest
  go 0 rows

/-- Sort by packet and canonical position, then report the earliest bad transition. -/
def firstPacketKindsViolationReference (rows : List Row) : Option (Nat × String) := Id.run do
  let indexed := rows.toArray.mapIdx fun index row => (index, row)
  let sorted := indexed.qsort fun (i, a) (j, b) =>
    a.payloadId < b.payloadId || (a.payloadId = b.payloadId && i < j)
  let mut violation : Option (Nat × String) := none
  let mut firstLine := 0
  let mut previous : Option Row := none
  for (index, row) in sorted do
    if let some last := previous.filter (·.payloadId == row.payloadId) then
      let error :=
        if row.packetKind != last.packetKind then kindChangeMessage row last.packetKind firstLine
        else if row.packetSizeBytes != last.packetSizeBytes then "payload size changed between hops"
        else if last.action == .trim then "trimmed header returned to the data queue"
        else if last.action == .drop then "forwarded a dropped packet"
        else if last.ecnAfter && !row.ecnBefore then "lost CE between hops"
        else ""
      if !error.isEmpty && violation.all (index < ·.1) then
        violation := some (index, s!"line {row.srcLine}: {error}")
    else
      firstLine := row.srcLine
    previous := some row
  return violation

private def earlierViolation (a b : Option (Nat × Nat × String)) :
    Option (Nat × Nat × String) :=
  match a, b with
  | none, other => other
  | some _, none => a
  | some (i, p, _), some (j, q, _) =>
      if i < j || (i = j && p ≤ q) then a else b

def checkRowsReference (rows : List Row) : Except String Unit := do
  let rows ← canonicalize rows
  let rowErr := (firstRowViolationReference rows).map fun (i, msg) => (i, 0, msg)
  let contErr := (firstContinuityViolationReference rows).map fun (i, msg) => (i, 1, msg)
  let kindErr := (firstPacketKindsViolationReference rows).map fun (i, msg) => (i, 2, msg)
  match earlierViolation (earlierViolation rowErr contErr) kindErr with
  | none => pure ()
  | some (_, _, msg) => throw msg

end LeanGuard.Days.AqmEventLog
